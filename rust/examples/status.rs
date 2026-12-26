//! Can a status reader confuse Unix time with elapsed ticks?
//!
//! Follow the two clocks from [the named entry](../../examples/status.shk)
//! through [the generated module](../tests/fixtures/status_bindings.rs)
//! to the VM. Compare the packing with [Status.facts](../../lean/Shikaku/Status.lean).
//! The [walkthrough](../../docs/THREE-WAYS.md) builds the matching file.

#![forbid(unsafe_code)]

#[path = "../tests/fixtures/status_bindings.rs"]
mod status;

use shikaku::{Facts, MAX_PROGRAM_BYTES, Program};
use status::{Duration, Inputs, JobId, Principal, Tick, Timestamp, WindowId};
use std::{env, error::Error, fs::File, io::Read};

/// This example targets one reviewed build. Swapping the two clock loads
/// preserves the instruction count, stack depth, and all table lengths.
/// Check the entire file against the embedded program before the VM
/// reads any facts.
fn load_status(bytes: &[u8]) -> Result<Program<'_>, Box<dyn Error>> {
    let program = Program::validate(bytes)?;
    if bytes != status::PROGRAM {
        return Err("expected the status program generated with these bindings".into());
    }
    Ok(program)
}

/// Reader 2 requests a job owned by 1. Match both IDs to the grant.
/// The certificate covers Unix seconds `[100, 500)`. The grant lasts
/// 30 ticks from tick 10. Each call takes fresh samples of both clocks
/// and revocation for this same synthetic request.
fn snapshot(unix: Timestamp, elapsed: Tick, revoked: bool) -> Inputs {
    Inputs {
        grant: status::Grant {
            reader: Principal(2),
            owner: Principal(1),
            job: JobId([0x22; 16]),
            window: WindowId([0x55; 16]),
            claimed: Tick(10),
            lifetime: Duration(30),
        },
        request: status::Request {
            subject: Principal(2),
            job: JobId([0x22; 16]),
            valid_from: Timestamp(100),
            valid_until: Timestamp(500),
        },
        facts: status::Facts {
            bound: true,
            revoked,
            window: WindowId([0x55; 16]),
            unix,
            elapsed,
        },
    }
}

/// Keep the clocks distinct until the generated packer places them
/// in words 4 and 8. Borrow all three arrays for one VM invocation.
/// The host budgets 34 instructions even if the grant is revoked.
fn evaluate(program: &Program<'_>, inputs: &Inputs) -> Result<bool, shikaku::Error> {
    let (flags, words, ids) = inputs.pack();
    let facts = Facts {
        flags: &flags,
        words: &words,
        ids: &ids,
    };
    program.evaluate(facts, 34)
}

fn main() -> Result<(), Box<dyn Error>> {
    let path = env::args_os().nth(1).ok_or("expected a status.shkc path")?;

    // Read one byte past the byte limit, including any wide literals.
    // Otherwise truncation here could turn an oversized input into a
    // complete, valid prefix. The host chooses which program to load.
    let mut bytes = Vec::new();
    File::open(path)?
        .take((MAX_PROGRAM_BYTES + 1) as u64)
        .read_to_end(&mut bytes)?;

    let program = load_status(&bytes)?;
    println!(
        "{} bytes, {} instructions",
        bytes.len(),
        program.instruction_count()
    );

    // Compare the VM with the standalone Rust decision on the same
    // snapshot. A VM error propagates before we have a Boolean to compare.
    let check = |unix, elapsed, revoked| {
        let inputs = snapshot(unix, elapsed, revoked);
        let decision = evaluate(&program, &inputs)?;
        assert_eq!(decision, inputs.allowed());
        Ok::<_, shikaku::Error>(decision)
    };

    // A cached receipt is usable only after both checks succeed. These are
    // independent possible deliveries of the same admitted request.
    let admitted = check(Timestamp(250), Tick(10), false)?;
    println!("admission: {admitted}");
    assert!(admitted);

    // The lease ends at tick 10 + 30 = 40. The certificate ends at Unix
    // second 500. Test each boundary while the other clock still passes.
    for (label, unix, elapsed, revoked, expected) in [
        ("still live", Timestamp(251), Tick(11), false, true),
        ("revoked", Timestamp(251), Tick(11), true, false),
        ("lease expired", Timestamp(280), Tick(40), false, false),
        (
            "certificate expired",
            Timestamp(500),
            Tick(12),
            false,
            false,
        ),
    ] {
        // The host can skip a delivery check after failed admission.
        // Within a single VM call, every require still runs.
        let disclose = admitted && check(unix, elapsed, revoked)?;
        println!("delivery ({label}): {disclose}");
        assert_eq!(disclose, expected);
    }
    Ok(())
}

#[test]
fn swapped_clocks_pass_validation_but_change_the_decision() {
    // This particular program has a four-byte header followed by 34
    // two-byte instructions. Redirect every word load (opcode 2) of
    // either clock, including both reads of the Unix sample.
    let original = load_status(status::PROGRAM).unwrap();
    let mut swapped = status::PROGRAM.to_vec();
    for pair in swapped[4..].chunks_exact_mut(2) {
        match pair {
            [2, 4] => pair[1] = 8,
            [2, 8] => pair[1] = 4,
            _ => (),
        }
    }
    let other = Program::validate(&swapped).unwrap();
    assert_eq!(other.instruction_count(), original.instruction_count());
    assert_eq!(other.requirements(), original.requirements());

    // Second 10 precedes the certificate and tick 250 is too late.
    // Reading those as second 250 and tick 10 would admit the request.
    let inputs = snapshot(Timestamp(10), Tick(250), false);
    assert_eq!(evaluate(&original, &inputs), Ok(false));
    assert_eq!(evaluate(&other, &inputs), Ok(true));
    assert!(load_status(&swapped).is_err());
}
