//! # Checking who can see the status of a remote command
//!
//! ShellGuard tracks a command on a remote machine as a job. The job's
//! owner can let another user, the *reader*, see a summary such as
//! "Pending" without handing over control of the job.
//!
//! ## About
//!
//! Picture a dashboard asking about the job. The server can save the
//! answer to that request in case the network loses a packet. The
//! summary stays fixed for that request. Permission to see it can change
//! while the dashboard waits. A *grant* records who can see which job's
//! status and for how long.
//!
//! The server is the *host*, the program that gathers the facts and acts
//! on the decision. Here a few Rust structs stand in for a live server.
//! We can advance time and revoke access without a network connection.
//!
//! We'll test one rule two ways. A virtual machine interprets bytecode
//! compiled from Shikaku. A generated Rust function evaluates the same
//! rule directly. Both must receive the very same facts.
//!
//! ## Example
//!
//! May the server still deliver a status reply if the first packet was lost?
//!
//! Reader 2 asks about a job owned by user 1. The server may record a
//! reply if the reader qualifies when the request arrives (admission).
//! Before sending that reply, including on a retry, it must check the
//! reader again. A grant can expire or be revoked while the reply waits.
//!
//! Run this from the repository root with Elan and Rust installed.
//!
//! ```sh
//! (
//!   cd lean
//!   lake build
//!   lake env lean --run Main.lean compile ../examples/status.shk ../status.shkc
//! )
//! cargo run -q --manifest-path rust/Cargo.toml --example status -- status.shkc
//! ```
//!
//! Expect successful admission followed by four possible deliveries. Only
//! the first passes. Each starts from the *same* admitted request and
//! samples both clocks and revocation again. This host prints decisions.
//! See [the Lean reference](../../lean/Shikaku/Reference.lean) for the
//! separate question of which summary to cache and which bytes to send.
//!
//! Follow the clocks from [the policy](../../examples/status.shk) through
//! [the generated bindings](../tests/fixtures/status_bindings.rs). The
//! certificate uses `facts.unix` in seconds. The grant uses `facts.elapsed`
//! in ticks. Both fit in a `u64`. How could a host accidentally exchange
//! them? Run the test at the bottom of this file to see the consequence.
//!
//! ```sh
//! cargo test --locked --manifest-path rust/Cargo.toml --example status
//! ```

#![forbid(unsafe_code)]

// The compiler's bindings command generates the input records, their
// placement in VM tables, the expected program, and a standalone Rust
// decision together. CI regenerates this module from the named entry.
#[path = "../tests/fixtures/status_bindings.rs"]
mod status;

use shikaku::{Facts, MAX_PROGRAM_BYTES, Program};
use status::{Duration, Inputs, JobId, Principal, Tick, Timestamp, WindowId};
use std::{env, error::Error, fs::File, io::Read};

/// Pin this example to one reviewed program. Updating it requires updating
/// the bindings too. A host that accepts policy revisions independently
/// also needs a way to agree on the [input contract](../../docs/INTERFACE.md).
fn load_status(bytes: &[u8]) -> Result<Program<'_>, Box<dyn Error>> {
    // Can these instructions run together? The virtual machine (VM)
    // checks the encoding, stack types, and resource limits without
    // reading a request.
    let program = Program::validate(bytes)?;

    // Is this the rule we selected? Swapping the clock loads preserves
    // all the resource limits. Compare the full byte sequence with the
    // program that was generated alongside the packer.
    if bytes != status::PROGRAM {
        return Err("expected the status program generated with these bindings".into());
    }
    Ok(program)
}

/// Assemble one synthetic snapshot. The grant states what the reader
/// may ask about. The request identifies who is asking and for which job.
/// The facts describe the exchange at the instant of this particular check.
fn snapshot(unix: Timestamp, elapsed: Tick, revoked: bool) -> Inputs {
    Inputs {
        // The restricted reader must differ from the owner. The grant
        // names one job in one window. A new window with the same job
        // ID would fail a separate comparison.
        grant: status::Grant {
            reader: Principal(2),
            owner: Principal(1),
            job: JobId([0x22; 16]),
            window: WindowId([0x55; 16]),
            claimed: Tick(10),
            lifetime: Duration(30),
        },

        // Subject 2 matches the granted reader, and both jobs contain
        // sixteen copies of 0x22. The certificate starts at second 100
        // and is already invalid at second 500.
        request: status::Request {
            subject: Principal(2),
            job: JobId([0x22; 16]),
            valid_from: Timestamp(100),
            valid_until: Timestamp(500),
        },

        // Hold the exchange binding and window fixed. Supply revocation
        // and the two clock readings anew on every call. The generated
        // types catch a Tick passed as a Timestamp, but the host must
        // still get each value from the right source.
        facts: status::Facts {
            bound: true,
            revoked,
            window: WindowId([0x55; 16]),
            unix,
            elapsed,
        },
    }
}

/// Translate named records to the scalar VM's three input tables.
/// Compare `Inputs::pack` with [`Status.facts`](../../lean/Shikaku/Status.lean).
/// Both must follow the policy's `entry` assignments.
fn evaluate(program: &Program<'_>, inputs: &Inputs) -> Result<bool, shikaku::Error> {
    // These arrays have two flags, nine words, and four IDs. The two
    // clocks lose their type names here. Words 3, 4, 5 hold certificate
    // start, Unix time, and end. Words 6, 7, 8 hold claim tick, lifetime
    // in ticks, and current tick. Their positions now carry the meaning.
    let (flags, words, ids) = inputs.pack();

    // status::Facts above is just one source record. shikaku::Facts
    // below borrows the complete packed snapshot, including the grant
    // and request, for the duration of the call.
    let facts = Facts {
        flags: &flags,
        words: &words,
        ids: &ids,
    };

    // Even a revoked request needs 34 instructions. The VM checks the
    // full budget up front and evaluates every requirement.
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

    // This particular file is 4 header bytes plus 34 pairs, or 72 bytes.
    // The validated program borrows its instructions from bytes, which
    // stays alive while we reuse the program across snapshots.
    let program = load_status(&bytes)?;
    println!(
        "{} bytes, {} instructions",
        bytes.len(),
        program.instruction_count()
    );

    // Compare two ways of running the rule on the same snapshot. The VM
    // interprets instructions. Inputs::allowed runs generated Rust directly.
    // Both use pack(), so agreement alone cannot detect a shared slot error.
    // A VM error propagates before we have a decision to compare.
    let check = |unix, elapsed, revoked| {
        let inputs = snapshot(unix, elapsed, revoked);
        let decision = evaluate(&program, &inputs)?;
        assert_eq!(decision, inputs.allowed());
        Ok::<_, shikaku::Error>(decision)
    };

    // At admission, 100 <= 250 < 500 and the grant is exactly zero ticks
    // old. The lower bound is inclusive, so both time checks pass.
    let admitted = check(Timestamp(250), Tick(10), false)?;
    println!("admission: {admitted}");
    assert!(admitted);

    // First advance both clocks a little. Then change only revocation.
    // The last two cases isolate the excluded upper endpoints. At tick 40
    // the age reaches 40 - 10 = 30 ticks. At second 500 the certificate
    // test asks whether 500 < 500. Either failure blocks delivery.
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
        // Hosts must remember admission. A successful delivery check
        // cannot create a receipt that was never authorized. Rust's &&
        // can skip the second call if admission failed. Here we have
        // already asserted successful admission for this demonstration.
        let disclose = admitted && check(unix, elapsed, revoked)?;
        println!("delivery ({label}): {disclose}");
        assert_eq!(disclose, expected);
    }
    Ok(())
}

/// Why insist on byte identity when all the input lengths match? Test
/// a change to the program itself, beyond the point where Rust's newtypes
/// protect us from [mixing clock fields](../tests/ui/status_clocks.rs).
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

    // Both replacements load a word and leave the same type on the stack.
    // Both slots are still used. Validation has no basis for rejecting
    // this program, even though the clock readings now trade places.
    let other = Program::validate(&swapped).unwrap();
    assert_eq!(other.instruction_count(), original.instruction_count());
    assert_eq!(other.requirements(), original.requirements());

    // Second 10 precedes the certificate and tick 250 is too late.
    // Reading those as second 250 and tick 10 would admit the request.
    let inputs = snapshot(Timestamp(10), Tick(250), false);
    assert_eq!(evaluate(&original, &inputs), Ok(false));
    assert_eq!(evaluate(&other, &inputs), Ok(true));

    // Our loader rejects the altered program before the first evaluation.
    assert!(load_status(&swapped).is_err());
}
