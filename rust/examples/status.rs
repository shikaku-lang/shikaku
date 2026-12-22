//! Supply a synthetic exchange to the compiled status policy.
//!
//! Run the commands in [the walkthrough](../../docs/THREE-WAYS.md) first.
//! This host assumes the local build of [status.shk](../../examples/status.shk).
//! Follow one check across the three representations by comparing its
//! `entry` block, `Status.facts` in [Lean](../../lean/Shikaku/Status.lean),
//! and the slices below. The VM sees only the last of these.

#![forbid(unsafe_code)]

use shikaku::{Facts, MAX_INSTRUCTIONS, Program};
use std::{env, error::Error, fs::File, io::Read};

fn main() -> Result<(), Box<dyn Error>> {
    let path = env::args_os().nth(1).ok_or("expected a status.shkc path")?;

    // Read one byte past the largest legal file (header plus pairs).
    // Otherwise truncation here could turn an oversized input into a
    // complete, valid prefix. The host chooses which program to load.
    let mut bytes = Vec::new();
    File::open(path)?
        .take((4 + 2 * MAX_INSTRUCTIONS + 1) as u64)
        .read_to_end(&mut bytes)?;

    // Validate once. Every complete evaluation follows the same 34
    // instructions, even after revocation makes the answer inevitable.
    let program = Program::validate(&bytes)?;
    println!(
        "{} bytes, {} instructions",
        bytes.len(),
        program.instruction_count()
    );

    // Both job IDs are 0x22 repeated and both window IDs are 0x55
    // repeated. This satisfies the two ID comparisons in matches.
    // No argument list or ready token crosses the policy boundary.
    let ids = [[0x22; 16], [0x22; 16], [0x55; 16], [0x55; 16]];

    // Reader 2 is the requesting subject and is distinct from owner 1.
    // Hold that grant and request fixed. Each call samples revocation,
    // Unix time in seconds, and elapsed ticks on a separate clock.
    let check = |unix, elapsed, revoked| {
        let facts = Facts {
            flags: &[true, revoked],
            // reader, owner, subject, certificate start, Unix time, certificate
            // end, claim tick, lifetime in ticks, elapsed ticks
            words: &[2, 1, 2, 100, unix, 500, 10, 30, elapsed],
            ids: &ids,
        };
        program.evaluate(facts, 34)
    };

    // A cached receipt is usable only after both checks succeed. These are
    // independent possible deliveries of the same admitted request.
    let admitted = check(250, 10, false)?;
    println!("admission: {admitted}");
    assert!(admitted);

    // The lease ends at tick 10 + 30 = 40. The certificate ends at Unix
    // second 500. Test each boundary while the other clock still passes.
    for (label, unix, elapsed, revoked, expected) in [
        ("still live", 251, 11, false, true),
        ("revoked", 251, 11, true, false),
        ("lease expired", 280, 40, false, false),
        ("certificate expired", 500, 12, false, false),
    ] {
        // The host can skip a delivery check after failed admission.
        // Within a single VM call, every require still runs.
        let disclose = admitted && check(unix, elapsed, revoked)?;
        println!("delivery ({label}): {disclose}");
        assert_eq!(disclose, expected);
    }
    Ok(())
}
