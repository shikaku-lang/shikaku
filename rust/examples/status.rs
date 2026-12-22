//! Supply a synthetic exchange to the compiled status policy.
//!
//! This demo expects the local build of examples/status.shikaku. Validation
//! checks program shape. The host still chooses which policy to trust.

#![forbid(unsafe_code)]

use shikaku::{Facts, MAX_INSTRUCTIONS, Program};
use std::{env, error::Error, fs::File, io::Read};

fn main() -> Result<(), Box<dyn Error>> {
    let path = env::args_os().nth(1).ok_or("expected a status.shk path")?;
    let mut bytes = Vec::new();
    File::open(path)?
        .take((4 + 2 * MAX_INSTRUCTIONS + 1) as u64)
        .read_to_end(&mut bytes)?;
    let program = Program::validate(&bytes)?;
    println!(
        "{} bytes, {} instructions",
        bytes.len(),
        program.instruction_count()
    );

    // Only the public grant, request, and sampled facts cross the boundary.
    // There is no slot for an owner's argument list or ready token.
    let ids = [[0x22; 16], [0x22; 16], [0x55; 16], [0x55; 16]];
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
    for (label, unix, elapsed, revoked, expected) in [
        ("still live", 251, 11, false, true),
        ("revoked", 251, 11, true, false),
        ("lease expired", 280, 40, false, false),
        ("certificate expired", 500, 12, false, false),
    ] {
        let disclose = admitted && check(unix, elapsed, revoked)?;
        println!("delivery ({label}): {disclose}");
        assert_eq!(disclose, expected);
    }
    Ok(())
}
