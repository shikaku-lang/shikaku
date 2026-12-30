//! Does a named status snapshot reach exactly the slots in
//! [Status.facts](../../lean/Shikaku/Status.lean)? Check the packing
//! separately from the decisions: swapping the job IDs, for example,
//! leaves the result of their equality test unchanged.

#[path = "fixtures/status_aot.rs"]
mod direct;
#[path = "fixtures/status_bindings.rs"]
mod generated;

#[cfg(kani)]
#[path = "fixtures/status.rs"]
mod raw;

use generated::{Duration, Inputs, JobId, Principal, Tick, Timestamp, WindowId};
use shikaku::{Facts, Program};

// Read the independent Lean fixture in column order. The certificate
// bounds and Unix sample are seconds, the claim and elapsed samples
// are monotonic ticks, and the lifetime counts ticks between samples.
fn snapshot(flags: [bool; 2], words: [u64; 9], ids: [[u8; 16]; 4]) -> Inputs {
    let [bound, revoked] = flags;
    let [
        reader,
        owner,
        subject,
        from,
        unix,
        until,
        claimed,
        lifetime,
        elapsed,
    ] = words;
    let [job, grant_job, window, grant_window] = ids;

    Inputs {
        grant: generated::Grant {
            reader: Principal(reader),
            owner: Principal(owner),
            job: JobId(grant_job),
            window: WindowId(grant_window),
            claimed: Tick(claimed),
            lifetime: Duration(lifetime),
        },
        request: generated::Request {
            subject: Principal(subject),
            job: JobId(job),
            valid_from: Timestamp(from),
            valid_until: Timestamp(until),
        },
        facts: generated::Facts {
            bound,
            revoked,
            window: WindowId(window),
            unix: Timestamp(unix),
            elapsed: Tick(elapsed),
        },
    }
}

// Pass the same named values to the direct predicate without consulting
// pack(). In particular, a timestamp cannot silently become a tick.
fn direct_status(input: &Inputs) -> bool {
    direct::Inputs {
        grant: direct::Grant {
            reader: direct::Principal(input.grant.reader.0),
            owner: direct::Principal(input.grant.owner.0),
            job: direct::JobId(input.grant.job.0),
            window: direct::WindowId(input.grant.window.0),
            claimed: direct::Tick(input.grant.claimed.0),
            lifetime: direct::Duration(input.grant.lifetime.0),
        },
        request: direct::Request {
            subject: direct::Principal(input.request.subject.0),
            job: direct::JobId(input.request.job.0),
            valid_from: direct::Timestamp(input.request.valid_from.0),
            valid_until: direct::Timestamp(input.request.valid_until.0),
        },
        facts: direct::Facts {
            bound: input.facts.bound,
            revoked: input.facts.revoked,
            window: direct::WindowId(input.facts.window.0),
            unix: direct::Timestamp(input.facts.unix.0),
            elapsed: direct::Tick(input.facts.elapsed.0),
        },
    }
    .status()
}

#[test]
fn packing_preserves_every_slot() {
    // Distinguish every value within each table. Give the four IDs
    // disjoint runs of 16 distinct bytes, 1 through 64 in wire order,
    // so swapping slots or permuting bytes changes the table.
    let flags = [true, false];
    let words = [11, 22, 33, 44, 55, 66, 77, 88, 99];
    let ids = [1_u8, 17, 33, 49].map(|first| core::array::from_fn(|i| first + i as u8));
    assert_eq!(snapshot(flags, words, ids).pack(), (flags, words, ids));
}

// Leave all 2 + 9 * 64 + 4 * 128 input bits symbolic. The independent
// column assignments above followed by the generated packer must be
// the identity, even when every field of a given type differs.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(73)]
fn status_packing_preserves_tables() {
    let flags = kani::any();
    let words = kani::any();
    let ids = kani::any();
    let inputs = snapshot(flags, words, ids);

    // Array equality can use memcmp. Nine words occupy 72 bytes,
    // more than four 16-byte IDs. Include the loop exit in the bound.
    assert!(inputs.pack() == (flags, words, ids));

    // Connect the typed method to the exact function already checked
    // against the VM by fixed_status_matches_specialization.
    assert!(direct_status(&inputs) == inputs.allowed());
    assert!(inputs.allowed() == raw::allowed(flags, words, ids));
}

// The fixture encodes each byte as two hex digits in wire order.
fn hex<const N: usize>(text: &str) -> [u8; N] {
    assert!(text.is_ascii() && text.len() == 2 * N);
    core::array::from_fn(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap())
}

#[test]
fn bindings_match_shellguard() {
    // Pin the embedded program to the same 72 bytes as Status.program
    // before taking the oracle's decisions as expectations for it.
    let mut rows = include_str!("fixtures/status.txt").lines();
    assert_eq!(generated::PROGRAM, hex::<72>(rows.next().unwrap()));
    let program = Program::validate(generated::PROGRAM).unwrap();
    assert_eq!(
        rows.next().unwrap(),
        "case allowed bound revoked reader owner subject from unix until claimed lifetime elapsed job grantJob window grantWindow"
    );

    let mut count = 0;
    for row in rows {
        let mut cols = row.split_ascii_whitespace();
        let case = cols.next().unwrap();
        let expected: bool = cols.next().unwrap().parse().unwrap();
        let inputs = snapshot(
            core::array::from_fn(|_| cols.next().unwrap().parse().unwrap()),
            core::array::from_fn(|_| cols.next().unwrap().parse().unwrap()),
            core::array::from_fn(|_| hex(cols.next().unwrap())),
        );
        assert_eq!(cols.next(), None);

        // Compare both consumers of the generated bindings to the
        // independent decision. A shared packing mistake could otherwise
        // produce two identical wrong answers.
        let (flags, words, ids) = inputs.pack();
        let facts = Facts {
            flags: &flags,
            words: &words,
            ids: &ids,
        };
        assert_eq!(direct_status(&inputs), expected, "{case}");
        assert_eq!(inputs.allowed(), expected, "{case}");
        assert_eq!(program.evaluate(facts, 34), Ok(expected), "{case}");
        count += 1;
    }
    assert_eq!(count, 17);
}
