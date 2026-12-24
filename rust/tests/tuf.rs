//! Can a later delegation supply a file after an earlier miss?
//! In [the policy](../../examples/tuf.shk), terminating A can still
//! authorize C, but a miss in that subtree then rules out sibling B.
//! Compile the [example](../../docs/TUF.md) before running these tests.
//! CI uses the actual compiler output, with no second copy of the bytes.

use shikaku::{Error, Facts, Program};
use std::fs;

const REPLACE: u64 = 0;
const FRESH: u64 = 1;
const REUSE: u64 = 2;
const SELECT: u64 = 3;
const ACCEPT: u64 = 4;
const PROVISION: u64 = 5;

const A: u64 = 0;
const C: u64 = 1;
const B: u64 = 2;

#[derive(Clone, Copy)]
struct Update {
    flags: [bool; 16],
    words: [u64; 28],
}

// At second 100 all metadata is live. A matches, terminates, and misses.
// C and B both list the file. Two verified keys belong to one account.
const SAMPLE: Update = Update {
    flags: [
        true, true, false, // A: matches, terminates, lists
        true, false, true, // C: matches, terminates, lists
        true, true, // B: matches, lists
        true, false, // previous timestamp, no key rotation
        true, false, true, // verified top level, no direct hit, good file
        true, true, true, // snapshot binds A, C, and B
    ],
    words: [
        ACCEPT, C, 100, 150, 110, 120, 130, // query, role, start, top-level expiries
        7, 8, 10, 10, // old/new timestamp and referenced snapshot versions
        // Each role: keys, threshold, version, snapshot's version, expiry.
        1, 1, 3, 3, 140, // A
        2, 2, 4, 4, 141, // C
        3, 2, 5, 5, 142, // B
        1, 2, // distinct accounts and local minimum
    ],
};

impl Update {
    fn ask(mut self, program: Program<'_>, query: u64, role: u64) -> bool {
        self.words[..2].copy_from_slice(&[query, role]);
        let facts = Facts {
            flags: &self.flags,
            words: &self.words,
            ids: &[],
        };
        program
            .evaluate(facts, program.instruction_count())
            .unwrap()
    }

    // TUF 1.0.37 section 5.6.7. Walk the tree in order, independently
    // of the policy's three predicates for proposed winners. An invalid
    // visited role ends the search before its listing can be trusted.
    fn walk(self) -> Option<u64> {
        let [
            a_matches,
            a_stops,
            a_lists,
            c_matches,
            c_stops,
            c_lists,
            b_matches,
            b_lists,
            ..,
            a_bound,
            c_bound,
            b_bound,
        ] = self.flags;
        if a_matches {
            if !a_bound {
                return None;
            }
            if a_lists {
                return Some(A);
            }

            // Only a matching A can introduce C. Termination takes
            // effect after searching the matching role's descendants.
            if c_matches {
                if !c_bound {
                    return None;
                }
                if c_lists {
                    return Some(C);
                }
                if c_stops {
                    return None;
                }
            }
            if a_stops {
                return None;
            }
        }
        (b_matches && b_bound && b_lists).then_some(B)
    }
}

#[test]
#[ignore = "requires the Lean compiler output; see docs/TUF.md"]
fn delegation_order() {
    let bytes = fs::read("../tuf.shkc").unwrap();
    let p = Program::validate(&bytes).unwrap();

    // Eight lookup bits and three independent snapshot bindings give
    // 2^11 cases. Compare every proposed role, including all three
    // denials when the walk finds no winner. Other checks pass here.
    for bits in 0..(1 << 11) {
        let mut u = SAMPLE;
        for (bit, slot) in (0..8).chain(13..16).enumerate() {
            u.flags[slot] = bits & (1 << bit) != 0;
        }
        let winner = u.walk();
        for role in [A, C, B] {
            for query in [SELECT, ACCEPT] {
                assert_eq!(
                    u.ask(p, query, role),
                    winner == Some(role),
                    "flags={:?}, query={query}, role={role}",
                    u.flags
                );
            }
        }
    }
}

#[test]
#[ignore = "requires the Lean compiler output; see docs/TUF.md"]
fn timestamp_replacement() {
    let bytes = fs::read("../tuf.shkc").unwrap();
    let p = Program::validate(&bytes).unwrap();
    let mut u = SAMPLE;
    assert!(u.ask(p, REPLACE, A));

    // Both equal and older versions fail to replace. A newer timestamp
    // naming an older snapshot also fails, even with valid signatures.
    for (timestamp, snapshot) in [(7, 10), (6, 10), (8, 9)] {
        u.words[8] = timestamp;
        u.words[10] = snapshot;
        assert!(!u.ask(p, REPLACE, A));
    }

    // First use and a verified key rotation each remove the old floor.
    // Neither can excuse a zero version or an expired root or timestamp.
    u.words[8] = 1;
    for state in [[false, false], [true, true]] {
        u.flags[8..10].copy_from_slice(&state);
        assert!(u.ask(p, REPLACE, A));
        for (slot, value) in [(8, 0), (10, 0), (3, 100), (4, 100)] {
            let mut invalid = u;
            invalid.words[slot] = value;
            assert!(!invalid.ask(p, REPLACE, A));
        }
    }
}

#[test]
#[ignore = "requires the Lean compiler output; see docs/TUF.md"]
fn cached_metadata_and_target_bytes() {
    let bytes = fs::read("../tuf.shkc").unwrap();
    let p = Program::validate(&bytes).unwrap();
    assert!(SAMPLE.ask(p, FRESH, A));
    assert!(SAMPLE.ask(p, ACCEPT, C));

    // Expiry is exclusive for all four top-level roles. Neither a
    // fresh child nor a good file compensates for a stale parent.
    for slot in 3..=6 {
        let mut u = SAMPLE;
        u.words[slot] = u.words[2];
        assert!(!u.ask(p, FRESH, A));
        assert!(!u.ask(p, ACCEPT, C));
    }

    // Reuse checks this edge, independently of whether it wins. Change
    // one fact at a time: signer authorization, quorum, version, and
    // expiration. A and C are needed for C to win, but B is unvisited.
    for (role, base) in [(A, 11), (C, 16), (B, 21)] {
        assert!(SAMPLE.ask(p, REUSE, role));
        for (offset, value) in [(0, 0), (1, 0), (1, 4), (2, 0), (3, 6), (4, 100)] {
            let mut u = SAMPLE;
            u.words[base + offset] = value;
            assert!(!u.ask(p, REUSE, role));
            assert_eq!(u.ask(p, ACCEPT, C), role == B);
        }
    }

    // A direct top-level listing preempts all descendants. A failed
    // refresh or a bad download cannot authorize a file from any role.
    for slot in [10, 11, 12] {
        let mut u = SAMPLE;
        u.flags[slot] = !u.flags[slot];
        assert_eq!(u.ask(p, SELECT, C), slot != 11);
        for role in [A, C, B] {
            assert!(!u.ask(p, ACCEPT, role));
        }
    }
}

#[test]
#[ignore = "requires the Lean compiler output; see docs/TUF.md"]
fn optional_account_threshold() {
    let bytes = fs::read("../tuf.shkc").unwrap();
    let p = Program::validate(&bytes).unwrap();
    let mut u = SAMPLE;
    assert!(u.ask(p, ACCEPT, C));
    assert!(!u.ask(p, PROVISION, C));

    // Two accounts now meet the local rule. They cannot replace a
    // missing signature. A zero local threshold is not a valid rule.
    u.words[26] = 2;
    assert!(u.ask(p, PROVISION, C));
    u.words[16] = 1;
    assert!(!u.ask(p, ACCEPT, C));
    u.words[27] = 0;
    assert!(!u.ask(p, PROVISION, C));
}

#[test]
#[ignore = "requires the Lean compiler output; see docs/TUF.md"]
fn complete_inputs() {
    let bytes = fs::read("../tuf.shkc").unwrap();
    let p = Program::validate(&bytes).unwrap();
    assert_eq!(p.instruction_count(), 546);
    assert_eq!(p.requirements().stack_depth, 21);
    assert!(!SAMPLE.ask(p, 6, C));
    assert!(!SAMPLE.ask(p, ACCEPT, 3));

    // The final account slot is inactive for AcceptTarget, but all
    // arms execute. A missing slot or short budget is not a denial.
    let mut facts = Facts {
        flags: &SAMPLE.flags,
        words: &SAMPLE.words,
        ids: &[],
    };
    assert_eq!(p.evaluate(facts, 545), Err(Error::BudgetExceeded));
    facts.words = &SAMPLE.words[..27];
    assert_eq!(p.evaluate(facts, 546), Err(Error::MissingInput));
}
