//! How many ways can we start a shortest addition overflow test?
//!
//! The two operand signs and the wrapped sum sign require a one on
//! rows 3 and 4. Even an arbitrarily long suffix must distinguish those
//! rows from every row that needs a zero. Compare this information test
//! with the shortest feasible suffix from the public API.

use std::collections::BTreeMap;
use superoptimize::boolean::{INPUTS, synthesize_from};

const OVERFLOW: u8 = (1 << 3) | (1 << 4);

// Compare pairs of original inputs directly, independently of the
// synthesis algorithm's masks. Include the read-only third register.
fn determines_overflow(live: [u8; 3]) -> bool {
    for a in 0..8 {
        for b in 0..a {
            let same = |v: u8| (v >> a) & 1 == (v >> b) & 1;
            if !same(OVERFLOW) && live.into_iter().all(same) {
                return false;
            }
        }
    }
    true
}

#[test]
fn count_prefixes_at_each_exact_length() {
    // Several instructions can leave the same columns. Record how
    // many programs reached each state, including redundant updates.
    let mut states = BTreeMap::from([(INPUTS, 1_usize)]);
    for (depth, (distinct, viable, programs)) in [
        (1, 1, 1),
        (15, 5, 8),
        (127, 18, 68),
        (746, 51, 600),
        (2_907, 153, 5_472),
        (6_669, 397, 51_608),
    ]
    .into_iter()
    .enumerate()
    {
        let mut viable_states = 0;
        let mut viable_programs = 0;
        let mut within_three = 0;
        let mut next = BTreeMap::new();
        for (&live, &count) in &states {
            // Reachable states and this target preserve zero. Here
            // every consistent partition admits a suffix in <= 5 steps.
            let suffix = synthesize_from(OVERFLOW, live);
            assert_eq!(suffix.is_some(), determines_overflow(live));
            if let Some(p) = suffix {
                assert!(p.len() <= 5 && p.computes(OVERFLOW, live));
                viable_states += 1;
                viable_programs += count;
                if depth + p.len() <= 3 {
                    within_three += count;
                }
            }

            // Generate all 2 destinations x 3 sources x 3 gates.
            // Start over at each depth so a no-op still counts.
            if depth < 5 {
                for dst in 0..2 {
                    let lhs = live[dst];
                    for rhs in live {
                        for value in [lhs & rhs, lhs | rhs, lhs ^ rhs] {
                            let mut updated = live;
                            updated[dst] = value;
                            *next.entry(updated).or_default() += count;
                        }
                    }
                }
            }
        }
        assert_eq!(states.len(), distinct);
        assert_eq!(
            states.values().sum::<usize>(),
            18_usize.pow(u32::try_from(depth).unwrap())
        );
        assert_eq!((viable_states, viable_programs), (viable, programs));
        if depth == 1 {
            assert_eq!(within_three, 2);
        }
        states = next;
    }
}

#[test]
fn reversible_updates_can_leave_different_costs() {
    let [x, y, z] = INPUTS;
    // Repeating either XOR recovers x. Both states still distinguish
    // all eight rows, but only the second can finish in two more steps.
    let slow = synthesize_from(OVERFLOW, [x ^ y, y, z]).unwrap();
    let fast = synthesize_from(OVERFLOW, [x ^ z, y, z]).unwrap();
    assert_eq!((slow.len(), fast.len()), (3, 2));

    // All inputs remain distinct here too. A target that asks for a
    // one on the all-zero input still needs a gate outside this grammar.
    assert!(synthesize_from(1, INPUTS).is_none());
}
