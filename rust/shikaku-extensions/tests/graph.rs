//! Does the linear checker agree with counting live values from scratch
//! after every step? Check the scheduling example and every three-node graph.

#![cfg(feature = "graph")]

use shikaku_extensions::graph::peak_live;

#[test]
fn the_schedule_is_a_const_witness() {
    // p = f(a, b), q = g(c, d), r = h(p, q), s = k(p, r).
    // Node p stays live across r because s uses it again.
    const INPUTS: [&[usize]; 8] = [&[], &[], &[], &[], &[0, 1], &[2, 3], &[4, 5], &[4, 6]];
    const SOURCE: Option<usize> = peak_live(&INPUTS, &[7], &[0, 1, 2, 3, 4, 5, 6, 7]);
    const SCHEDULED: Option<usize> = peak_live(&INPUTS, &[7], &[3, 2, 5, 1, 0, 4, 6, 7]);
    assert_eq!(SOURCE, Some(4));
    assert_eq!(SCHEDULED, Some(3));
}

#[test]
fn last_use_frees_one_slot_even_when_an_input_occurs_twice() {
    let inputs: [&[usize]; 3] = [&[], &[0, 0], &[1, 1]];
    let order = [0, 1, 2];
    assert_eq!(peak_live(&inputs, &[2], &order), Some(1));
    assert_eq!(peak_live(&inputs, &[0, 0, 2], &order), Some(2));
    assert_eq!(peak_live(&inputs, &[0, 1, 2], &order), Some(3));
}

#[test]
fn empty_or_unused_values_need_no_slots() {
    assert_eq!(peak_live(&[], &[], &[]), Some(0));
    assert_eq!(peak_live(&[&[], &[]], &[], &[1, 0]), Some(0));
    assert_eq!(peak_live(&[&[], &[0]], &[], &[0, 1]), Some(1));
}

#[test]
fn invalid_orders_and_indices_fail_even_with_no_outputs() {
    let pair: [&[usize]; 2] = [&[], &[0]];
    assert_eq!(peak_live(&pair, &[], &[0]), None);
    assert_eq!(peak_live(&pair, &[], &[0, 1, 0]), None);
    assert_eq!(peak_live(&pair, &[], &[0, 0]), None);
    assert_eq!(peak_live(&pair, &[], &[1, 0]), None);
    assert_eq!(peak_live(&pair, &[], &[0, usize::MAX]), None);
    assert_eq!(peak_live(&pair, &[2], &[0, 1]), None);
    assert_eq!(peak_live(&[&[usize::MAX]], &[], &[0]), None);
    assert_eq!(peak_live(&[&[0]], &[], &[0]), None);
    assert_eq!(peak_live(&[&[1], &[0]], &[], &[0, 1]), None);
}

// The caller supplies a permutation. A boundary separates completed
// steps from pending ones. Count completed producers with an output
// or a pending user, without ever calculating a last-use index.
fn direct(inputs: &[&[usize]; 3], outputs: &[usize], order: &[usize; 3]) -> Option<usize> {
    let mut peak = 0;
    for (i, &node) in order.iter().enumerate() {
        if !inputs[node].iter().all(|input| order[..i].contains(input)) {
            return None;
        }
        let (done, pending) = order.split_at(i + 1);
        let live = done
            .iter()
            .filter(|value| {
                outputs.contains(value) || pending.iter().any(|&user| inputs[user].contains(value))
            })
            .count();
        peak = peak.max(live);
    }
    Some(peak)
}

#[test]
fn all_three_node_graphs() {
    // Independently choose each input set and the output set. This
    // covers all 8^3 graphs, including self-loops and longer cycles.
    const SETS: [&[usize]; 8] = [&[], &[0], &[1], &[2], &[0, 1], &[0, 2], &[1, 2], &[0, 1, 2]];
    const ORDERS: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    for a in SETS {
        for b in SETS {
            for c in SETS {
                let inputs = [a, b, c];
                for outputs in SETS {
                    let peaks = ORDERS.map(|order| {
                        let expected = direct(&inputs, outputs, &order);
                        assert_eq!(
                            peak_live(&inputs, outputs, &order),
                            expected,
                            "{inputs:?}, {outputs:?}, {order:?}"
                        );
                        expected
                    });
                    // For each possible peak, is at least one of
                    // the six permutations a witness?
                    #[cfg(feature = "sat")]
                    check_bounds(&inputs, outputs, peaks);
                    #[cfg(not(feature = "sat"))]
                    let _ = peaks;
                }
            }
        }
    }
}

#[cfg(feature = "sat")]
fn check_bounds(inputs: &[&[usize]; 3], outputs: &[usize], peaks: [Option<usize>; 6]) {
    use shikaku_extensions::sat::{Outcome, Problem};

    let minimum = peaks.into_iter().flatten().min();
    for limit in 0..=3 {
        let problem = Problem::new(inputs, outputs, limit).unwrap();
        let feasible = match problem.search(1000).unwrap() {
            Outcome::Found { order, peak } => {
                assert_eq!(direct(inputs, outputs, &order), Some(peak));
                assert!(peak <= limit);
                true
            }
            Outcome::Refutation(_) => false,
            Outcome::Interrupted => panic!("small search exhausted its allowance"),
        };
        assert_eq!(
            feasible,
            minimum.is_some_and(|k| k <= limit),
            "{inputs:?}, {outputs:?}, limit {limit}"
        );
    }
}
