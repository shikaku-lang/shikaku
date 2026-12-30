//! Does the search return a checked witness, an LRAT log, or neither?
//! Exercise all three results on the graph from the Lean experiment.

#![cfg(feature = "sat")]

use shikaku_extensions::sat::{Error, Outcome, Problem};

#[test]
fn two_three_and_interruption() {
    let inputs: [&[usize]; 8] = [&[], &[], &[], &[], &[0, 1], &[2, 3], &[4, 5], &[4, 6]];
    let two = Problem::new(&inputs, &[7], 2).unwrap();
    let three = Problem::new(&inputs, &[7], 3).unwrap();
    assert_eq!(two.cnf().clauses.len(), 625);
    assert_eq!(three.cnf().clauses.len(), 737);

    // A failed attempt at the smaller bound leaves both answers open.
    assert!(matches!(two.search(0).unwrap(), Outcome::Interrupted));
    assert!(matches!(three.search(0).unwrap(), Outcome::Interrupted));
    assert!(matches!(
        three.search(10_000).unwrap(),
        Outcome::Found { peak: 3, .. }
    ));
    let Outcome::Refutation(proof) = two.search(10_000).unwrap() else {
        panic!("no two-slot refutation");
    };
    // The Lean CI step checks the full proof against the exact clauses.
    assert!(!proof.to_lrat().unwrap().is_empty());
}

#[test]
fn malformed_inputs_are_not_refutations() {
    assert!(matches!(
        Problem::new(&[&[]; 9], &[], 0),
        Err(Error::TooLarge)
    ));
    assert!(matches!(
        Problem::new(&[&[1]], &[], 0),
        Err(Error::BadIndex)
    ));
    assert!(matches!(
        Problem::new(&[&[]], &[usize::MAX], 0),
        Err(Error::BadIndex)
    ));
}

#[test]
fn check_empty_and_repeated_inputs() {
    // The empty graph needs no slots. A bound larger than the graph
    // admits any peak and must not overflow when constructing subsets.
    let empty = Problem::new(&[], &[], 0).unwrap();
    assert!(matches!(
        empty.search(0).unwrap(),
        Outcome::Found { peak: 0, .. }
    ));
    let repeated = Problem::new(&[&[], &[0, 0]], &[0, 1, 1], usize::MAX).unwrap();
    assert!(matches!(
        repeated.search(100).unwrap(),
        Outcome::Found { peak: 2, .. }
    ));
}
