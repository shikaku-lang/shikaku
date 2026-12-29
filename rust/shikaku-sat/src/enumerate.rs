// Adapted by the Shikaku developers from Paul Tristan Wagner's SMT-Rex.
// See README.md for the upstream revision and changes.

//! Does the solver agree with a truth table? For up to 24 variables,
//! enumerate every assignment and check it against all input clauses.

use crate::dimacs::Cnf;
use alloc::vec::Vec;

/// Returns `Some(model)` (indexed by variable) if satisfiable, else `None`. Panics if the
/// instance is too large to enumerate.
pub fn solve(cnf: &Cnf) -> Option<Vec<bool>> {
    let n = cnf.num_vars;
    assert!(
        n <= 24,
        "enumerate::solve is only for small instances (n={n})"
    );
    for bits in 0u64..(1u64 << n) {
        let model: Vec<bool> = (0..n).map(|v| (bits >> v) & 1 == 1).collect();
        if model_satisfies(cnf, &model) {
            return Some(model);
        }
    }
    None
}

/// Check both the declared arity and every literal index before accepting
/// a candidate from outside the solver.
pub fn model_satisfies(cnf: &Cnf, model: &[bool]) -> bool {
    model.len() == cnf.num_vars
        && cnf.clauses.iter().all(|clause| {
            clause.iter().all(|l| l.var().index() < model.len())
                && clause
                    .iter()
                    .any(|l| model[l.var().index()] != l.is_negated())
        })
}
