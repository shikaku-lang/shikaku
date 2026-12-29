// Adapted by the Shikaku developers from Paul Tristan Wagner's SMT-Rex.
// See README.md for the upstream revision and changes.

//! Can any assignment satisfy every clause? For example, if a request needs
//! a grant and the grant is absent, the request must be false.
//!
//! ```
//! use shikaku_sat::{SolveResult, Solver, Var};
//!
//! let request = Var::from_index(0).pos();
//! let grant = Var::from_index(1).pos();
//! let mut solver = Solver::new();
//! solver.enable_proof();
//! solver.add_clause(&[!request, grant]);
//! solver.add_clause(&[!grant]);
//! assert_eq!(solver.solve_with_budget(0), SolveResult::Sat(vec![false, false]));
//!
//! // Requiring the request now contradicts the two original clauses.
//! solver.add_clause(&[request]);
//! assert_eq!(solver.solve(), SolveResult::Unsat);
//! let certificate = solver.take_proof().unwrap().to_lrat().unwrap();
//! assert!(!certificate.is_empty());
//! ```
//!
//! The solver needs an allocator. Verify the model against the original
//! question or check the refutation independently before relying on it.
//! A decision limit bounds guesses only. Propagation, memory, and proof
//! size depend on the input and the search.
//!
//! - [`cdcl::Solver`]: the CDCL solver, optionally driving a theory (DPLL(T)).
//! - [`dimacs`]: DIMACS CNF reader.
//! - [`enumerate`]: brute-force oracle for differential testing.
//! - [`proof`]: LRAT-style proof log.

#![no_std]

extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

pub mod cdcl;
pub mod dimacs;
pub mod enumerate;
mod heap;
pub mod lit;
pub mod proof;
pub mod theory;

pub use cdcl::{SolveResult, Solver};
pub use dimacs::Cnf;
pub use lit::{Lbool, Lit, Var};
pub use theory::{NoTheory, Theory};

/// Solve a parsed CNF with a fresh solver.
///
/// # Panics
/// A manually assembled formula must declare every variable it uses.
pub fn solve_cnf(cnf: &Cnf) -> SolveResult {
    let mut s = Solver::new();
    s.ensure_vars(cnf.num_vars);
    for clause in &cnf.clauses {
        assert!(
            clause.iter().all(|l| l.var().index() < cnf.num_vars),
            "undeclared variable"
        );
        s.add_clause(clause);
    }
    s.solve()
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{vec, vec::Vec};

    fn literals(ds: &[i32]) -> Vec<Lit> {
        ds.iter().map(|&d| Lit::from_dimacs(d)).collect()
    }

    #[test]
    fn trivial_sat() {
        let mut s = Solver::new();
        s.ensure_vars(2);
        assert!(s.add_clause(&literals(&[1, 2])));
        assert!(s.add_clause(&literals(&[-1, 2])));
        match s.solve() {
            SolveResult::Sat(m) => assert!(m[1]),
            other => panic!("should be SAT, got {other:?}"),
        }
    }

    #[test]
    fn trivial_unsat() {
        let mut s = Solver::new();
        s.ensure_vars(1);
        s.add_clause(&literals(&[1]));
        s.add_clause(&literals(&[-1]));
        assert_eq!(s.solve(), SolveResult::Unsat);
    }

    #[test]
    fn implication_chain_sat() {
        // (a) & (~a|b) & (~b|c) & (~c|d) -> SAT with all true
        let cnf = dimacs::parse("p cnf 4 4\n1 0\n-1 2 0\n-2 3 0\n-3 4 0\n").unwrap();
        match solve_cnf(&cnf) {
            SolveResult::Sat(m) => assert_eq!(m, vec![true, true, true, true]),
            other => panic!("should be SAT, got {other:?}"),
        }
    }

    #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
    #[test]
    fn stop_flag_interrupts() {
        let cnf = dimacs::parse("p cnf 2 1\n1 2 0\n").unwrap();
        let mut s = Solver::new();
        s.ensure_vars(cnf.num_vars);
        for c in &cnf.clauses {
            s.add_clause(c);
        }
        let flag = alloc::sync::Arc::new(core::sync::atomic::AtomicBool::new(true));
        s.set_stop_flag(flag.clone());
        assert_eq!(s.solve(), SolveResult::Interrupted);
        // Lowering the flag lets the same solver finish.
        flag.store(false, core::sync::atomic::Ordering::Relaxed);
        assert!(matches!(s.solve(), SolveResult::Sat(_)));
    }

    #[test]
    fn pigeonhole_2_into_1_unsat() {
        // x1, x2: pigeon 1, 2 sits in the hole; (x1) & (x2) & (~x1 | ~x2)
        let cnf = dimacs::parse("p cnf 2 3\n1 0\n2 0\n-1 -2 0\n").unwrap();
        assert_eq!(solve_cnf(&cnf), SolveResult::Unsat);
    }
}
