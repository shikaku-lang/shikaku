//! What can we conclude when the solver runs out of decisions?
//! An interrupted question stays open. Adding a clause after a successful
//! solve must also let the solver revisit the earlier assignment.

use shikaku_sat::{Lit, SolveResult, Solver, Theory, Var, dimacs, enumerate};

#[test]
fn a_decision_is_a_guess() {
    let mut solver = Solver::new();
    solver.ensure_vars(2);
    assert_eq!(solver.solve_with_budget(0), SolveResult::Interrupted);
    assert_eq!(solver.solve_with_budget(1), SolveResult::Interrupted);
    assert!(matches!(solver.solve_with_budget(2), SolveResult::Sat(m) if m.len() == 2));

    // Once x is fixed, x implies y without another guess. Both the
    // model and the conflict are discoverable on a zero allowance.
    let x = Var::from_index(0).pos();
    let y = Var::from_index(1).pos();
    solver.add_clause(&[!x, y]);
    solver.add_clause(&[x]);
    assert_eq!(
        solver.solve_with_budget(0),
        SolveResult::Sat(vec![true, true])
    );
    solver.add_clause(&[!y]);
    assert_eq!(solver.solve_with_budget(0), SolveResult::Unsat);
}

#[test]
fn a_guess_is_not_a_premise() {
    let mut solver = Solver::new();
    solver.ensure_vars(1);
    solver.enable_proof();
    let SolveResult::Sat(first) = solver.solve() else {
        panic!()
    };
    let opposite = Lit::new(Var::from_index(0), first[0]);
    solver.add_clause(&[opposite]);
    assert_eq!(solver.solve(), SolveResult::Sat(vec![!first[0]]));
}

#[test]
#[should_panic(expected = "before adding clauses")]
fn even_a_tautology_takes_an_input_number() {
    let mut solver = Solver::new();
    let x = Lit::from_dimacs(1);
    solver.add_clause(&[x, !x]);
    solver.enable_proof();
}

#[test]
fn invalid_dimacs_cannot_alias_another_question() {
    for input in [
        "p cnf 1 1\n4294967297 0",
        "p cnf 2147483647 1\n-2147483648 0",
        "p cnf 1 1\n2 0",
        "p cnf 1 2\n1 0",
        "p cnf 1 1\n1",
        "p cnf 1 0\np cnf 1 0",
    ] {
        assert!(dimacs::parse(input).is_err(), "{input}");
    }
    let largest = Lit::from_dimacs(i32::MAX);
    assert_eq!((!largest).to_dimacs(), -i32::MAX);
    let cnf = dimacs::parse("p cnf 2 1\n1 0").unwrap();
    assert!(!enumerate::model_satisfies(&cnf, &[true]));
    assert!(!enumerate::model_satisfies(&cnf, &[true, true, true]));
}

#[test]
fn long_propagation_does_not_need_a_recursive_proof_walk() {
    // Supply the implications before the units. Propagation then has
    // to justify each intermediate assignment from its predecessor.
    let mut solver = Solver::new();
    solver.enable_proof();
    let end = 16_384;
    for i in 1..end {
        solver.add_clause(&[Lit::from_dimacs(-i), Lit::from_dimacs(i + 1)]);
    }
    solver.add_clause(&[Lit::from_dimacs(1)]);
    solver.add_clause(&[Lit::from_dimacs(-end)]);
    assert_eq!(solver.solve_with_budget(0), SolveResult::Unsat);
    assert!(
        solver
            .take_proof()
            .unwrap()
            .to_lrat()
            .unwrap()
            .lines()
            .count()
            >= 16_383
    );
}

/// A theory can discover several unconditional facts together. Delaying
/// its report until the first full assignment exercises backtracking.
#[derive(Default)]
struct LateFacts {
    ready: bool,
    sent: bool,
}

impl Theory for LateFacts {
    fn assert(&mut self, _: Lit) {}
    fn push(&mut self) {}
    fn pop(&mut self, _: usize) {}
    fn propagate(&mut self) -> Vec<Lit> {
        Vec::new()
    }
    fn explain(&mut self, _: Lit) -> Vec<Lit> {
        unreachable!()
    }
    fn check(&mut self, complete: bool) -> Result<(), Vec<Lit>> {
        self.ready = complete;
        Ok(())
    }
    fn lemmas(&mut self) -> Vec<Vec<Lit>> {
        if self.sent || !self.ready {
            return Vec::new();
        }
        self.sent = true;
        let x = Lit::from_dimacs(1);
        let y = Lit::from_dimacs(2);
        vec![vec![x, y], vec![!x], vec![!y]]
    }
}

#[test]
fn one_conflicting_guess_cannot_discard_the_rest_of_a_batch() {
    let mut solver = Solver::with_theory(LateFacts::default());
    solver.ensure_vars(2);
    solver.enable_proof();
    assert_eq!(solver.solve(), SolveResult::Unsat);
    assert!(solver.take_proof().unwrap().to_lrat().is_err());
}
