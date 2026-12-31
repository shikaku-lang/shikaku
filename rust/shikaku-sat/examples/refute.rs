//! # Proving that a counterexample cannot exist
//!
//! Suppose a compiler replaces `!(a <= b)` with `b < a` for two unsigned
//! integers. Could any input make the two expressions disagree?
//!
//! ## About
//!
//! Lean, a proof assistant, can translate the search for a disagreement
//! into a Boolean satisfiability (SAT) problem. A *clause* lists
//! alternatives, as in `x || !y`. At least one must hold. A *model*
//! assigns true or false to each variable so that every clause holds.
//! DIMACS is a text format for sending those clauses to a solver.
//!
//! Imagine one clause requires `x` and another requires `!x`. Together
//! they rule out every model. A *refutation* shows how to derive such a
//! contradiction from the clauses. LRAT records the steps and points to
//! the clauses that justify them. Lean can check those steps independently.
//!
//! To conclude that the rewrite is correct, we also need the link back
//! to the original question. Every real disagreement must give a model
//! of the exact clauses used to check the proof.
//!
//! ## Example
//!
//! Can we disprove a proposed counterexample? Read one DIMACS file
//! emitted by Lean, then write only the proof to standard output.
//! With a model or an interrupted search there is no proof to replay.

use shikaku_sat::{SolveResult, Solver, dimacs, enumerate};
use std::{env, error::Error, fs, io, io::Write};

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = env::args_os().skip(1);
    let (Some(path), None) = (args.next(), args.next()) else {
        return Err("usage: refute problem.cnf".into());
    };
    let input = dimacs::parse(&fs::read_to_string(path)?)?;

    // The checker assigns one number per input clause. Even after a
    // contradiction, pass every remaining clause to preserve that order.
    let mut solver = Solver::new();
    solver.enable_proof();
    solver.ensure_vars(input.num_vars);
    for clause in &input.clauses {
        solver.add_clause(clause);
    }

    match solver.solve() {
        SolveResult::Unsat => {
            let proof = solver
                .take_proof()
                .expect("enabled before the first clause");
            io::stdout().lock().write_all(proof.to_lrat()?.as_bytes())?;
            Ok(())
        }
        SolveResult::Sat(model) if enumerate::model_satisfies(&input, &model) => {
            Err("satisfiable, no refutation".into())
        }
        SolveResult::Sat(_) => Err("model failed to satisfy the input".into()),
        SolveResult::Interrupted => Err("search interrupted".into()),
    }
}
