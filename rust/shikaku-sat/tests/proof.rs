// Adapted by the Shikaku developers from Paul Tristan Wagner's SMT-Rex.
// See README.md for the upstream revision and changes.

//! Does the serialized proof refute the clauses we gave the solver?
//!
//! Start with the actual input order, just like an external LRAT checker.
//! Trusting the solver's internal clause numbers would hide a mismatch when
//! a derived unit precedes the last input clause.

use shikaku_sat::proof::{LratError, Proof, Step};
use shikaku_sat::{Lit, SolveResult, Solver};
use std::collections::HashMap;

/// Replay the positive-hint fragment of LRAT emitted by this solver.
/// An input or derived clause has a one-based ID. A deletion reuses the
/// previous ID and removes the cited clause from the checker's database.
fn replay(inputs: &[Vec<Lit>], proof: &str) {
    let mut db: HashMap<usize, Vec<Lit>> = inputs
        .iter()
        .cloned()
        .enumerate()
        .map(|(i, clause)| (i + 1, clause))
        .collect();
    let mut last = inputs.len();
    let mut refuted = false;
    for line in proof.lines() {
        let mut tokens = line.split_whitespace().peekable();
        let id = tokens.next().unwrap().parse::<usize>().unwrap();
        if tokens.peek() == Some(&"d") {
            assert_eq!(id, last);
            tokens.next();
            let target = tokens.next().unwrap().parse::<usize>().unwrap();
            db.remove(&target).expect("deleted a missing clause");
            assert_eq!(tokens.next(), Some("0"));
            assert!(tokens.next().is_none());
            continue;
        }

        // The first zero terminates the proposed clause. Assume it false
        // by assigning the complement of every literal in it.
        last += 1;
        assert_eq!(id, last);
        let mut clause = Vec::new();
        let mut values = HashMap::new();
        loop {
            let n = tokens.next().unwrap().parse::<i32>().unwrap();
            if n == 0 {
                break;
            }
            let lit = Lit::from_dimacs(n);
            values.insert(lit.var(), lit.is_negated());
            clause.push(lit);
        }

        // Each hint must force exactly one literal until a contradiction.
        // A satisfied hint or two open literals cannot justify that step.
        let mut conflict = false;
        loop {
            let hint = tokens.next().unwrap().parse::<usize>().unwrap();
            if hint == 0 {
                break;
            }
            assert!(!conflict, "hint after contradiction at step {id}");
            let mut unit = None;
            for &lit in &db[&hint] {
                if let Some(&value) = values.get(&lit.var()) {
                    assert_eq!(
                        value,
                        lit.is_negated(),
                        "satisfied hint {hint} at step {id}"
                    );
                } else {
                    assert!(unit.is_none(), "non-unit hint {hint} at step {id}");
                    unit = Some(lit);
                }
            }
            if let Some(lit) = unit {
                values.insert(lit.var(), !lit.is_negated());
            } else {
                conflict = true;
            }
        }
        assert!(conflict, "step {id} ends without a contradiction");
        assert!(tokens.next().is_none());
        refuted |= clause.is_empty();
        db.insert(id, clause);
    }
    assert!(refuted, "missing empty clause");
}

fn refute(clauses: &[&[i32]]) -> Proof {
    let mut solver = Solver::new();
    solver.enable_proof();
    for clause in clauses {
        let literals: Vec<_> = clause.iter().copied().map(Lit::from_dimacs).collect();
        solver.add_clause(&literals);
    }
    assert_eq!(solver.solve(), SolveResult::Unsat);
    solver.take_proof().unwrap()
}

#[test]
fn inputs_precede_derived_units() {
    // Internal clause 3 derives y. In the input file clause 3 is !y.
    let proof = refute(&[&[1], &[-1, 2], &[-2]]);
    let text = proof.to_lrat().unwrap();
    assert_eq!(text, "4 2 0 1 2 0\n5 0 4 3 0\n");

    #[cfg(feature = "std")]
    {
        let mut bytes = Vec::new();
        proof.write_lrat(&mut bytes).unwrap();
        assert_eq!(bytes, text.as_bytes());
    }
}

#[test]
fn explicit_empty_clause_still_produces_a_refutation() {
    let proof = refute(&[&[]]);
    assert_eq!(proof.to_lrat().unwrap(), "2 0 1 0\n");
}

#[test]
fn deletions_use_external_numbers_and_cannot_be_repeated() {
    let mut proof = refute(&[&[1], &[-1, 2], &[-2]]);
    // Delete the derived unit and the last input once the proof is complete.
    proof.steps.push(Step::Delete { id: 3 });
    proof.steps.push(Step::Delete { id: 4 });
    assert!(proof.to_lrat().unwrap().ends_with("5 d 4 0\n5 d 3 0\n"));
    proof.steps.push(Step::Delete { id: 3 });
    assert_eq!(proof.to_lrat(), Err(LratError::InvalidId(3)));
}

#[test]
fn reject_theory_lemmas() {
    let mut proof = Proof::new();
    proof.steps.push(Step::Theory {
        id: 1,
        literals: vec![],
    });
    assert_eq!(proof.to_lrat(), Err(LratError::Theory));
}

fn xorshift(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}

#[test]
fn unsat_answers_carry_valid_lrat_proofs() {
    let mut seed = 0x5eed_1234_u64;
    let (mut unsat, mut sat) = (0, 0);
    for _ in 0..3000 {
        // Sample 4 to 43 variables and 3.00 to 5.49 clauses per variable.
        // Mix short clauses into mostly ternary formulas to force early units.
        let n = 4 + xorshift(&mut seed) % 40;
        let m = n * (300 + xorshift(&mut seed) % 250) / 100;
        let mut solver = Solver::new();
        solver.enable_proof();
        solver.ensure_vars(usize::try_from(n).unwrap());
        let mut inputs = Vec::new();
        for _ in 0..m {
            let k = match xorshift(&mut seed) % 20 {
                0 => 1,
                1..=4 => 2,
                _ => 3,
            };
            let clause: Vec<Lit> = (0..k)
                .map(|_| {
                    let v = i32::try_from(1 + xorshift(&mut seed) % n).unwrap();
                    Lit::from_dimacs(if xorshift(&mut seed) & 1 == 0 { v } else { -v })
                })
                .collect();
            solver.add_clause(&clause);
            inputs.push(clause);
        }
        match solver.solve() {
            SolveResult::Unsat => {
                let text = solver.take_proof().unwrap().to_lrat().unwrap();
                replay(&inputs, &text);
                unsat += 1;
            }
            SolveResult::Sat(_) => sat += 1,
            other => panic!("unexpected interruption {other:?}"),
        }
    }
    assert!(unsat > 500 && sat > 300, "{unsat} unsat, {sat} sat");
}
