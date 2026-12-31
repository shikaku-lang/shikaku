//! # Fitting a computation into fewer temporary slots
//!
//! A compiler can often choose the order in which it computes a result.
//! How much storage could we save just by changing that order?
//!
//! ## About
//!
//! A *schedule* lists each step once, after all its inputs are ready.
//! The dependencies form a graph. Each step is a node, and an edge says
//! who needs its result. A value stays *live* until its last use. Each
//! live value takes one slot. A step can reuse a slot it just freed.
//!
//! Here the first pair of inputs, `a` and `b`, produces `p`. The second
//! pair, `c` and `d`, produces `q`. Loading all four inputs at once costs
//! four slots. Computing `q` right away lets us reuse the space for `c`
//! and `d` before loading the first pair.
//!
//! A Boolean satisfiability (SAT) solver looks for an order that meets a
//! slot limit. The ordering and storage rules become Boolean conditions
//! called clauses. A valid order shows the limit works. If the clauses
//! contradict each other, an LRAT proof lets Lean check why no order fits.
//!
//! ## Example
//!
//! Can we finish the second pair first and keep only three values live?
//!
//! Solve both bounds on the same graph. With file arguments, also
//! compare every input clause with the independently generated Lean
//! files and write a new LRAT proof for the two-slot question.

use shikaku_extensions::{
    graph::peak_live,
    sat::{Outcome, Problem},
};
use std::{env, error::Error, fs, path::Path};

// The node numbers follow the spelling below. p joins a and b, q
// joins c and d, r uses both pairs, and s needs p again as well as r.
const NAMES: &[u8; 8] = b"abcdpqrs";
const INPUTS: [&[usize]; 8] = [&[], &[], &[], &[], &[0, 1], &[2, 3], &[4, 5], &[4, 6]];
const OUTPUTS: &[usize] = &[7];
const ORIGINAL: Option<usize> = peak_live(&INPUTS, OUTPUTS, &[0, 1, 2, 3, 4, 5, 6, 7]);

// Proof hints refer to clauses by number. Matching the set of clauses
// alone would miss a different numbering or a lost duplicate.
fn compare(problem: &Problem<'_, 8>, path: &Path) -> Result<(), Box<dyn Error>> {
    let lean = shikaku_sat::dimacs::parse(&fs::read_to_string(path)?)?;
    let rust = problem.cnf();
    if lean.num_vars != rust.num_vars || lean.clauses != rust.clauses {
        return Err(format!("clauses differ from {}", path.display()).into());
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let two = Problem::new(&INPUTS, OUTPUTS, 2)?;
    let three = Problem::new(&INPUTS, OUTPUTS, 3)?;
    let destination = match args.as_slice() {
        [] => None,
        [low, high, dest] => {
            compare(&two, Path::new(low))?;
            compare(&three, Path::new(high))?;
            Some(dest)
        }
        _ => return Err("usage: schedule [two.cnf three.cnf two.lrat]".into()),
    };

    // These decisions bound guesses in this offline experiment.
    // An interruption would leave the corresponding question open.
    let peak = ORIGINAL.ok_or("invalid source order")?;
    println!("Source abcdpqrs needs {peak} live values");
    let Outcome::Found { order, peak } = three.search(10_000)? else {
        return Err("expected a checked order at three".into());
    };
    let name: String = order.into_iter().map(|i| char::from(NAMES[i])).collect();
    println!("Witness {name} needs {peak} live values");

    let Outcome::Refutation(proof) = two.search(10_000)? else {
        return Err("expected an LRAT refutation at two".into());
    };
    let text = proof.to_lrat().map_err(|e| format!("{e:?}"))?;
    println!(
        "Two slots produced {} LRAT steps for independent checking",
        text.lines().count()
    );
    if let Some(path) = destination {
        fs::write(path, text)?;
    }
    Ok(())
}
