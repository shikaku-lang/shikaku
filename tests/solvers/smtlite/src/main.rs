//! Can the same comparison survive a fixed decision budget? Try the
//! correct order and a deliberate mistake, then check each model in Rust.

use smtlite::{Solution, Solver};

// Find two unsigned words on which the four-instruction comparison and
// its proposed replacement disagree. Try both load orders.
fn main() {
    for width in [8, 16, 32, 64] {
        for swap in [true, false] {
            let mut solver = Solver::new();
            let a = solver.var("a", width);
            let b = solver.var("b", width);
            let candidate = if swap { b.ult(&a) } else { a.ult(&b) };
            solver.assert(a.ule(&b).not().ne(&candidate));
            match solver.check_with_budget(100_000) {
                Solution::Sat(model) => {
                    let a = model.get("a").unwrap();
                    let b = model.get("b").unwrap();
                    let actual = if swap { b < a } else { a < b };
                    assert_ne!(a > b, actual);
                    println!("width={width} swap={swap} SAT confirmed a={a} b={b}");
                }
                Solution::Unsat => println!("width={width} swap={swap} UNSAT"),
                Solution::Unknown => println!("width={width} swap={swap} UNKNOWN"),
            }
        }
    }
}
