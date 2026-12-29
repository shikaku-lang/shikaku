# shikaku-sat

Can a request succeed without a grant? Write one Boolean clause for
"every request needs a grant" and another for "the grant is absent".
The only possible assignment makes the request false. Asking for the
request as well gives a contradiction.

```rust
use shikaku_sat::{SolveResult, Solver, Var};

let request = Var::from_index(0).pos();
let grant = Var::from_index(1).pos();
let mut solver = Solver::new();
solver.enable_proof();
solver.add_clause(&[!request, grant]);
solver.add_clause(&[!grant]);

// Both values follow by propagation alone.
assert_eq!(solver.solve_with_budget(0), SolveResult::Sat(vec![false, false]));

// Add the proposed use. A refutation should cite the original clauses.
solver.add_clause(&[request]);
assert_eq!(solver.solve(), SolveResult::Unsat);
let text = solver.take_proof().unwrap().to_lrat().unwrap();
assert!(!text.is_empty());
```

This experimental conflict-driven clause learning (CDCL) solver takes
conjunctive normal form (CNF). Each slice is a disjunction and all the
slices must hold together. The solver accepts Boolean literals directly
or through a DIMACS reader. It has no external dependencies. Rust 1.85
or later and an allocator are required. The library uses `no_std` by
default. Feature `std` adds streaming output through `std::io::Write`.
Targets with pointer and byte atomics also support a shared stop flag.

## What can a caller rely on?

- `Sat(model)` supplies one Boolean per variable, in zero-based order.
  Check it against your original question. For CNF, use
  `enumerate::model_satisfies`.
- `Unsat` reports that no assignment works. For a checkable refutation,
  enable proof logging before adding clauses. Supply every input in
  order, even if a clause already caused a conflict. Check the resulting
  LRAT text independently against that exact input. A custom theory
  needs its own justification. The writer rejects theory lemmas.
- `Interrupted` leaves the question open. A decision budget limits
  guesses per call. Propagation, learning, theory callbacks, the proof
  log, and allocations have separate costs. Size inputs before solving.
  The solver stores dense arrays up to the highest variable index.

For a DIMACS file, run `cargo run --example refute -- problem.cnf`
from this crate. Success writes LRAT to standard output. A satisfiable
formula produces an error because it has no refutation.

See [the Shikaku experiment](https://github.com/shikaku-lang/shikaku/blob/main/docs/SAT.md)
for checked examples, design decisions, and the limits of the results.

## Origin and license

Derived from Paul Tristan Wagner's [SMT-Rex](https://github.com/paultristanwagner/smt-rex/tree/d0ed6f89a4c2c1732ba1b9ec04f86e17f54d9612)
at `d0ed6f89a4c2c1732ba1b9ec04f86e17f54d9612`,
"Prompt: short syntax for QF_LIA and QF_NRA, help after any command".

The Shikaku developers adapted `sat/src`, `sat/tests`, and the literal
and theory modules of `core/src` into one crate. Changes include the
allocator-only build, decision limits, checked DIMACS input, incremental
search, iterative proof construction, and LRAT clause numbering.
The SMT frontends, arithmetic, and command-line application remain upstream.

Licensed under either [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT)
at your option.
