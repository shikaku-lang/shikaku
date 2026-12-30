# How many values must stay live?

Suppose a compiler has four inputs and only three temporary slots.
Can we evaluate the following expression graph without spilling a
value to memory or computing anything twice? The letters name nodes,
and the parentheses list their dependencies.

```text
p(a, b)
q(c, d)
r(p, q)
s(p, r)
```

Start with `a b c d` and we need four slots before doing any useful
work. Instead, compute `q` as soon as we have `c` and `d`. Both inputs
can die at that point. Now `a` and `b` fit alongside `q`.

| Order | Live count just after each node | Peak |
| --- | --- | ---: |
| `a b c d p q r s` | 1, 2, 3, 4, 3, 2, 2, 1 | 4 |
| `d c q b a p r s` | 1, 2, 1, 2, 3, 2, 2, 1 | 3 |

Why are two values still live just after `r`? The last step needs
both `r` and `p`. A tree traversal that discarded `p` after its first
use would undercount storage for this graph.

This is the first experiment in [shikaku-extensions](../rust/shikaku-extensions/).
One Cargo feature provides a checker and another adds a builder.
Neither changes Shikaku syntax, bytecode, or the interpreter. There
is no VM extension dispatch or generated call to this crate yet.

## Check the witness

Number the nodes from 0 to 7 in source order. Give the host the
graph and the IDs of the outputs to keep. The proposed order is the
only part the scheduler chooses. Here the caller needs `s`, node 7.

```rust
use shikaku_extensions::graph::peak_live;

const INPUTS: [&[usize]; 8] = [&[], &[], &[], &[], &[0, 1], &[2, 3], &[4, 5], &[4, 6]];
const ORDER: [usize; 8] = [3, 2, 5, 1, 0, 4, 6, 7];
const _: () = assert!(matches!(peak_live(&INPUTS, &[7], &ORDER), Some(3)));
```

A cut is the point just after a step. Count a result once at a cut
if it has been produced and a later step or the caller still needs
it. All values have unit size. A new result can reuse the slot of a
dying input. A result with no users and no caller needs no slot.
The [checker](../rust/shikaku-extensions/src/graph.rs) makes two passes.

1. Require a permutation of all node IDs and reject an input that
   has yet to be computed. Remember when each result is last used.
   Give external outputs an extra use at the end.
2. At each step release each dying input once, even if it appears
   twice. Count the new result only if it survives this step. Update
   the peak after both changes.

For `N` nodes, `E` input occurrences, and `R` external output
occurrences, the two passes take `O(N + E + R)` work and one
`[Option<usize>; N]` scratch array. This includes repeated edges and
repeated outputs. The graph feature needs no allocator. A future
host would still have to bound those inputs and reserve scratch.
A valid zero peak is distinct from an invalid order.

## Find the witness

A topological sort can construct a legal order for a directed acyclic
graph. The peak adds another question. Does **any** legal order fit
the requested number of slots? The [SAT builder](../rust/shikaku-extensions/src/sat.rs)
encodes this decision problem in conjunctive normal form (CNF). It
tries to satisfy all the clauses together.

```rust
use shikaku_extensions::sat::{Error, Outcome, Problem};

fn main() -> Result<(), Error> {
    let inputs: [&[usize]; 8] = [&[], &[], &[], &[], &[0, 1], &[2, 3], &[4, 5], &[4, 6]];
    let three = Problem::new(&inputs, &[7], 3)?;
    let result = three.search(10_000)?;
    assert!(matches!(result, Outcome::Found { peak: 3, .. }));
    Ok(())
}
```

### Which orders are legal?

For distinct nodes `a` and `b`, write `a < b` to mean that `a` runs
first. Use one Boolean per unordered pair. The reverse comparison
negates that Boolean. We get exactly one direction for every pair.
Forbid both ways around each triangle. Here are the clauses for one
triple, with `!` for negation and `||` for disjunction.

```text
(a < b) || (b < c) || (c < a)
!(a < b) || !(b < c) || !(c < a)
```

If `a < b` and `b < c`, the second clause forces `a < c`. The first
clause handles the opposite orientation. This gives a strict total
order. Every dependency adds a unit clause requiring the producer
to precede its user. A self-reference alone is a contradiction.

### What crosses a cut?

Write `live(v,t)` for the flag saying that node `v` survives the cut
after `t`. For every edge from `u` to `v`, require the following.

```text
u <= t < v  implies  live(u,t)
```

At `t = u` only the upper comparison matters. At `t = v` the premise
is false. For any other cut the implication is a three-literal clause.
A caller's output stays live from its own step through the last cut.
In this example only `s` has no user so it must come last. One unit
clause suffices for that final output.

To impose a bound of two, at least one flag in every triple must be
false. For example, after `b`, we require

```text
!live(a,b) || !live(b,b) || !live(q,b)
```

At that cut in the proposed three-slot order, all three values are
live. This rules out that particular order. To rule out **every** order
we need more evidence.

Only one implication for each crossing edge is needed. Any satisfying
assignment has to mark at least the actual live values. Extra flags
can only make a bound harder to meet. Conversely a fitting order
can mark exactly the live values at every cut. After a successful
search, the builder checks the model against the clauses, orders nodes
by predecessor count, and calls `peak_live` on the original inputs.
It ignores the model's live flags when measuring the schedule.

### What does it cost to ask?

For eight nodes there are 56 triples. The two directions give 112
clauses. Each of eight edges adds one precedence clause and seven
cut clauses. The output adds one more. That gives `112 + 8*8 + 1 = 177`
before the bound. For a bound `k`, forbid every subset of size
`k + 1` at each of eight cuts.

| Bound | Forbidden subsets per cut | Total clauses | Evidence |
| ---: | ---: | ---: | --- |
| 3 | 70 | 737 | An order with peak 3 |
| 2 | 56 | 625 | A [197-step LRAT refutation](../lean/lrat/schedule.lrat) |

The encoder enumerates all subsets, so the **builder** caps graphs
at eight nodes. The checker has no such limit. There are 28 pair
variables and 64 live flags in this example. Reserving two squares
of variable IDs leaves unused positions in the first square. Both
encoders use the same numbering and compare clauses in order.

## What does Lean establish?

The [independent encoder](../lean/CheckSchedule.lean) starts with the
eight-node graph. Lean's standard LRAT checker replays the proof
against the two-slot clauses. Removing the final contradiction or using
the three-slot clauses must fail. CI also compares the Rust and Lean
formulas at both bounds and reproduces the proof byte for byte.
The [SAT guide](SAT.md) explains why the original question matters.

The replay is an executable check. `Schedule.Encoding.unsat_of_check`
states what successful replay implies for the two-slot CNF. There is
no general proof here of the translation from graphs to clauses or of
the Rust implementation. To establish the actual minimum we also take
an independent route through the [graph model](../lean/Schedule.lean).

Starting from an empty set, try each uncomputed node whose dependencies
are complete. Count live values directly from the pending users. Prune
a prefix as soon as its peak exceeds the bound, since later steps cannot
lower an earlier peak. Theorem `search_iff` proves this covers exactly
the fitting orders of the requested length. Lean checks the two-slot
search in the kernel and verifies the explicit three-slot witness.
CI asks Nanoda to check both peaks and the optimality proof from
`Schedule` alone. This keeps the SAT encoding and the LRAT checker
out of that proof. The resulting theorem quantifies over all bounds `k`.

```lean
theorem minimum_iff (k : Nat) :
    (∃ order : List Nat, order.length = 8 ∧ Fits k 0 order) ↔ 3 ≤ k
```

The [Rust tests](../rust/shikaku-extensions/tests/graph.rs) also compare
the two-pass checker against a direct cut count for all 512 three-node
graphs, eight output sets, and six permutations. With `sat` enabled,
try all four possible bounds for each graph and output set.

## What belongs in a native extension?

| Cargo features | What the host gets |
| --- | --- |
| None | An empty `no_std` crate |
| `graph` | A `const fn` checker with no dependencies |
| `sat` | The same checker plus an offline builder using `alloc` and `shikaku-sat` |

A [bootstrap compiler](BOOTSTRAPPING.md) could search offline and
publish the order. Generated Rust could call the same function as
a future VM host. For example, `superoptimize-core` could check a
schedule in a constant expression without linking a solver. The
present experiment leaves both backends unchanged. A compiler still
needs to show that the graph accounts for effects and dependencies.
A bound on these abstract values says nothing by itself about actual
register allocation, spills, timing, or target instruction count.

Cargo features select implementations to compile. A future host
would authorize each operation separately, with a versioned meaning
and resource contract shared by the VM and generated code. Compiling
in a builder must never grant a policy permission to run it. A SAT
decision limit counts guesses. Propagation, proof output, and memory
need separate bounds. Interruption settles nothing.

## Reproduce the experiment

From `rust/`, run the example alone or test both feature sets.

```sh
cargo run --locked -p shikaku-extensions --features sat --example schedule
cargo test --locked -p shikaku-extensions --features graph
cargo test --locked -p shikaku-extensions --features sat
```

From `lean/`, check the graph proof and the committed certificate,
then regenerate it in the build directory.

```sh
lake build
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Schedule.olean Schedule.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/CheckSchedule.olean --run CheckSchedule.lean
cargo run --locked --manifest-path ../rust/Cargo.toml -p shikaku-extensions \
  --features sat --example schedule -- .lake/schedule-2.cnf .lake/schedule-3.cnf .lake/schedule.lrat
cmp lrat/schedule.lrat .lake/schedule.lrat
```
