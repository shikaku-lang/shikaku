# How many values must stay live?

A computed value is *live* if we still need it. The order in which
we do the work can change how many values we need to keep at once.

## What can a scheduler change?

An expression graph tells us which values each operation needs.
A *schedule* is an order for evaluating the nodes of that graph.
Each node runs once, after all its inputs are available. Independent
nodes can run in either order.

Imagine each value takes one slot. Just after each step, count the
distinct results that a later step or the caller still needs. A new
result can reuse the slot of an input used for the last time in that
step. The largest count we see is the *peak* for that schedule.

## Fit four inputs into three slots

Can we evaluate this graph in three slots without spilling a value
to memory or computing anything twice? The letters `a` through `d`
name the four inputs. The parentheses tell us which earlier results
each operation needs.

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

The second order is a *witness* to the claim that three slots suffice.
We can check it without repeating the search that found it.
In [shikaku-extensions](../rust/shikaku-extensions/), one Cargo
feature provides a checker and another adds a builder.
Neither changes Shikaku syntax, bytecode, or the interpreter. There
is no VM extension dispatch or generated call to this crate yet.

What if we can change the graph itself? A [Boolean superoptimizer](SUPEROPTIMIZATION.md#when-may-we-overwrite-an-input)
can replace a live value with a different one, as long as the rest of
the program can still recover every required answer. Here we keep the
nodes and their dependencies fixed and choose only the order.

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

A *cut* is the point just after a step where we count live values.
A result with no users and no caller needs no slot at any cut.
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

## Can a scheduler change the answer?

Let the four inputs be words. Give the eight nodes
[these operations](../lean/ScheduleCorrect.lean).

```text
p = a < b
q = c < d
r = p || q
s = p && r
```

In the three-slot order we load `b` before `a`. If `a = 12` and
`b = 20`, do we end up asking whether `20 < 12`? A topological sort
alone tells us only that both words are available.

**Search gets to choose the order. The policy still determines the
answer.** The graph fixes the operand IDs of `p` as `[a, b]`. Once both
values are available, the evaluator fetches them in that order and
puts the last one on top for the [VM step](../lean/Shikaku/Compiler.lean).
This is the distinction between evaluation order and operand position
in [Functional Big-step Semantics](https://cakeml.org/esop16.pdf#page=16),
section 4. See [CakeML and evaluation order](INFLUENCES.md#cakeml-and-evaluation-order).

### What does the checker need to know?

The [general proof](../lean/Shikaku/Scheduling.lean) separates the
compiler's obligations from the scheduler's freedom.

1. **Fix the graph.** Label each node with the scalar expression it
   implements. `Represents` requires the output label to be the original
   expression. At each node, the instruction and the ordered labels
   of its inputs must match the root operation and its children.
   This lets `r` and `s` share `p`.
2. **Check the order.** `Graph.check` accepts only known, fresh nodes
   whose operands have already run. The order must cover the graph
   and produce the output. No fact values enter the check.
3. **Prove the result.** After each step, every completed node holds
   the value of its label. The next step can read only completed nodes,
   so it gets exactly the operands its operation expects. At the end,
   apply that invariant to the output.

`schedule_correct` proves this for **every** accepted order, every
scalar expression represented by the graph, and every assignment of
total facts. Try [reversing a comparison](AUDIT.md#make-the-proof-fail)
to see the proof fail. Only the SAT builder has an eight-node limit.
`candidate_correct` applies the theorem to the same `candidate` whose
peak we measured above. The Lean evaluator keeps the whole history
by node ID. A three-slot storage implementation and the Rust checker
would each need their own proof.

### Why check the input layout too?

On complete inputs, `p && (p || q)` always equals `p`. Try giving the
host just `a = 20` and `b = 12`. Testing `p` alone would deny the request.
Shikaku requires `c` and `d` too. There is no decision.

```lean
#guard graph.decision candidate { words := [12, 20, 7, 3] } == some true
#guard graph.decision candidate { words := [20, 12, 7, 3] } == some false
#guard graph.decision candidate { words := [20, 12] } == none
```

The opposite mistake is possible too. Add a disconnected load of word
8. Every node can still implement its label. The output is unchanged
on total inputs, but the host now needs nine words. The
[counterexample](../lean/ScheduleCorrect.lean) passes the order check
and fails the four-word request.

`schedule_finite` therefore requires the table lengths computed from
the graph to match those computed from the compiled tree. Given a
successfully assembled scalar policy, the theorem applies the original
instruction budget and proves agreement with
[`executeFinite`](../lean/Shikaku/Preparation.lean) on every finite input.
This example still charges eleven bytecode instructions even though
the graph shares `p`. The comparison distinguishes a denial from a
missing decision. The Lean model does not distinguish individual
Rust error codes.

### What if the optimizer is missing?

During bootstrapping, CakeML checked proposed register colorings and
could fall back to its own verified allocator. See
[The Verified CakeML Compiler Backend](https://cakeml.org/jfp19.pdf#page=43),
section 11.3.1, and the [bootstrap example](BOOTSTRAPPING.md#can-we-build-without-the-optimizer).

Here `Graph.choose` keeps a known legal order when the proposal is
absent or malformed. `optional_correct` proves agreement with the
bytecode for every possible proposal. A separate check, `admit`,
measures the selected order against the caller's slot limit.
`admit_sound` proves that an accepted order both fits and gives the
source result.

```lean
#guard admit 4 none == some nodes
#guard admit 3 none == none
#guard admit 3 (some nodes) == none
#guard admit 3 (some candidate) == some candidate
#guard admit 2 (some candidate) == none
```

At three slots, the second line declines to supply a schedule. The
fourth line shows why that refusal cannot establish impossibility.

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
present experiment leaves both backends unchanged. Extending the
model to effects would require accounting for observable ordering.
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
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/ScheduleCorrect.olean ScheduleCorrect.lean
cargo run --locked --manifest-path ../rust/Cargo.toml -p shikaku-extensions \
  --features sat --example schedule -- .lake/schedule-2.cnf .lake/schedule-3.cnf .lake/schedule.lrat
cmp lrat/schedule.lrat .lake/schedule.lrat
```
