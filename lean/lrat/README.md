# Can a Rust SAT solver help prove a Shikaku rewrite?

A *rewrite* replaces one expression with another. For a Shikaku
comparison, we want to save instructions while preserving the
decision for every pair of inputs.

## How can Lean check a search it never ran?

Lean describes a disagreement as a set of Boolean constraints. A
[SAT solver](../../docs/SAT.md) looks for values that satisfy all
of them. If it derives a contradiction, it can record the steps in
a file called an *LRAT certificate*. Lean checks those steps against
the constraints it built from the two expressions.

## Remove a negation

Take two unsigned words, `a = 12` and `b = 20`. Both `!(a <= b)` and
`b < a` give false. Reversing the loads and changing the comparison
saves one VM instruction. Forget to reverse the loads and the new
program grants the request.

[CheckLRAT.lean](../CheckLRAT.lean) describes what would count as a
counterexample to the [shorter translation](../../docs/WITNESSES.md#can-we-discover-optimizations-offline).
[SMT-Rex][rex] and [our fork](../../rust/shikaku-sat/) both produce
the same two refutations offline. Lean checks the evidence against formulas
it builds itself. Neither a solver executable nor a new VM operation
is needed to compile or run a policy.

## Two ways to ask the question

| Question | SAT variables | Clauses | LRAT lines | How Lean checks it |
| --- | ---: | ---: | ---: | --- |
| Can two 64-bit words distinguish the expressions? | 642 | 1,599 | [341](word64.lrat) | Executable regression test |
| Can one new high bit break agreement? | 4 | 12 | [6](step.lrat) | Kernel proof, then induction on width |

**The whole word.** Lean expands `a <= b` into `a < b || a == b`.
It asks whether negating that result differs from `b < a`. The
standard bit-blaster turns this question into Boolean clauses.
SMT-Rex's SAT solver accepts those clauses in DIMACS format. On
this input it derives a contradiction. Each line of its LRAT
certificate tells the checker which earlier clauses to use.
The final line derives the empty clause, which no assignment satisfies.

A `#guard` runs Lean's [standard checker][checker] on that certificate.
`wordOfCheck` proves what a successful check implies. The guard runs
as a test. The VM theorem below has no dependency on its execution.

**One more bit.** Suppose the low parts already give complementary
answers to `a <= b` and `b < a`. Add a new high bit to each word.

- If the new bits differ, they decide the order.
- If they agree, the low parts decide.

The two new answers can be computed with majority gates. A failure
would let both gates drive the same output. The six-line certificate
rules this out. For example, the last line reads `18 0 15 16 17 8 0`.
Clauses 15, 16, and 17 force variables 2, 4, and 3 true. Clause 8 is
`-3 -2 -4 0`, so those values falsify it. This justifies clause 18,
the empty clause. DIMACS numbers variables from one, Lean from zero.

`gate_eval` proves that the clauses describe a majority gate.
`checked` uses `cbv` and `LRAT.check_sound` to prove the step formula
unsatisfiable. The kernel checks the proof even if the external solver
or the code that reads its output is wrong. `verified` starts with two
empty words and applies the certified step for every additional bit.

## What does the VM theorem cover?

`reverseFinite` compares the serialized scalar programs in Lean's
[finite-input VM](../Shikaku/Preparation.lean). The loads can name
any two slots, including the same slot. The prefix and suffix can be
any instruction lists. The proof preserves input table requirements,
stack checks, and the final result, including failure on missing inputs.

The original must fit the format's 1,024-instruction limit and the
caller's instruction budget. With just three instructions available,
the shorter program can return false while the original runs out of
budget. The theorem makes no claim of optimality or Rust VM correctness.

## Which clause is number three?

Give the solver these clauses in order. The first two already force
`y`. That makes it tempting to call the derived unit clause 3.

| Input number | Clause |
| ---: | --- |
| 1 | `x` |
| 2 | `!x OR y` |
| 3 | `z OR w` |
| 4 | `!y` |

The checker starts with all four inputs. Clause 3 is unrelated and
neither of its literals is fixed. The [correct proof](units.lrat) says
that 1 and 2 force `y` in clause 5. Clauses 5 and 4 contradict each other.

```text
5 2 0 1 2 0
6 0 5 4 0
```

At the pinned revision, upstream's last line cites 3 and 5. Lean
rejects it. Without the unrelated clause, both unit hints happen to
work in reverse order, which can hide the bug. The [writer](../../rust/shikaku-sat/src/proof.rs)
counts all inputs first, then translates every inference, hint, and
deletion. The tests also cover an [empty input clause](empty.lrat).
The solver can detect that contradiction immediately, but the checker
still needs the line `2 0 1 0`. Both regressions have kernel proofs.

## Replay and regenerate

From `lean/` with the pinned toolchain, replay the four checked-in
certificates, check the axiom lists for the step and VM theorems,
and write the four input formulas to `.lake/`.

```sh
lake build
lake env lean -DwarningAsError=true --run CheckLRAT.lean
```

Rebuild the certificates with the workspace solver. CI also exports
the main theorems for [Nanoda](../../docs/AUDIT.md#a-second-implementation).
Byte equality checks reproducibility. Lean independently checks validity.
A different search order may produce another valid proof.

```sh
set -e
cargo build --locked --manifest-path ../rust/Cargo.toml -p shikaku-sat --example refute
for name in step word64 units empty; do
  ../rust/target/debug/examples/refute ".lake/$name.cnf" > ".lake/$name.lrat"
  cmp "lrat/$name.lrat" ".lake/$name.lrat"
done
```

To see the proof fail, change the first hint on line 1 of
[step.lrat](step.lrat) from 1 to 2. The line then ends in
`0 2 5 7 0`. Replay fails at `checked`. Restore the hint before
regenerating the fixtures.

For an independent reproduction of the two comparison certificates,
build upstream at the fork point. The command-line driver
selects its SAT solver for `.cnf` files. Its exit status is 20 for
unsatisfiable, 10 for satisfiable, and 0 for unknown. Require 20 and
compare the results with the committed files.

```sh
set -e
git clone https://github.com/paultristanwagner/smt-rex.git .lake/smt-rex
git -C .lake/smt-rex checkout --detach d0ed6f89a4c2c1732ba1b9ec04f86e17f54d9612
cargo build --locked --manifest-path .lake/smt-rex/cli/Cargo.toml
lake env lean -DwarningAsError=true --run CheckLRAT.lean
solver=.lake/smt-rex/target/debug/smt-rex
status=0
"$solver" --proof .lake/word64.lrat .lake/word64.cnf || status=$?
test "$status" -eq 20
status=0
"$solver" --proof .lake/step.lrat .lake/step.cnf || status=$?
test "$status" -eq 20
cmp .lake/word64.lrat lrat/word64.lrat
cmp .lake/step.lrat lrat/step.lrat
```

[SMT-Rex][rex] offers MIT or Apache-2.0, matching [Shikaku](../../README.md#license).
Lean's [LRAT checker][checker] is Apache-2.0. See the [solver survey](../../docs/SAT.md)
for the reasons to fork and [other probes](../../tests/solvers/README.md)
for the word-level queries.

[rex]: https://github.com/paultristanwagner/smt-rex/tree/d0ed6f89a4c2c1732ba1b9ec04f86e17f54d9612
[checker]: https://github.com/leanprover/lean4/blob/v4.37.1/src/Std/Tactic/BVDecide/LRAT/Checker.lean
