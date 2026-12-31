# Read your first Shikaku proof

Lean is both a programming language and a proof assistant. We can use
it to run a Shikaku program on a few inputs, then to check a proof
that the program satisfies a rule for every input the theorem covers.

## What would count as the right answer?

A [grant](../examples/grant.shk) starts at a particular tick and lasts
for a fixed number of ticks. Count the start as the first one. A grant
that starts at 10 and lasts 30 ticks should work at 39 and fail at 40.

Why should the four instructions that check the grant get **every**
clock reading right, even when the expiration tick would overflow a
`u64`? This is [the question Shikaku began with](INFLUENCES.md#why-start-with-a-clock).

In Lean, a `def` can describe a program you can run. A `theorem` states
a property and gives Lean a proof to check. We can read the statement
and try the program before learning to write a proof ourselves.

## Ask Lean

With [Elan](https://lean-lang.org/install/) installed, run this from the
repository root. `lake build` builds the library. The rest sends a short
experiment to Lean without adding a file to the project.

```sh
(
  cd lean
  lake build
  lake env lean --stdin <<'LEAN'
import Shikaku
open Shikaku
open ShellGuard.Examples

#eval validAt64 10 30 39
#eval validAt64 10 30 40
#check Grant.decision_iff

#eval Status.check grant query (sample 39)
#eval Status.check grant query (sample 40)
#eval execute (Status.facts grant query (sample 39)) Status.program 33
LEAN
)
```

[`import Shikaku`](../lean/Shikaku.lean) brings the definitions and proofs
into scope. The two `open` commands let us use short names. The grant,
query, and clock samples come from [the reference examples](../lean/Shikaku/Reference.lean#L506).

- `#eval` runs a computation. The first two answers are `true` and `false`.
- `#check` asks for the type of a term. For a theorem, that type tells
  us exactly what was proved.
- The last three answers are `some true`, `some false`, and `none`.
  Think `Option<bool>`. The full status program can grant at tick 39
  and deny at tick 40. At budget 33 it cannot complete its 34 instructions,
  even when the inputs would have passed.

Try replacing `33` with `34`. Then replace `sample 39` in the same line
with `sample 40`. Which change produces a decision? Which changes the
decision itself?

## Translate one statement

Read the type printed for [`Grant.decision_iff`](../lean/Shikaku/Grant.lean).

```lean
Shikaku.Grant.decision_iff (f : Facts) :
  execute f Grant.program 4 = some true ↔
    f.words 0 ≤ f.words 2 ∧ f.words 2 < f.words 0 + f.words 1
```

Read `(f : Facts)` as "pick any complete set of facts." Substitute the
slot names `start`, `width`, and `now` for `f.words 0`, `f.words 1`, and
`f.words 2`. Lean writes a function call with spaces, so `f.words 2`
asks the `words` function for slot 2. The right side says
`start <= now` **and** `now < start + width`.

The double arrow (`↔`) promises both directions. From left to right,
every grant the program accepts is in the interval. From right to left,
every time in the interval is accepted. A program that always denies
would satisfy the first half alone. The equivalence by itself still
wouldn't distinguish denial from failure outside the interval.
[`bytecode_correct`](../lean/Shikaku/Wire.lean#L206) supplies the stronger
result that execution actually returns the source Boolean.

## Why subtract?

In [Time.lean](../lean/Shikaku/Time.lean), `Nat` is an unbounded
nonnegative integer. Lean can write `start + width` without losing a
bit. Rust's `u64` and Lean's `UInt64` stop at `2^64 - 1`.

Take `now = u64::MAX`, `start = now - 1`, and `width = 3`. The grant
is one tick old. Its end is two ticks beyond the largest machine word.
Even saturating the end at `u64::MAX` would reject this valid last sample
because the comparison is strict.

1. Check `start <= now`. An earlier tick cannot qualify. This guard
   also matters in `Nat`, where `9 - 10` gives zero.
2. Subtract `start` from both sides of `now < start + width`. The
   inequality becomes `now - start < width`.
3. The difference lies between zero and `now`, so it fits in the word.
   The upper endpoint never has to fit.

Find `validAt_iff`. After `:= by`, the lines describe how to construct
a proof. `rw` rewrites the goal using an equality. Here it replaces a
Boolean test with the arithmetic statement that test decides. `omega`
finishes the resulting integer arithmetic. Then `validAt64_eq` splits on
the guard and shows that the bounded implementation agrees with `Nat`.

The [Rust VM](../rust/src/lib.rs) uses `checked_sub` to combine the guard
and subtraction. The [generated Rust](../rust/tests/fixtures/status.rs)
uses a wider sum. Lean proves the law for its own definitions. The [Rust
comparison](THREE-WAYS.md#model-check-rust) checks the implementations for
the fixed status program.

## How does that fact reach the bytes?

A proof about time alone says nothing about which order the VM loads
the clocks in. Open [Grant.lean](../lean/Shikaku/Grant.lean) again.
`policy` is a tree. `program` is a list of twelve literal bytes.
`assembled` connects them with `rfl`. Lean can reduce both sides of the
equality to the same value. If you change a slot number on one side,
that argument stops working.

The next proof, `decision_iff`, uses the assembly result to replace the
machine run with the value of the tree. To see why that replacement is
valid for a whole language, follow these definitions in order.

| Find | What to look for |
| --- | --- |
| [`Expr` and `Expr.eval`](../lean/Shikaku/Core.lean) | Think of a Rust enum indexed by its result type. A `.within` node needs three word expressions and returns a flag. The evaluator gives the tree its meaning. |
| [`emit` and `step`](../lean/Shikaku/Compiler.lean) | The compiler emits three loads and an operator. The operator pops `now`, `width`, and `start` in that order. |
| [`emit_correct`](../lean/Shikaku/Compiler.lean) | A subtree leaves its value above any older values. The rest of the instructions can proceed as if that value had simply been pushed. |
| [`assemble` and `bytecode_correct`](../lean/Shikaku/Wire.lean) | Check size limits, serialize, and recover the same operations on decoding. Successful assembly and enough budget let us use the compiler result. |

**Why prove something about a partly full stack?** While computing the
second operand, the first is already waiting there. A theorem about an
empty stack wouldn't apply. In `emit_correct`, `s` stands for the old
stack and `k` for the instructions still to come. [`build`](WITNESSES.md#can-a-checker-produce-a-compiler)
returns a program together with a derivation. `emit_correct` applies
`Emits.sound` to that derivation. Its induction combines the claims
for the children, letting each start where the previous one finished.

## What if the bytes came from somewhere else?

The compiler theorem starts with a tree. [`validation_iff`](../lean/Shikaku/Validation.lean)
starts with *any* bytes. The key observation is that `3 < 5` and `5 < 3`
leave different answers but exactly the same stack shape. No later
instruction branches on the answer. `step_erase` makes that observation
precise for each opcode, and `run_erase` extends it to the entire run.
The [Rust validator](../rust/src/lib.rs) uses the same idea when it
substitutes zeros and false values for actual inputs.

Lean's `Facts` provides a value for every index. A Rust slice can end
early. [`FiniteFacts`](../lean/Shikaku/Preparation.lean) models this
with three lists. If a policy loads word 2, even once, the word list
needs at least three entries. `requirements_iff` proves the maximum
of these requirements per table covers exactly the loads that occur.
`preparation_iff` adds these bounds to the conditions for a decision.
Try a missing slot in [the first tutorial](TUTORIAL.md#put-a-clock-on-it).

## Where do the names go?

Start with `q.job == g.job` in [status.shk](../examples/status.shk).
[`readModule`](../lean/Shikaku/Surface/Parser.lean) reads declarations.
[`layout`, `bind`, and `lowerTest`](../lean/Shikaku/Surface.lean) connect
the arguments to their slots and check their types. `conjoin_iff` proves
that combining a nonempty list of **already typed** requirements means
all of them must hold. The [core parser](../lean/Shikaku/Parser.lean)
can reach the same tree from [explicit slots](../examples/status.core.shk).

[`compileSource_correct`](../lean/Shikaku/Frontend.lean) starts from a
successful compilation and relates execution to the tree returned by
the parser. If the parser resolved a name to the wrong slot, the compiler
could faithfully implement that wrong tree. That's why [Check.lean](../lean/Check.lean)
compares both files to the independently pinned [status bytes](../lean/Shikaku/Status.lean#L104).

## Read a policy as a proposition

Put [the Shikaku source](../examples/status.shk), [`Status.policy`](../lean/Shikaku/Status.lean#L33),
and [`ShellGuard.allowed`](../lean/Shikaku/Reference.lean#L85) side by side.
The first is what a policy author writes. The second computes a Boolean.
The third is a proposition about the protocol. It mentions no slots,
stack, or compiler. Here `g` means grant, `q` means query, and `t` means
the sample at the instant of the check.

| Requirement | After expanding calls and looking up slots | Clause in `allowed` |
| --- | --- | --- |
| `live(facts)` | Flag 0 and the negation of flag 1 | `t.bound = true ∧ t.revoked = false` |
| `grant.reader != grant.owner` | Negate equality of words 0 and 1 | `g.reader ≠ g.owner` |
| `q.subject == g.reader` | Compare words 2 and 0 | `q.subject = g.reader` |
| `q.job == g.job` | Compare IDs 0 and 1 | `q.job = g.job` |
| `t.window == g.window` | Compare IDs 2 and 3 | `t.window = g.window` |
| `request.valid_from <= facts.unix < request.valid_until` | Compare words 3 and 4, then 4 and 5 | `q.validFrom ≤ t.unix ∧ t.unix < q.validUntil` |
| `within(grant.claimed, grant.lifetime, facts.elapsed)` | Apply `within` to words 6, 7, and 8 | `g.claimed ≤ t.elapsed ∧ t.elapsed < g.claimed + g.lifetime` |

One name is easy to misread. Shikaku's `live` is just the first row.
The independent reference's `ShellGuard.live` computes **all seven**
rows. Its `live_iff` connects that computation to `allowed`. The compiled
policy takes a different route to the same proposition.

Follow the job row through [`policy_iff`](../lean/Shikaku/Status.lean#L92).

1. `policy` contains `.eqId (.ident 0) (.ident 1)`. Evaluating the two
   leaves with `facts g q t` gives `identifier q.job` and `identifier g.job`.
2. The VM identifier contains bytes and a proof that there are exactly
   sixteen bytes. `same_id` shows that equality of the converted identifiers
   is equivalent to equality of the original IDs. The argument works
   both ways because the conversion preserves all the bytes.
3. `and_assoc` changes how the conditions are parenthesized. The proof
   can now line them up with the clauses of `allowed`. The single `simp`
   call uses these facts together.

In `decision_iff` the next step is to replace `check g q t` with
`some (policy.eval (facts g q t))` using `check_exact`. Equality of two
`some` values amounts to equality of their contents, which leaves exactly
the question `policy_iff` just answered.

## From an answer to a reply

The status decision alone cannot tell a server what to cache. Compare
the examples at the end of [Reference.lean](../lean/Shikaku/Reference.lean#L506).
The command deadline is tick 20. The reader's grant ends at tick 40.

| Tick | Request | Reader sees | Why |
| --- | --- | --- | --- |
| 10 | First query | Pending | Admission stores this summary. |
| 20 | Retry of the first query | Pending | The grant is live. The cached summary still describes tick 10. |
| 20 | New query | Cancelled | A fresh summary sees the command deadline. |
| 40 | Retry of the first query | Denied | The reader's grant has expired. |

[`ShellGuard.allowed`](../lean/Shikaku/Reference.lean#L85) is independent
of the compiler. [`Status.decision_iff`](../lean/Shikaku/Status.lean#L137)
connects that rule to the bytes. `packets_eq` then replaces each check
in the modeled host with the reference decision, so even the encoded
replies agree.

Finally, imagine two runs with different private command uploads but the
same grant, deadline, and public queries, including clock samples.
[`history_noninterference`](../lean/Shikaku/Status.lean#L222) says the
reader sees the same reply bytes in both. Even the number of private
updates can differ. The observation here is the modeled transcript.
Network timing and operating system behavior lie outside it.

Ready to test the argument? [Change one comparison and see what breaks](AUDIT.md#make-the-proof-fail),
or [inspect the assumptions](AUDIT.md#reproduce-the-checks) used by the
proofs. The [source map](README.md#follow-the-code) points to the other
paths through the implementation.
