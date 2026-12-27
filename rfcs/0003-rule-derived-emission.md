# RFC 0003: Derive scalar instruction selection from rules

- Feature name: `rule_derived_emission`
- Start date: 2026-12-26
- Status: Accepted
- RFC PR: [#38](https://github.com/shikaku-lang/shikaku/pull/38)
- Tracking issue: [#39](https://github.com/shikaku-lang/shikaku/issues/39)
- Experiment: [#37](https://github.com/shikaku-lang/shikaku/pull/37)

## Summary

Should the rules that specify a correct translation also construct the
instructions we ship?

**Yes.** Use [`ScalarWitness.build`](../lean/Shikaku/Compiler.lean)
to implement `Shikaku.emit`. The same rules now determine which
translations are permitted and construct the instructions. Prove
from the rules that every typed scalar expression has exactly one
translation and that it computes the right value. For this switch,
also prove exact agreement with the [handwritten emitter](../lean/Shikaku/ScalarReference.lean).

Consider this helper from [ShellGuard's status policy](../examples/status.shk).

```rust
predicate matches(g: Grant, q: Request, t: Facts) {
    require q.subject == g.reader;
    require q.job == g.job;
    require t.window == g.window;
}
```

Start with all three pairs equal. The helper must return true.
Change only `t.window` and it must return false. We could check the
window first and get exactly the same answers. Why insist on the
original order? **It affects which policies fit on the stack.**

## Motivation

The handwritten emitter already had a correctness proof.
[The experiment](../docs/WITNESSES.md#can-a-checker-produce-a-compiler)
added a second description of instruction selection, one rule for each
of the 15 scalar expression forms, and proved that both descriptions
agree.

Make the rules the one place to specify how each expression translates.
The compiler constructs evidence that its output follows those rules.
A separate proof checks **every** translation the rules permit against
the expression's meaning. Did a new rule admit an incorrect program?
Did it admit a second, equally correct program by accident?

This distinction matters to hosts. Reordering operations can change
the stack requirement. Replacing an equality test of a word with itself
by `true` can remove the only load of a missing fact. Both changes
can preserve every Boolean answer on complete inputs.

## Guide-level explanation

### Two correct programs, two different stack bounds

Call the three comparisons in `matches` subject, job, and window.
The [frontend](../lean/Shikaku/Surface/Plan.lean) groups the last two
together. Each comparison loads two operands and replaces them with
one flag. Each AND replaces two flags with one. That gives
`3 x 3 + 2 = 11` instructions in either order.

| Execution order within the helper | Peak extra stack slots |
| --- | ---: |
| Subject, job, window, AND, AND | 4 |
| Window, job, AND, subject, AND | 3 |

In the first row the subject and job flags are still live when the
VM loads both window IDs. In the second row the VM combines the
window and job flags before loading the subject and reader.

Suppose a caller checks 29 flags before calling `matches` as its
last requirement. All 29 flags are still live when the helper starts.
The first order reaches 33 slots and the compiler rejects the program.
The second reaches exactly 32 and fits. In the [actual status program](../lean/Shikaku/Status.lean)
only the result of `eligible` is live on entry to `matches`.

Try the two orders with `lake env lean --stdin` from `lean/` after
`lake build`. The slots come from `entry status`. Reversing both ANDs
in the tree lets today's compiler produce the alternative order.

```lean
import Shikaku
open Shikaku

def subject : Expr .flag := .eqWord (.word 2) (.word 0)
def job : Expr .flag := .eqId (.ident 0) (.ident 1)
def window : Expr .flag := .eqId (.ident 2) (.ident 3)
def current : Expr .flag := .and subject (.and job window)
def flipped : Expr .flag := .and (.and window job) subject

-- Commutativity justifies both swaps for every complete set of facts.
example (f : Facts) : current.eval f = flipped.eval f := by
  simp [current, flipped, Expr.eval, Bool.and_comm]

-- The same starting depth exposes the difference at the format limit.
#guard (compile current).length == 11 && (compile flipped).length == 11
#guard !fitsStack (compile current) 29 && fitsStack (compile flipped) 29

-- Build the caller from the last requirement back to the first.
-- The 29 flag loads and 29 ANDs bring both programs to 69 instructions.
def caller (last : Expr .flag) : Expr .flag :=
  (List.range 29).foldr (fun i rest => .and (.flag i.toUInt8) rest) last

#guard (assemble (caller current)).isNone && (assemble (caller flipped)).isSome
```

### Leave the instruction list blank

The compiler knows the typed tree `e` and the instructions `k` that
must follow it. The missing value is the finished list `out`. The
relation `Emits e k out` specifies which list can fill that blank.
For AND, the right child determines the continuation `m` for the left.

```lean
  | and {a b : Expr .flag} {k m out : List Op} :
      Emits b (.and :: k) m → Emits a m out → Emits (.and a b) k out
```

For the inner AND, put the window comparison in front of the AND,
then put the job comparison in front of the window comparison. The
outer AND puts the subject comparison first. The compiler builds
from right to left so it can prepend each instruction in constant
time. The VM executes the result from left to right.

The same three lines from #37 construct the list for every scalar form.

```lean
def build {t : Ty} (e : Expr t) (k : List Op) : {out // Emits e k out} := by
  cases e <;> exact ⟨_, by constructor <;> exact (build _ _).property⟩
termination_by structural e
```

Lean fills the first underscore in `⟨_, ...⟩` by unification when it
elaborates the definition. Each recursive call handles a strict child.
At runtime the proof is erased. The compiler visits each node once
and prepends one instruction per node. The host receives ordinary
bytecode and validates it independently.

## Reference-level explanation

Keep the type and callers of `emit`. Move `Emits`, `build`, and the
proofs about the rules into the scalar compiler so it can use them
without importing the frontend. Project the list from the witness.

```lean
def emit {t : Ty} (e : Expr t) (k : List Op) : List Op :=
  (ScalarWitness.build e k).val
```

Keep `compile p = emit p []`. [Marker `01` assembly](../lean/Shikaku/Wire.lean)
uses this definition for whole policies. [Marker `02` lowering](../lean/Shikaku/ByteCompile.lean)
already calls `emit e []` for scalar fragments and wraps each instruction
as a scalar operation. Leave byte loads, lengths, equality, and contract
tables in that lowering pass. There is no compiler mode or fallback.

### What the rules must guarantee

For any result type `t`, expression `e : Expr t`, and continuation
`k : List Op`, establish three properties independently of the
handwritten emitter.

1. **Existence.** `build e k` terminates and supplies a list together
   with a derivation. Even a tree that exceeds the instruction limit
   has a translation. Assembly checks the limits later.
2. **Uniqueness.** If `Emits e k a` and `Emits e k b`, then `a = b`.
   Induct on the first derivation and inspect the second. For AND,
   uniqueness for the right child fixes the same middle list in both
   derivations. Uniqueness for the left child then fixes the result.
3. **Soundness.** For every derivation, total fact table `f`, and
   initial stack `s`, running the list has the same effect as pushing
   the tagged source value and running `k`. The equality includes a
   continuation that fails.

```lean
Emits e k out → run f out s = run f k (pack t (e.eval f) :: s)
```

Existence and uniqueness give `Emits e k out ↔ out = emit e k`.
Apply soundness to the derivation in `(build e k).property` to recover
`emit_correct`. Preserve `compile_correct`, the [width guard length
and stack theorems](../lean/Shikaku/Widths.lean), and the existing
[finite input guarantees](../lean/Shikaku/Preparation.lean).

### What this migration must preserve

The original `build_eq` compared the builder with `emit`. After the
switch that comparison would reduce to comparing the builder with
itself. Keep a frozen copy of the handwritten function as
[`referenceEmit`](../lean/Shikaku/ScalarReference.lean). Include its
module in the [audit](../lean/Audit.lean) and [tests](../lean/Check.lean).
Keep it out of the transitive imports of the [driver](../lean/Main.lean).

The new `build_eq` proves `emit e k = referenceEmit e k` for every
typed tree and every tail, including nonempty ones. With the shared
parser, limits, and encoder, [`source_eq`](../lean/Shikaku/ScalarWitness.lean)
proves equality of the complete scalar compilation results for every
input string. That includes malformed source, resource rejection,
diagnostics, and every byte on success.

Keep [`compileProgram_scalar`](../lean/Shikaku/ByteFrontend.lean).
It connects scalar **successes** to the driver. The driver also accepts
byte policies that `compileSource` rejects. Exact list equality covers
the embedded scalar fragments. Proving the meaning of all byte-specific
lowering remains separate work.

No syntax, typing, [interface](../docs/INTERFACE.md), VM instruction,
wire format, or [admission rule](../docs/GRAMMAR.md#validation-and-budget)
changes. Hosts see the same input requirements, stack peaks, costs,
and error precedence. The switch adds no runtime dependency or axiom.
The parser, native code generation, and Rust VM retain their existing
trust assumptions.

### How to check the design

[#37](https://github.com/shikaku-lang/shikaku/pull/37) proved soundness
directly and characterized the permitted list by its equality to the
handwritten emitter. In the [scalar compiler](../lean/Shikaku/Compiler.lean),
`Emits.unique` now compares two derivations directly. The proof of
`emits_iff` uses that result and the builder's derivation, so it
survives removal of the reference.

- Build with the pinned Lean toolchain. Run the axiom audit, proof
  replay, and [Nanoda](../docs/AUDIT.md#a-second-implementation) on
  the new and retained results.
- Exercise 32 and 33 stack slots and 1,024 and 1,025 instructions.
  Compare the actual driver outputs for the named and core examples
  across both markers. Keep the independent byte literals, generated
  Rust fixtures, and Rust VM and Wasm comparisons unchanged.
- **Replace** the AND rule with the reversed order. As in the
  [audit exercise](../docs/AUDIT.md#make-the-proof-fail), use
  commutativity in the stack proof. Soundness and uniqueness should
  still hold. Agreement with `referenceEmit` must fail.
- **Add** the reversed rule alongside the original. For two distinct
  flag slots the rules now permit two lists. Uniqueness must fail even
  if the builder keeps choosing the original rule.

## Drawbacks

Dependent rules can make a failed proof harder to diagnose than a
missing pattern match. Proofs that unfold `emit` need adjustment.
Keeping the previous emitter during migration temporarily leaves two
descriptions to maintain. Equal bytecode tells us nothing about Lean
build time or compiler memory use.

## Rationale and alternatives

Keeping the handwritten emitter and removing the experiment would
give us a shorter implementation with a soundness proof. We prefer
the rules because reviewers can read exactly which translations are
permitted, prove properties of all of them, and use those same rules
to construct the executable compiler.

Allowing several translations and choosing the cheapest would admit
the second order for `matches`. That requires a cost model, a way to
break ties, and a decision about changes to admission. Exact agreement
isolates the compiler switch from those decisions.

## Prior art

[Rupicola, section 2.2](https://jamner.net/papers/rupicola-PLDI22.pdf#page=4)
leaves target instructions open while a proof determines their order.
Shikaku's rules fix one list for each tree and continuation. The
[witness guide](../docs/WITNESSES.md#how-to-find-a-witness) compares
this approach with searching for a program among alternatives.

## When to retire the reference

Keep the handwritten comparison through the v0.2 VM soft freeze.
It catches accidental changes to operand order and stack requirements
while hosts test the formats. Review its retirement before the first
intentional change to scalar instruction selection. Removing the
reference must leave the three proofs about the rules intact.
Track the release decision separately in [#39](https://github.com/shikaku-lang/shikaku/issues/39).

## Future possibilities

Exact agreement is a condition of this migration. It does not freeze
instruction selection forever. A later proposal could justify a new
translation by accounting for the affected hosts and resource limits.
Byte-specific rules could also help prove that a checked byte policy
and its lowered program make the same decision.

### How little would Shikaku need to compile itself?

Start with scalar emission. Give a Shikaku predicate a typed tree, a
continuation, and a candidate instruction list. Ask whether the list
follows the rules above. Then leave the list blank. Can Lean derive
the emitter from that same predicate?

Try just two additions to the [existing structs and enums](../docs/GRAMMAR.md#named-policies)
in a compiler experiment.

- **Immutable, persistent lists.** Prepend a value in constant time
  by sharing the old tail. A list of binding records gives us a map.
  A list of keys gives us a set. Saving the head of an environment
  lets us restore the enclosing scope without copying it.
- **A bounded fold.** Visit each element of a supplied list once,
  passing the state produced by one step into the next. A step can
  build a new list while carrying an environment.

For emission, start with the continuation as the output list and
the root as the only pending visit. Pop a node, prepend its instruction,
and push its children from left to right. The right child comes off
the stack first, so its code ends up after the left child's code.
For a tree of `n` nodes, a fold with one step per input node suffices.
Each step consumes one visit and adds one instruction. Require the
pending stack to be empty at the end.

How far would those take us? The [Lean frontend](../lean/Shikaku/Surface/Infer.lean)
already represents type bindings as `List (String × TypeExpr)`. In the
[lease example](../examples/lease.shk), the first argument binds `T`
to `JobId`. The second must agree. Looking up `T` and rejecting a
conflicting `WindowId` is a library operation. A list lookup can
inspect every binding, so repeating it at every node can still cost
quadratic work. Account for that before choosing a representation.

[Reia's `mapfold_subtrees`][reia] combines a rewrite with a fold.
It rebuilds a node while threading state through its children. The
[binding pass][bindings] visits the right side of a match first,
then visits the left in match scope. The pass chooses where to
descend and which state to pass on.

In Shikaku we could describe the same traversal as a relation. Fix
the input tree and initial state. The rewritten tree and final state
are witnesses. The state between siblings is another witness, just
like the list `m` connecting the two children in the AND rule.
Try deriving this traversal in a library before making it a primitive.

The first milestone is to prove that the Shikaku definition accepts
exactly `emit e k` for every admitted tree and continuation. Then try
type inference, parsing, and eventually compiling the compiler's own
source. Whether those two additions suffice is an open question.
Keep construction in Lean and preserve the bounds on work, storage,
and output. None of this requires adding an opcode to the v0.2 VM.

[reia]: https://github.com/tarcieri/reia/blob/77b8b5603ae5d89a0d8fc0b3e179ef052260b5bf/src/compiler/reia_syntax.erl#L11-L31
[bindings]: https://github.com/tarcieri/reia/blob/77b8b5603ae5d89a0d8fc0b3e179ef052260b5bf/src/compiler/reia_bindings.erl#L90-L106

### How much search would we actually need?

Today's rules leave no choices for a solver. Suppose a future compiler
has two proved translations at each site. Give each site one Boolean
variable. If every restriction rules out one choice or a pair of
choices, finding a compatible assignment is a 2-SAT problem. For
example, if sites `a` and `b` cannot both use their second translation,
the clause is `!a || !b`. Choosing the second at either site forces
the first at the other. An [implication graph](https://users.ece.utexas.edu/~garg/publicCompanion/chapter18-classical.html)
lets us find a solution or detect a conflict in linear time.

Classify the constraints **together**. Suppose three optional rewrites
each cost one extra instruction and we have two to spare. Every pair
fits. The forbidden triple needs `!a || !b || !c`. This clause is
Horn (it has at most one positive literal). If **all** clauses are
Horn, forward chaining finds the least satisfying assignment when one
exists. A clause like `a || b` would break that assumption.

[Schaefer's dichotomy theorem][schaefer] classifies feasibility for
fixed finite sets of Boolean relations. Finding the cheapest feasible
translation is a separate question. Keep any such search in Lean and
check the resulting program independently.

[schaefer]: https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf#page=2
