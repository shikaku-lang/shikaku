# Could Shikaku compile itself?

A compiler is *self-hosting* when it can compile its own source.
Shikaku's compiler is written in Lean, and we have no immediate plans
to change that. What would it take to write a compiler in Shikaku
and still use Lean to prove it correct?

## Could Shikaku check its own compilation?

Give a predicate a source program and the bytecode someone
claims to have compiled from it. If we can write that predicate, leave
the bytecode blank. Can we derive a procedure that fills it in?

The [scalar compiler](../lean/Shikaku/Compiler.lean) already constructs
instructions from rules over typed expressions in Lean. Let's try one
rule in Shikaku today, then ask [how to walk a whole tree](#who-gets-to-recurse)
without giving policies unrestricted recursion.

## Both programs pass validation

The [grant policy](../examples/grant.shk) asks whether a grant is
still valid. In the compiler's core syntax, `within` takes the
start tick, the lifetime in ticks, and the current tick, in that
order. Each `word` names a slot in the host's input table.

```text
(within word:0 word:1 word:2)
```

The grant starts at tick 10 and lasts 30 ticks. The host supplies the
current tick in slot 2. Suppose a compiler gets the last two loads
backwards.

| Loads before `within` | Question at tick 40 | Tick 39 | Tick 40 |
| --- | --- | --- | --- |
| `0, 1, 2` | Is `10 <= 40 < 10 + 30`? | Allow | Deny |
| `0, 2, 1` | Is `10 <= 30 < 10 + 40`? | Allow | Allow |

Both programs cost four instructions, need three words, and leave one
Boolean. The [VM validator](../lean/Shikaku/Validation.lean) has every
reason to admit both. It never saw the source. Even a test at tick 39
would miss the mistake.

After [building Shikaku](LEAN.md#ask-lean), run this from `lean/` to
check all the Lean blocks in the guide together.

```sh
set -o pipefail
sed -n '/^```lean$/,/^```$/p' ../docs/BOOTSTRAPPING.md |
  grep -v '^```' |
  lake env lean -DwarningAsError=true --stdin
```

`Grant.program` is the [handwritten byte sequence](../lean/Shikaku/Grant.lean)
we expect. To make the second program, swap the loads and serialize
the list with an empty continuation. A continuation `k` is the code
that runs after the expression.

```lean
import Shikaku.Grant
import Shikaku.ByteFrontend
open Shikaku Shikaku.ScalarWitness

def swapped (k : List Op) : List Op :=
  .word 0 :: .word 2 :: .word 1 :: .within :: k

#guard validate Grant.program
#guard validate (serialize (swapped []))
```

Hold the start and lifetime fixed. Advancing the clock by one tick
should take us to the first instant outside the grant. In the second
program it extends the lifetime instead.

```lean
def atTick (now : Nat) : Facts :=
  { representatives with words := fun i =>
      if i == 0 then 10 else if i == 1 then 30 else now }

#guard execute (atTick 39) Grant.program 4 == some true
#guard execute (atTick 39) (serialize (swapped [])) 4 == some true
#guard execute (atTick 40) Grant.program 4 == some false
#guard execute (atTick 40) (serialize (swapped [])) 4 == some true
```

How many more examples would identify the right program? With a
budget of four instructions, [six observations suffice](WITNESSES.md#can-we-leave-the-bytecode-blank)
to recover the exact bytes in Lean. That experiment starts from the
interval we want to recognize. Here we have the source tree as well,
so we can ask a different question. Did the compiler follow its rules?

## A Shikaku program can check another Shikaku program

Give [`check-within.shk`](../examples/check-within.shk) the three slot
numbers from the source and the candidate's twelve bytes. We can catch
the mistake without picking a tick. The numbers `0, 1, 2` describe
*where* the program must look. The values `10, 30, 40` never enter the
checker.

```rust
    let [83, 72, 75, 1, 2, start, 2, width, 2, now, 12, 0] = t.code;
```

The first four bytes are `SHK` and the scalar marker `01`. Each `2`
introduces a word load. The [slice pattern](BINARY.md) captures its
operand. The last instruction is `within` with a zero operand. A
different opcode fails recognition. A swap has the right shape and
gets a Boolean answer.

```rust
    require start == t.start_slot;
    require width == t.width_slot;
    require now == t.now_slot;
```

Compile the checker to marker `03` and run it in the Lean VM. First
hold the source fixed and change only the candidate. Then keep that
candidate and change only the source. **The very same bytes are a
correct translation of a different expression.**

```lean
#eval show IO Unit from do
  let source ← IO.FS.readFile "../examples/check-within.shk"
  let bytes ← IO.ofExcept (compileProgram source)
  let some p := Pattern.validate bytes | throw (IO.userError "invalid checker")
  let check := fun (slots : List UInt64) (code : List UInt8) =>
    p.evaluate { words := slots } [code] p.steps p.pairs p.reads

  let other := serialize (swapped [])
  let .ok true := check [0, 1, 2] Grant.program | throw (IO.userError "rejected grant")
  let .ok false := check [0, 1, 2] other | throw (IO.userError "missed swap")
  let .ok true := check [0, 2, 1] other | throw (IO.userError "ignored source")

  let wrongOp := serialize [.word 0, .word 1, .word 2, .sumCmp .le]
  let .error .recognition := check [0, 1, 2] wrongOp
    | throw (IO.userError "wrong shape")
  pure ()
```

The host must get the slot numbers independently. Extract them from the
candidate and the checker will happily confirm every swap. This example
starts with a known expression shape and three indices. It doesn't
parse the original file.

## The instruction list is a witness

`Emits e k out` says that the instructions in `out` implement the typed
expression `e` according to the [emission rules](../rfcs/0003-rule-derived-emission.md)
and end in `k`. Fix the tree and the continuation. Only `out` is open.

The `within` rule starts by putting `within` in front of `k`. It asks
for the current tick immediately before that instruction, then the
lifetime before the tick, and finally the start before the lifetime.
We construct the list from right to left so the VM can run it from
left to right. Let `s`, `w`, and `n` be the source slots for start,
width, and now.

```lean
theorem within_emits (s w n : UInt8) (k : List Op) :
    Emits (.within (.word s) (.word w) (.word n)) k
      (.word s :: .word w :: .word n :: .within :: k) :=
  .within (.word n _) (.word w _) (.word s _)
```

Why do exactly those three comparisons suffice? Call the candidate
slots `a`, `b`, and `c`. If the rules admit that candidate, `Emits.unique`
forces its list to equal the one above. Comparing the lists leaves
three equalities. Conversely, substitute those equalities and the
derivation above applies. This works for **every** continuation,
even if the source loads the same slot twice.

```lean
theorem within_iff (s w n a b c : UInt8) (k : List Op) :
    Emits (.within (.word s) (.word w) (.word n)) k
      (.word a :: .word b :: .word c :: .within :: k) ↔
    a = s ∧ b = w ∧ c = n := by
  constructor
  · intro h
    simpa using h.unique (within_emits s w n k)
  · rintro ⟨rfl, rfl, rfl⟩
    exact within_emits _ _ _ k

example (k : List Op) : ¬ Emits Grant.policy k (swapped k) := by
  rw [Grant.policy, swapped, within_iff]
  decide
```

Uniqueness alone would let us specify the wrong order just as precisely.
The separate theorem `Emits.sound` relates every derivation to evaluation
of the expression for all total fact tables and initial stacks.
[`Grant.decision_iff`](../lean/Shikaku/Grant.lean) goes further for this
particular file and states the time interval in arithmetic.

`within_iff` proves the comparison rule for decoded instructions.
The runs above test the compiled checker on concrete files. The
[byte compiler proof](AUDIT.md#check-binary-patterns) now connects
a checked entry to the Lean VM, including failed matches. To close
the loop for this checker, we still need to show that its entry
decodes the intended instructions and checks exactly the relation
in `within_iff`.

For a general scalar checker, prove in Lean that for every admitted tree,
continuation, and candidate list, **the checker accepts exactly when
`Emits e k out` holds**. One direction excludes wrong translations.
The other ensures we can submit every correct one under these rules.
By `emits_iff` that pins down exactly `emit e k`.

Now ask the compiler to [construct the witness](WITNESSES.md#can-a-checker-produce-a-compiler).
Here each node selects one rule and each premise visits a smaller tree.
That gives us a procedure. An arbitrary Boolean checker needn't tell us
how to find an answer efficiently. We must also prove the builder
succeeds for every admitted input in the subset.

## How little language would we need?

**The compiler can understand more Shikaku than it uses.** A compiler
written without generics could still check a generic policy. Pick a
small subset in which to write the compiler and ask whether it can
compile every construct it uses, including the ones used by its own
libraries. That is the subset a bootstrap compiler would have to know.
Only consider features that earn their place independently of self-hosting.

Start with today's [records, enums, and nominal types](TYPES.md).
[Binary patterns](BINARY.md) can take apart bounded input. For the
first traversal, try the two ideas in [RFC 0003](../rfcs/0003-rule-derived-emission.md#how-little-would-shikaku-need-to-compile-itself).
Both are hypothetical.

- **Persistent lists.** Prepending an instruction shares the old tail.
  Keep a second list of pending visits. Saving the head of either list
  preserves the old version.
- **A bounded fold.** Give the traversal one step per input node. At
  each step take a pending node, prepend its instruction to the output,
  and push its children in source order. Reject an early empty stack
  or any visits left at the end.

Here is the grant again. The next visit is on the left. Start with
the root pending and the continuation already in the output.

| After visiting | Pending visits | Output before `k` |
| --- | --- | --- |
| Nothing yet | `within` | Empty |
| `within` | `now, width, start` | `within` |
| `now` | `width, start` | `word:2, within` |
| `width` | `start` | `word:1, word:2, within` |
| `start` | Empty | `word:0, word:1, word:2, within` |

Where did the tree come from? One experiment could use a bounded
table of nodes with child indices. Put the root first. Check types,
arities, and index bounds. Require children to follow their parents
and each node except the root to occur exactly once as a child.
This rules out cycles, sharing, and unreachable nodes. Otherwise a
small table can describe a very large tree by using the same child
twice at each level.

Why does the fold finish even though the first step grows the pending
list from one entry to three? Count all the nodes in the pending
**subtrees**. Replacing a root with its children removes exactly that
root. In the grant example the count goes from 4 to 3 to 2 to 1 to 0.
For `n` nodes we get `n` visits and `n` instructions before `k`.

A visit still has to find the node. Scanning a list of `n` entries on
each visit can take quadratic work. Count the cost of checking the input
representation too. Whether we can do all of this economically with
just those two additions is open.

## Who gets to recurse?

**Let the traversal own the recursion. Let the programmer own the
transformation.** A pass could rewrite a tree and carry state from one
child to the next without being able to call itself.

Reia's [`mapfold_subtrees`][reia] operates on the immediate children.
It rebuilds the parent and returns the final state. The [binding
pass][bindings] chooses where to descend. For a match it visits the
right side first, then uses the resulting bindings to visit the left
side in match scope. A lambda inherits the outer bindings and keeps
its own local bindings private.

This division of work turns up in several forms.

| Compiler or library | What the traversal does |
| --- | --- |
| [Erlang syntax tools][otp] | `mapfold_subtrees/3` visits the immediate children from left to right and leaves the root to the caller. |
| [Core Erlang][core] | `cerl_trees:mapfold/4` offers a step before and after visiting children and can skip a subtree. |
| [GHC's common subexpression elimination pass][ghc] | `mapAccumL` carries the updated environment from one binder substitution to the next. |
| [OCaml's ppxlib][ppx] | `fold_map` threads an accumulator. `map_with_context` passes information down to children. |

### What should a sibling inherit?

Consider the [caveat policy](../examples/caveat.shk).

```rust
    require match c {
        Caveat::ReadOnly => r.is_read,
        Caveat::ExpiresAt(deadline) => r.now < deadline,
    };
```

The name `deadline` belongs only to the second arm. The [compiler](../lean/Shikaku/Surface.lean)
resolves each payload in the enclosing scope. Both arms contribute
to the same instruction budget because the VM executes both. The
first costs three instructions, the second six, and their OR one.

Restore all the state on leaving an arm and we refund the instructions
we just emitted. Keep all of it and a local name can escape. **Pass
scope down the tree. Carry the running cost across it.**

### Can we derive a bounded traversal?

Try one fixed order in Lean. Visit the left child, visit the right
child with the resulting state, then rewrite the parent. This is a
full postorder traversal. Reia gives the pass more control. Here we
can prove a bound without inspecting the particular rewrite.

Use a binary tree with numbers at the leaves. Count every occurrence,
including the forks. Let `σ` be the type of the state. One call to
`step` returns a rewritten tree and the next state.

```lean
namespace Bootstrap

inductive Tree where
  | leaf (value : Nat)
  | fork (left right : Tree)
  deriving BEq

def nodes : Tree → Nat
  | .leaf _ => 1
  | .fork l r => nodes l + nodes r + 1

variable {σ : Type} (step : Tree → σ → Tree × σ)
```

`Walk step t s out n` means we can start with tree `t` and state `s`
and produce the pair `out` in `n` direct calls to `step`. At a fork, let `a`
and `b` be the results for the two children. Each pair holds a tree
in its first field and a state in its second. **The intermediate state
`a.2` is a witness**, just like the continuation between two premises
of `Emits`. The right child starts with exactly that state.

```lean
inductive Walk : Tree → σ → Tree × σ → Nat → Prop where
  | leaf (x : Nat) (s : σ) :
      Walk (.leaf x) s (step (.leaf x) s) 1
  | fork {l r : Tree} {s : σ} {a b : Tree × σ} {i j : Nat} :
      Walk l s a i → Walk r a.2 b j →
      Walk (.fork l r) s (step (.fork a.1 b.1) b.2) (i + j + 1)
```

As in the [scalar compiler](../lean/Shikaku/Compiler.lean), leave the
result blank. The constructors determine the output from the child
derivations. Lean checks that both recursive calls take strict children
of the original tree. Neither call can revisit a tree returned by `step`.

```lean
def visit (t : Tree) (s : σ) :
    {out // Walk step t s out (nodes t)} := by
  cases t with
  | leaf x => exact ⟨_, .leaf x s⟩
  | fork l r =>
    let a := visit l s
    let b := visit r a.val.2
    exact ⟨_, .fork a.property b.property⟩
termination_by structural t
```

Try changing `visit r a.val.2` to `visit r s`. The recursion still
goes into a smaller tree, but Lean rejects the derivation. The right
child has started over with the parent's state. The `fork` rule
requires the state that came back from the left child.

The builder supplies one derivation. Does *every* derivation charge
exactly once per input node? A leaf costs one call. At a fork the
two induction hypotheses replace the child costs with the sizes of
the original subtrees. The final call accounts for the fork itself.

```lean
theorem Walk.count {t : Tree} {s : σ} {out : Tree × σ} {n : Nat}
    (h : Walk step t s out n) : n = nodes t := by
  induction h with
  | leaf => rfl
  | fork _ _ left right => rw [nodes, left, right]
```

Try a rewrite that wraps every visited node in a new fork and attaches
the next serial number as a leaf. The two original leaves get 0 and 1.
Their parent gets 2. We finish after three calls with **nine** nodes.
Following the newly created leaves would keep generating work forever.

```lean
def stamp (t : Tree) (i : Nat) : Tree × Nat :=
  (.fork t (.leaf i), i + 1)

def stamped := (visit stamp (.fork (.leaf 8) (.leaf 9)) 0).val

#guard stamped == (.fork (.fork (.fork (.leaf 8) (.leaf 0))
    (.fork (.leaf 9) (.leaf 1))) (.leaf 2), 3)
#guard nodes stamped.1 == 9

end Bootstrap
```

### Which bounds would the host need?

Structural descent proves termination here. Why also require the
traversal to visit each child **once**? Calling it twice on the same
smaller child would still terminate and could double the work at
every level.

For a nonempty tree with `n` nodes and at most `d` nodes on any path
from root to leaf, a depth-first implementation can follow `n - 1`
child edges downward and keep at most `d` open traversal frames by
remembering the next child in each frame. A variant with one callback
on entry and one on exit would make `2n` calls on a full walk.
These are design bounds for those implementations. `Walk.count` proves
the callback count for the postorder rules above.

For admission, bound the input size and depth, the work per callback,
the size of each frame, the state, and the output. A callback that
scans its entire rewritten subtree can still make the pass quadratic.
Count expanded occurrences too. A helper called twice can expand
twice even though the source contains only one definition.

### How much control could the pass keep?

The postorder example fixes the order and passes the same kind of
state everywhere. To recover Reia's flexibility, try a library built
on a bounded structural fold. Let each rule choose an order for the
original children and the context each receives. A match could visit
the right child first. A rule could skip a child. Require each child
to appear at most once in that schedule. Only a separately budgeted
pass could descend into newly built nodes.

The compiler could specialize the fold to a known transformation so
the resulting code stays first-order. Walking a tree supplied at
runtime would still need an execution model for that walk. Keep the
experiment in Lean or a compiler profile. The [v0.2 policy VM](GRAMMAR.md#bytecode)
executes a fixed sequence of instructions.

### What belongs in a library?

In the [lease example](../examples/lease.shk), the first argument binds
`T` to `JobId`. The second must agree. A list of key-value pairs can
represent these [bindings](../lean/Shikaku/Surface/Infer.lean). Keep the
old list when entering a scope and restore it on exit. Within a scope,
reject a conflicting binding instead of silently replacing it.

Try building symbol tables, visitors, and parser combinators from
these operations before adding primitives for them.

If repeated lookup dominates, keep the list as the specification.
A compiler could substitute an optimized persistent map or call a Rust
extension. Prove that lookup, updates, and restoration of old versions
agree. If iteration affects emitted bytes, specify its order too.
[Aeneas](../tests/aeneas/README.md) could help connect the Rust
implementation to those Lean proofs.

### Can we build without the optimizer?

For a graph of shared expressions, several traversals can respect
every dependency. Which one needs the fewest temporary values? The
[scheduling experiment](EXTENSIONS.md) tries an allocating SAT builder
and a separate allocation-free checker on an eight-node graph. A
bootstrap compiler could propose the order once and pass just the
witness to a smaller host. The [Lean experiment](EXTENSIONS.md#can-a-scheduler-change-the-answer)
proves that every checked order preserves the scalar decision when
the graph represents the policy and the input layouts agree.

Suppose the solver exhausts its decision budget. In the example,
source order still works with four slots. A bootstrap build with
only three slots would need another checked order or would have
to stop. The fallback must meet the same contract.

CakeML faced a related problem when compiling its compiler inside
HOL4. Register allocation was too expensive to run symbolically.
[The Verified CakeML Compiler Backend](https://cakeml.org/jfp19.pdf#page=43),
section 11.3.1, describes checking an external allocator's proposed
graph coloring. An edge connects values that cannot share a register,
so its endpoints must receive different colors. If the check failed,
CakeML fell back on its verified allocator. The bootstrapped compiler
ran that allocator directly, without an external proposal.

## Replace one pass at a time

1. **Check scalar instructions.** Start with an already typed tree.
   Let Lean construct the list and let the proposed checker verify it.
   Keep the swapped loads as a negative test.
2. **Construct the list.** Derive the bounded traversal. Prove it
   succeeds on every admitted input and satisfies the same relation.
   Check the [encoding and limits](../lean/Shikaku/Wire.lean) on the
   actual bytes, including the case where the list is too large.
3. **Move the boundary back to source.** Take on lowering, type
   checking, name resolution, and parsing one at a time. Keep a Lean
   specification at each boundary. Check rejected inputs too. A proof
   about a supplied tree cannot catch a parser that dropped a requirement.
4. **Compile the compiler.** Use Lean to build the first compiler
   written in the subset. Run that compiler on the very same source,
   then run its output on that source again. Pin the target, libraries,
   extensions, and build options. For a reproducible build, compare
   the last two artifacts byte for byte.

The subset has to cover **how the compiler produces witnesses**.
Compiling a checker for `Emits` still leaves us needing a builder.
If Lean derives that builder afresh on every build, we still need Lean
to compile the compiler. A self-hosted build would have to reproduce
the builder too, with its own source, working storage, and output
all fitting within the declared bounds.

A compiler host could delegate unfinished passes to Lean through
an explicit extension, possibly indefinitely. Record which passes
still depend on it. A call straight back to Lean to compile the whole
source would tell us little about the expressive power of Shikaku.
Even if the last such call disappears, **Lean would still specify the
language and prove the implementation correct.**

### Keep the policy VM small

An opt-in compiler profile could use `alloc` for trees and maps and
call a Rust SAT or SMT solver for hard searches. Today's [`shikaku-sat`](SAT.md)
is a separate library. A satisfying assignment can propose a witness.
Check it against the original predicate. For a refutation, check the
certificate and the connection between the clauses and the question
we asked. An interrupted search leaves the question open.

Give each extension an explicit contract and bounds on work, storage,
and output. Account separately for deriving a builder, running it, and
checking its result. Keep compiler extensions disabled in ordinary
authorization hosts. The [v0.2 VM](GRAMMAR.md#validation-and-budget)
stays allocation-free and returns a Boolean on success. The compiler
host would collect witnesses outside that interface.

If self-hosting demands unrestricted recursion or a search instruction
in the policy VM, stop. A useful translation checker is worth having
on its own.

## Would that solve "Trusting Trust"?

Suppose a compiler recognizes its own source and quietly emits the
same faulty compiler again. Two successive builds agree. That is
exactly the problem in Ken Thompson's [*Reflections on Trusting Trust*,
stage III][thompson]. An independent build using [diverse
double-compiling][ddc] offers another way to investigate whether a
compiler binary corresponds to its source.

For Shikaku, publish the compiler source, the exact artifact, and
evidence an independent checker can verify. Ask two questions.

- **Does this artifact implement the published source?** Check the
  translation all the way from the source bytes to the installed
  program, including its [interface](INTERFACE.md) and dependencies.
  Prove separately that the compiler described by that source preserves
  the language semantics. A faithful translation can reproduce a
  mistake in the source.
- **Can we reproduce it from a reviewed bootstrap?** A [zkVM](PROVING.md)
  could prove that running one compiler on the next version's source
  with declared inputs produces those bytes. Each stage could verify
  the previous receipt to establish the chain back to the bootstrap.
  A faulty compiler can have impeccable ancestry.

We could check a translation without a zkVM or a history of earlier
builds. We would still rely on the specification, the proof checker,
and the link between the execution model and the machine running the
program. The [current proofs](AUDIT.md) cover only parts of that path.

We can already catch the swapped loads. The next experiment could
replace one load with an expression. **Can we check the translation
of that subtree while leaving the rest of the program alone?**

[reia]: https://github.com/tarcieri/reia/blob/77b8b5603ae5d89a0d8fc0b3e179ef052260b5bf/src/compiler/reia_syntax.erl#L11-L31
[bindings]: https://github.com/tarcieri/reia/blob/77b8b5603ae5d89a0d8fc0b3e179ef052260b5bf/src/compiler/reia_bindings.erl#L90-L122
[otp]: https://www.erlang.org/doc/apps/syntax_tools/erl_syntax_lib.html#mapfold_subtrees/3
[core]: https://www.erlang.org/doc/apps/compiler/cerl_trees.html#mapfold/4
[ghc]: https://downloads.haskell.org/ghc/8.2-latest/docs/html/libraries/ghc-8.2.2/src/StgCse.html
[ppx]: https://ocaml-ppx.github.io/ppxlib/ppxlib/ast-traversal.html
[thompson]: https://doi.org/10.1145/358198.358210
[ddc]: https://dwheeler.com/trusting-trust/
