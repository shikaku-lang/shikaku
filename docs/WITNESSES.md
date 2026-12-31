# Future work on non-Boolean outputs

**Every Shikaku program is a predicate. Every non-Boolean output is a witness.**

A *predicate* asks a yes/no question. Hold some inputs fixed and
leave one blank. A *witness* is a value we can put in the blank
that makes the answer yes.

## How could a predicate return a value?

Shikaku v0.2 checks supplied inputs and returns a Boolean. It has
no issuer, mode checker, or output instructions. Suppose the compiler
could also derive a procedure that fills in a missing input. We could
check its result by putting that value back into the original predicate
with the caller's inputs unchanged.

The choice of the missing input is part of the problem. In the
[credential sketch](MODES.md), the *body* records the terms of a
credential and the *tag* authenticates them. An issuer starts with
the body and needs bytes to send. A verifier starts with those bytes
and needs to recover the body.

## Issue a credential for a reader

Suppose Alice wants a credential for **read access before tick 100**.
The issuer produces bytes. The verifier accepts them for a read at
tick 99. Did the issuer get it right?

Try dropping the deadline. The read at tick 99 still works. To catch
the mistake we need a stronger test. Given the same trusted facts, the
verifier must recover **exactly the body Alice requested**, including
both restrictions in order. Checking a single successful use misses
the extra authority the issuer gave away.

A *mode* specifies which arguments the caller supplies and which
the procedure must find on success. Here are the three ways we
propose to use that one rule.

| Procedure | Caller supplies, besides the key and facts | Procedure must find |
| --- | --- | --- |
| Issue | Requested body | Bytes encoding that body with a valid tag |
| Verify and decode | Credential bytes | The authenticated body satisfying the request |
| Check | Body and bytes | Nothing. Decide whether they agree and satisfy the rule. |

The host authorizes issuance separately. No procedure may invent
a trusted fact, choose a different key, or weaken a requested caveat.
Verification at tick 100 needs a fresh decision.

Start with [a grant](#how-long-must-a-grant-last),
find [a use added by a change](#did-the-new-grant-add-a-use),
[leave the bytecode blank](#can-we-leave-the-bytecode-blank),
try [a compiler in Lean](#can-a-checker-produce-a-compiler),
[choose a grant in two passes](#can-we-choose-in-two-passes), run the
[SAT experiment](#can-sat-find-a-program), or jump to the
[research survey](#how-to-find-a-witness). The
[VM possibilities](#could-the-vm-return-a-witness) are experiments
to consider after the Lean work, outside the soft freeze.

## What a builder owes the caller

Write `P(x, w)` for the rule, `x` for everything the caller fixes, and
`w` for the designated output. A builder may return `w` only if checking
`P(x, w)` with those same inputs succeeds and yields `true`. It can
run the checker on the result or rely on a proof connecting the two
procedures. An untrusted producer still needs an independent check.

For the [issuer](MODES.md#what-a-proof-would-have-to-establish), with
the specified key relationship, snapshot, and sufficient budgets, the
success condition becomes

```text
issue(key, facts, requested) = ok(bytes)
    implies verify(key, facts, bytes) = ok(requested)
```

This implication is **soundness**. Every witness the builder returns
must satisfy the rule. A builder that always fails satisfies the
implication too. Try [a search that misses a winner](#can-the-scan-miss-a-winner).

- **Existence:** Which requests have a solution?
- **Completeness:** Whenever a solution exists in the stated domain,
  does the procedure find one? A complete enumeration makes a stronger
  promise still. It must include every solution.
- **Choice:** Are several answers acceptable? Distinguish a unique
  encoding from a [minimal or least answer](LEAST_AUTHORITY.md#minimal-and-least).
- **Resources:** Bound the size of a witness, the work to find one,
  and the work to check one separately. Even a finite search can be
  impractical when checking one answer is cheap.

A false check rejects **one candidate**. An exhaustive search with no
matches can rule out **all candidates** in its domain. An unsupported
mode, a timeout, or a failed admission establishes neither. Preserve
these distinctions even when the host withholds the same reply.

## From one witness to a program

A grant starts at tick 10. A lifetime of 30 ticks covers tick 39.
Ask again at tick 40 and that answer fails. What could we have built
ahead of time that would answer **both** requests?

With all inputs supplied, evaluating `P(x, w)` checks one assignment.
Leave `w` open and we have a satisfiability problem. For a fixed request
`x`, does any `w` make the predicate true? When the unknowns have a
finite bit representation, we can encode that question as Boolean
satisfiability (SAT). The ordinary VM just checks the supplied values.

Now leave **the program** open. Find one procedure that works for
every feasible request. We choose the procedure before learning `x`.
In Lean, let `X` be the admitted requests and `W` the candidate values.
Suppose we can always produce a candidate, even when none will pass.
Pair the executable function `g` with a proof that it finds a witness
whenever one exists. In a proposition, Lean reads the Boolean `P x w`
as `P x w = true`.

```lean
variable {X W : Type}

def Builder (P : X → W → Bool) :=
  {g : X → W // ∀ x, (∃ w, P x w) → P x (g x)}
```

With that proof, a single Boolean check can decide satisfiability.
If the candidate passes, it exhibits a witness. Conversely, if any
witness exists, the proof guarantees that the candidate passes.
Run both blocks together with `lake env lean --stdin` from `lean/`.

```lean
example (P : X → W → Bool) (b : Builder P) (x : X) :
    P x (b.val x) ↔ ∃ w, P x w :=
  ⟨fun h => ⟨b.val x, h⟩, b.property x⟩
```

Here `b.val` is the program and `b.property` is its proof. Only return
the candidate when the check succeeds. The type describes what to build.
Deriving an efficient program from a particular rule is the hard part.

The same idea applies at several levels.

| Rule | Fixed inputs | Witness for one instance | Reusable procedure |
| --- | --- | --- | --- |
| [Grant coverage](#how-long-must-a-grant-last) | Start, current tick, and cap | Lifetime | Choose a lifetime |
| [Change in authority](#did-the-new-grant-add-a-use) | Start and both lifetimes | A newly allowed tick | Find the first such tick, if any |
| [Credential verification](MODES.md) | Key, trusted facts, and requested body | Credential bytes | Issue a credential |
| [Ledger transition](#state-transitions) | Prior state and consensus rules | Valid block | Construct a block |
| [Instruction selection](#can-a-checker-produce-a-compiler) | Typed expression and continuation | Instruction list | Compile an expression |

For the last row, the instructions must work for every admitted input
to the policy. The compiler in turn must work for every expression in
its domain. These are two different promises.

### Evaluating a language feature

**Prefer rules that admit constructive solutions.** Ask whether the
compiler can use the structure of the rule to derive a direct procedure.
When comparing two ways to express a feature, try these questions.

1. **What may we leave open?** The grant issuer may choose a lifetime.
   The host fixes the clock. Choosing a convenient time would answer
   a different question.
2. **What happens when we add another requirement?** At tick 39 with
   a cap of 32, the possible lifetimes are 30 through 32. Suppose the
   issuer also requires at least 31 ticks. Choosing 30 first and then
   checking the new requirement misses both remaining solutions.
   Keeping the interval until both bounds are known lets us choose 31.
3. **What work remains per request?** Distinguish the cost of deriving
   a procedure in Lean, running it on fresh facts, and checking its
   answer. A finite search can still be too expensive to repeat.
4. **Can we combine two grants?** Given any two viable grants, can the
   issuer construct [a viable grant that permits no more than either](LEAST_AUTHORITY.md#can-we-combine-two-grants)?
   What if the caveats exceed a limit?
   Try [deriving the operation from a role policy](LEAST_AUTHORITY.md#can-lean-derive-the-combining-operation).

This is a design preference. A feature can earn its place solely as a
check. State which [modes](MODES.md) are useful, which need search, and
which must stay under host control. A missing construction strategy
says nothing about whether the predicate is satisfiable.

## How long must a grant last?

The [grant](../examples/grant.shk) starts at tick 10. It must cover
tick 39. Suppose the issuer lets us choose the lifetime, up to 32 ticks.
The existing [four-instruction check](../lean/Shikaku/Grant.lean)
takes the start, lifetime, and current tick. The cap is an extra
requirement on the issuer's choice.

First check `start <= now`. Otherwise no lifetime can work. The age
is `now - start` ticks, and the end is exclusive. To include the
current tick, the lifetime must exceed the age by at least one.

```text
age = 39 - 10 = 29
30 <= lifetime <= 32
```

All three lifetimes pass. If we ask for the shortest, choose 30.
At tick 42 we would need at least 33 ticks, so there is no solution.
At tick 9 the first check already failed.

Even a correct answer can disclose information. A builder that chooses
30 or 31 according to a private flag could reveal that flag to the
recipient. Limit what the builder can see and check what the caller
can learn, as in the [reply history example](LEAN.md#from-an-answer-to-a-reply).

This gives a direct constructor. After the start check, reject if
`age >= cap`. Otherwise return `age + 1`. Checking the cap first
makes the addition safe even for a machine word. With `age = u64::MAX`
no representable lifetime works. Compare the existing
[interval proof](../lean/Shikaku/Time.lean) and the different role
of [private proof witnesses](PROVING.md#two-witnesses-for-a-grant)
when a verifier already knows which grant to check.

With the start fixed, [prove in Lean](LEAST_AUTHORITY.md#when-the-shortest-grant-really-is-least)
that the shortest lifetime also gives the least authority.

### Why was there no solution?

At tick 42, which requirements conflict? With the start fixed at 10,
covering tick 42 requires at least 33 ticks. The cap allows at most
32. If the issuer also required a lifetime of at least 31, dropping
that requirement would change nothing. The first two requirements
alone explain the failure.

This is a *minimal unsatisfiable core*. Remove either member of that
pair and the remaining requirement can be met. Another conflict
could exist elsewhere, and a minimal core needn't be the smallest.
Torlak, Chang, and Jackson's [work on Alloy][mincore] traces conflicts
back from SAT clauses to source constraints. For Shikaku we would want
to name the request and the issuer's cap in the diagnostic, and
separately [check the refutation](SAT.md).

## Did the new grant add a use?

Keep the start at 10 and change the lifetime from 30 to 31. Both
grants pass at tick 39. An issuer reviewing the change wants to know
whether the new grant ever allows a use the old one denied.

This time **the clock reading is the witness**. During issuance the
host had to [supply the clock](INFLUENCES.md#what-if-we-leave-an-input-open).
During analysis we can ask for a hypothetical reading, then replay
it against both grants.

The [authority order](LEAST_AUTHORITY.md#minimal-and-least) gives us
the query. `NoMore allows new old` says that every use allowed by the
new grant was already allowed by the old one. To refute it, find one
use `x` with `allows new x` and `¬ allows old x`. Use the **same**
request and facts twice. If we gave one check tick 39 and the other
tick 40, we could report a change even for a grant compared to itself.
Proving the implication for one pair settles that comparison. A least
grant must also be viable and below every viable alternative.

### Which tick should we try?

For these grants the new window is `10 <= t < 41`. Within that window
the old check can fail only at or after 40. That leaves exactly tick
40. In general, for start `s` and lifetimes `a` (old) and `b` (new),
the added ticks satisfy `s + a <= t < s + b`. Try the lower endpoint.

There is a catch. Start at `u64::MAX` and extend the lifetime from
one tick to two. On the natural numbers the first extra tick is
`2^64`. No clock reading in the same 64-bit epoch can witness it.
Truncating to zero would give a tick *before* the start.

Here is a complete Lean experiment. Run the block with
`lake env lean -DwarningAsError=true --stdin` from `lean/`.

```lean
import Shikaku.Time

open Shikaku
set_option autoImplicit false

/-- A use added by the change. Replay both windows at the same tick. -/
def added (start oldLife newLife t : UInt64) : Prop :=
  validAt64 start newLife t = true ∧ validAt64 start oldLife t = false

/-- The first possible difference is the old exclusive endpoint.
Compute it in Nat and convert only when it fits the clock. -/
def firstAdded (start oldLife newLife : UInt64) : Option UInt64 :=
  let stop := start.toNat + oldLife.toNat
  if h : oldLife.toNat < newLife.toNat ∧ stop < 2^64 then
    some (UInt64.ofNatLT stop h.2)
  else none

/-- For start s, compare old lifetime a with new lifetime b. -/
theorem firstAdded_spec (s a b : UInt64) :
    match firstAdded s a b with
    | some t => added s a b t ∧ ∀ u, added s a b u → t ≤ u
    | none => ¬ ∃ u, added s a b u := by
  -- The interval theorem turns replay into inequalities on natural
  -- numbers. An added tick must be at least the old endpoint.
  have interval (t : UInt64) : added s a b t ↔
      s.toNat + a.toNat ≤ t.toNat ∧ t.toNat < s.toNat + b.toNat := by
    simp only [added, validAt64_eq, ← Bool.not_eq_true, validAt_iff]
    omega

  -- The endpoint witnesses the difference exactly when it fits and
  -- precedes the new endpoint. Otherwise no clock reading can work.
  by_cases h : a.toNat < b.toNat ∧ s.toNat + a.toNat < 2^64
  · simp only [firstAdded, dite_eq_left h, interval, UInt64.toNat_ofNatLT,
      UInt64.le_iff_toNat_le]
    exact ⟨by omega, fun _ hu => hu.1⟩
  · simp only [firstAdded, dite_eq_right h, interval]
    rintro ⟨t, lo, hi⟩
    have := t.toNat_lt
    omega

-- Both grants pass at 39. Only the new one passes at 40.
#guard firstAdded 10 30 31 == some 40
#guard firstAdded 10 30 30 == none

-- Extending by two ticks adds 40 and 41. Return the first.
#guard firstAdded 10 30 32 == some 40

-- Even the first extra tick would need 65 bits.
#guard firstAdded (UInt64.ofNat (2^64 - 1)) 1 2 == none
```

The proof uses [`validAt64_eq` and `validAt_iff`](../lean/Shikaku/Time.lean).
The first connects the machine calculation to the age test. The
second turns that test into the interval we used to derive the
constructor. `none` rules out an added use at any representable tick
for these two windows. It says nothing about other ways a policy
might change.

### Can we replay a solver's answer?

For [the full status policy](../examples/status.shk), a tick alone
would be a poor bug report. The certificate might already have
expired, or the grant might be revoked. We need a complete, admissible
snapshot on which the new check succeeds and the old check returns
false. A missing input or an exhausted budget is an error.

[Cedar's implication check][cedar-implies] asks this question about two
policy sets. Put the new set on the left and the old one on the right.
The [Lean verifier][cedar-verifier] compiles both against one symbolic
environment and collects constraints from both. The environment
stands for a family of possible requests and entity stores. To claim
the implication for the whole schema, cover every relevant family.

The verifier asks a solver to find an assignment that violates the
implication. *Satisfiability modulo theories* (SMT) lets us express
constraints directly over values such as strings and sets. Can we
turn a satisfying assignment, called a *model*, into a real input?

Emina Torlak's [*SymCert: Verifying SMT-Based Policy Analyses*][symcert]
starts with a simpler question. Does a policy deny every request?
The model in figure 1 lets Alice take Lean 101. It also makes the
category `All` its **own ancestor**. Cedar requires an acyclic
hierarchy. Dumping the model would give the user an invalid example.

The key is the *footprint*, the entity references the policies can
observe through their expressions. SymCert enforces hierarchy constraints
on that finite footprint. Its extractor keeps the ancestor sets of
entities in the footprint and clears the others. Lean 101 still has
`All` as an ancestor, and `All` loses its self-reference. The extractor
also includes the entities needed to resolve references in the resulting
store. Theorems 5 and 6 in section IV.C show that well-formed inputs
satisfy the constraints and that extraction preserves the policy results.
Repair is safe here because the question depends only on those results.
An issuer must still preserve every fact fixed by the host.

### What would we prove once?

Suppose we build a symbolic evaluator for Shikaku in Lean. For the
change from 30 to 31 ticks it might simplify the query to `t == 40`.
How would we justify that simplification for every choice of `t`?
SymCert (section IV.B, theorems 1 to 3) splits the proof in two.

1. **Interpretability.** Choose a value for `t`. Substituting it into
   the compiled result gives the same result as compiling with that
   value supplied up front.
2. **Reducibility.** With concrete inputs, symbolic compilation produces
   a literal answer that agrees with ordinary evaluation, including
   errors. This property also appears in [Leanette, theorem 3][leanette].

Apply the first law, then the second. We can now compare the simplified
test directly with the two original decisions. SymCert proves these
laws for the functions that build symbolic terms and reuses them
throughout the compiler. The [final Lean proof][cedar-compiler] takes
four lines. Tables I and II give a sense of the investment. After
21,747 lines of shared proofs, the five analyses together took 39
lines of model and 512 lines of proof. They check denial of all
requests, allowance of all requests, implication, equivalence, and
disjointness.

Section IV.D assumes a correct solver. Under that assumption, a
successful denies-all proof rules out every allowed request in the
specified domain, and a reported counterexample is a well-formed,
allowed request in that domain. The production Rust port undergoes
differential testing against Lean (section V.B).

For a Shikaku analysis backed by SAT we could check evidence separately
for each answer.

- **A use was added.** Decode a candidate, check that it belongs to
  the promised domain, and replay both original decisions. This checks
  one witness even if the search missed others.
- **No use was added.** Show that every admitted difference would
  satisfy the encoding, then [check an LRAT refutation](SAT.md) of
  those exact clauses. A refutation for ticks up to 39 would be
  perfectly correct and miss the change at 40.

If extraction fails, the solver times out, or the proof fails to
check, the comparison remains open. We can keep all of this work
outside the VM.

## Can a checker produce a compiler?

Given a typed source expression, can we find instructions that implement
it? The instructions would be the witness. We need one program that works
for **every** admitted input. Finding code that agrees with the source
on one particular snapshot would let a single Boolean literal win.

**For every scalar expression, yes.** The [Lean compiler](../lean/Shikaku/Compiler.lean)
gives one rule for each of the 15 forms of [typed expression](../lean/Shikaku/Core.lean).
Once those rules are in place, **the entire executable instruction builder
is three lines of Lean**.

```lean
def build {t : Ty} (e : Expr t) (k : List Op) : {out // Emits e k out} := by
  cases e <;> exact ⟨_, by constructor <;> exact (build _ _).property⟩
termination_by structural e
```

Read `Emits e k out` as a relation between an expression `e`, a known
list of instructions `k` that must run afterward, and the finished list
`out`. The [subtype](https://lean-lang.org/doc/reference/latest/Basic-Types/Subtypes/)
pairs that list with a proof of the relation. Look at the first
underscore in `⟨_, ...⟩`. **That's where the program goes.**

How can a proof fill in the blank? Here is the rule for less than.

```lean
  | lt {a b : Expr .word} {k m out : List Op} :
      Emits b (.lt :: k) m → Emits a m out → Emits (.lt a b) k out
```

Suppose we want to compare word 0 with word 1 and then negate the
result. Lean splits on the expression. Only the `lt` rule matches.
Its first premise calls for code for the right child. The recursive
proof fixes `m` to `[.word 1, .lt, .not]`. That list becomes the
continuation for the left child. The second proof fixes `out` to
`[.word 0, .word 1, .lt, .not]`. We build from the right so the VM
can run from the left. Each recursive call gets a strict subtree.

Lean resolves these choices by unification **when elaborating `build`**.
At runtime the proof is erased. What remains traverses the tree and
prepends one instruction per node. There is no runtime proof search.
The rules specify each translation by hand. A test for semantic
equivalence alone would leave the construction problem open.

After [building Shikaku](LEAN.md#ask-lean), run `lake env lean --stdin`
from `lean/` and supply this example. The last line checks every tree
and continuation, including ones that fail when the VM executes them.

```lean
import Shikaku.ScalarWitness
open Shikaku Shikaku.ScalarWitness

#eval serialize (build (.lt (.word 0) (.word 1)) [.not]).val
example {t : Ty} (e : Expr t) (k : List Op) : emit e k = referenceEmit e k := build_eq e k
```

The proof separates three questions.

- **Does the code work?** `Emits.sound` checks each derivation directly
  against the Lean VM with any previous stack, continuation, and total
  facts. The compiler projects the list from the witness. Its correctness
  proof uses the derivation that came with that list.
- **Is it exactly the same code?** `Emits.unique` rules out competing
  choices. `emits_iff` says a list follows the rules exactly when it
  equals `emit e k`. Separately, [`build_eq`](../lean/Shikaku/ScalarReference.lean)
  compares that list to the previous emitter. Try [reversing the two
  operands of AND](AUDIT.md#make-the-proof-fail) to see why this matters.
- **Does it give the same file?** With the shared parser, size checks,
  and encoder, `source_eq` proves agreement on bytes and errors for
  every input string. By `driver_agrees`, every scalar success gives
  the same bytes through the [compiler driver](../lean/Shikaku/ByteFrontend.lean).
  Both byte formats also use `build` through `emit` for scalar fragments.
  [`lower_correct`](../lean/Shikaku/ByteLower.lean) brings the other
  instructions back to the same rules. Once we resolve byte operations
  against an admitted snapshot, the resulting list is exactly what
  `emit` produces for the specialized tree. The [driver proofs](../lean/Shikaku/ByteCorrect.lean)
  cover both decisions and errors. Parsing and the Rust interpreter
  remain separate questions.

### Can we leave the bytecode blank?

Suppose we have lost the source of [the grant](../examples/grant.shk).
We still know what the three inputs mean and which requests should
pass. **Can we recover the program from its behavior?**

In [WebSynth](INFLUENCES.md#emina-torlak-and-solver-aided-languages),
an interpreter checks a path through a document. Leave the path open
and ask which path retrieves the desired value. In our Lean experiment
we leave the instruction bytes open. Keep the interpreter, supply the
inputs, and ask which programs produce the specified decisions.

Here is the entire grant specification. The host fixes the start at
`word:0`, the lifetime at `word:1`, and the current tick at `word:2`.
The sum is a natural number, even if it needs 65 bits.

```lean
def grant (f : Facts) : Bool :=
  decide (f.words 0 ≤ f.words 2 ∧ f.words 2 < f.words 0 + f.words 1)
```

Give the program a budget of four instructions. At tick 39 the
constant `true` works. Change one word at a time and it quickly fails.
As a control, run the same search for [quota](../examples/quota.shk).
Read the three words as bytes used, requested, and available in total.
The first two must sum to at most the third.

| Three words | Grant | Quota | What changed from the first row? |
| --- | --- | --- | --- |
| 10, 30, 39 | Allow | Deny | The age is 29. The sum is 40. |
| 9, 30, 39 | Deny | Allow | Start one tick earlier, or use one fewer byte. |
| 10, 29, 39 | Deny | Allow | Shorten the lifetime, or request one fewer byte. |
| 10, 30, 40 | Deny | Allow | Reach the exclusive end, or raise the limit to the sum. |
| 10, 30, 10 | Allow | Deny | Ask at the start, or lower the limit. |
| 10, 30, 41 | Deny | Allow | Go past the end, or leave one byte spare. |

#### One symbolic program for six requests

In [SymbolicGrant.lean](../lean/SymbolicGrant.lean) the header is
fixed. The body is one unknown 64-bit value. Four short instructions
fit in it. Each occupies two bytes, an opcode followed by an operand.
At every position we try the same 21 choices. These are the short
instructions with operands 0 through 2 after excluding loads from
the absent flag and identifier tables. The search has no prescribed
load order or final comparison.

For each request, try a step of the [ordinary VM](../lean/Shikaku/Compiler.lean)
with each possible instruction. If a step fails, discard that branch.
If it succeeds, keep the condition that the corresponding 16 bits
encode that instruction and continue with the resulting stack. At
the end require exactly one flag with the specified value. This
builds a Boolean formula describing which bodies work for the request.

**Use the same 64 bits in all six formulas.** With six independent
bodies the solver could pick a different program for each request.
We ask Lean's SAT-backed `bv_decide` for a counterexample to the claim
that no single body works. The model supplies eight bytes. Decoded in
order they are `word:0`, `word:1`, `word:2`, and `within`.

#### How do we check the solver's answer?

The solver found a candidate in a restricted alphabet. Could a wide
literal work too? Is there a shorter program? Could the candidate
fail somewhere we didn't look?

The [independent proof](../lean/CheckSynthesis.lean) starts with any
list of scalar instructions, including arbitrary constants. The first four
rows show that changing any one of the three words can flip the
answer. If a program never reads a particular word, both executions
start with the same stack and every step preserves agreement. So it
must read all three. A word load cannot finish the program because
the result must be a single flag.

That leaves six orders for the three loads. Only `within` and the three
sum comparisons can consume three words and finish with one flag.
Lean checks this against every instruction in
[`step`](../lean/Shikaku/Compiler.lean). The proof of `restrict` is
what lets us enumerate just 24 possibilities. The ordinary interpreter
checks the remaining choices. This second search uses Lean's reduction
and unification alone.

**Four rows still leave two grant programs.** Swapping start and
lifetime keeps the same end. At tick 10 the intended grant has just
started, while the swapped one starts at 30. For quota, the first
four rows let equality stand in for `<=`. The last row separates
them. Swapping the addends still works on every input.

```lean
def inferGrant : {p : List Op // solve grant tests = [p]} := ⟨_, rfl⟩
```

Lean fills the underscore with the only survivor. Requiring a singleton
would fail for quota. `inferQuota` asks for both answers instead.
We chose the six inputs by hand. The specification computes the
expected decisions. Neither search reads a source tree or calls the
Shikaku compiler.

Lean checks the SAT result against the independently inferred program
by comparing every byte. The proof requires no assumption about the
formula generator or the solver.

**What do six examples prove?** `unique` says that with budget four,
*any scalar byte string* that matches the six grant decisions must
equal the inferred bytes. `minimum` rules out fewer than four
instructions or fewer than 12 bytes, even with a larger budget.
Separately, `replay` proves the inferred program implements the
interval on **all** inputs. `finite` also covers short tables and
insufficient budgets. For quota, `quota_iff` accounts for exactly
two decoded instruction lists, and `quota_runs` proves both correct.
CI checks the exported proofs with [Nanoda](AUDIT.md#a-second-implementation).
These claims concern the Lean models. A different instruction set,
budget, or specification would need its own argument.

From `lean/`, after `lake build`, synthesize first and then ask the
ordinary compiler for an independent comparison.

```sh
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/CheckSynthesis.olean CheckSynthesis.lean
lake env lean -DwarningAsError=true --run SymbolicGrant.lean
lake env lean --run Main.lean inspect .lake/grant-synth.shkc
lake env lean --run Main.lean compile ../examples/grant.shk ../grant.shkc
cmp .lake/grant-synth.shkc ../grant.shkc
```

### What would an optimizer choose?

Exact agreement with the previous emitter leaves no room for a cheaper translation.
Give the relation two proved alternatives for `!(a <= b)` on words.

| Translation | Operations in execution order | Instructions |
| --- | --- | ---: |
| Direct | Load `a`, load `b`, compare with `<=`, negate | 4 |
| Reversed | Load `b`, load `a`, compare with `<` | 3 |

Both read the same slots and need a peak of two stack entries. The
second saves one instruction. We can
[discover the rewrite offline](#can-we-discover-optimizations-offline)
and prove it for every pair of word slots.

A tempting rewrite of `x == x` to `true` shows why equivalence on total
facts is insufficient. If `x` reads `word:7`, the original expression
needs eight words. The constant needs none. A short table that
used to produce `MissingInput` could now pass. Preserve the
[admission requirements](../lean/Shikaku/Preparation.lean), width
checks, [byte contracts](GRAMMAR.md#byte-contracts), and
[interface](INTERFACE.md). Validate the new costs independently and
say which budgets the comparison assumes.

### Can an instruction be a witness?

On RV32IMAC, consider a saturating subtraction that wraps to `z`.
We need the sign bit of `(y ^ x) & (x ^ z)`. A witness can specify
which register to update and which bitwise operation to apply at
each step. The [three compressed instructions](../tests/solvers/sat-window/)
use six bytes. The checker can test the sign bit on all eight input
sign triples without trusting the search that found those updates.

The [Boolean table](SUPEROPTIMIZATION.md#a-search-we-can-do-once)
answers this query for mask `0x42` and the addition query for `0x18`.
Each answer minimizes register updates. For the whole subtraction,
the caller's disclosure policy also matters. With public operands the
24-byte function wins for size. The 26-byte original uses one fewer
instruction. If either operand is secret, neither branch is eligible
and the 30-byte fixed sequence wins.

#### What if the next instruction reads a flag?

Suppose two stages of a fixed-point calculation discard 15 and then
8 fractional bits. Can we replace both shifts with one instruction?

```rust
#[superoptimize(size)]
fn rescale(product: i32) -> i32 {
    (product >> 15) >> 8
}
```

In [`replaces(a, b, c)`](../superoptimize/pi32v2/asr.shk), fix the two original
instructions `a` and `b`. Leave `c` blank. The [attribute](../rust/superoptimize/)
fixes the input and output registers and tries the 32 possible shift
fields on pi32v2. The checker accepts a shift by 23. It never sees
the product.

What counts as equivalent depends on what the caller can observe.
Try shifts by 31 and 1 instead. The first shift fills the register
with copies of the sign bit. The second leaves that value alone.
Can we delete it? A Rust function returning the word can. A machine
instruction that branches on carry can distinguish the two sequences.
The [counterexample](../lean/superoptimize/pi32v2/Shift.lean) uses
`0x4000_0000`, where the last two bits shifted out differ.

Why can we call this a minimum? The [proof](../lean/superoptimize/pi32v2/Shift.lean)
has two parts. First, the accepted instruction produces the same
registers and flags for every starting state. Second, a cheaper sequence
of these shifts would have to be empty. Start with a zero input and
the zero flag clear. Shifting sets the flag. Doing nothing leaves it
clear. That one counterexample rules out every cheaper sequence in
this instruction set.

The [binary pattern](../superoptimize/pi32v2/asr-bytes.shk) poses the same question
about the raw bytes. The [comparison](../tests/superoptimize/vm.rs)
checks all 32 x 32 x 32 counts with a fixed register chain.

Can a cheaper candidate reveal more? The original x86-64 implementation
of [saturating magnitude](../tests/superoptimize/probes/) branches on
the input in the measured build. If that input is secret, the
[selection rule](../superoptimize/policy.shk) must exclude the
branch before it compares costs. If the caller declares the input
public, either implementation can compete. The cheaper alternative
still wins here. The [independent check](../tests/superoptimize/binsec/)
asks whether the compiled code respects the assumed trace.

### How should we order witnesses?

**A witness establishes viability. An ordering tells us which witnesses
we prefer.** Fix the request and the trusted inputs. Specify which
answers are viable, then define what it means for one viable answer
to be at least as good as another.

| Problem | Viable witness | How to compare two witnesses |
| --- | --- | --- |
| Instruction selection under `Emits` | Instructions derived for this tree and continuation | The rules already fix one list |
| Superoptimization | A program preserving the specified behavior and input requirements | Compare costs under a stated resource model |
| [Least authority](LEAST_AUTHORITY.md#how-to-refute-a-claim-of-least-authority) | A grant the issuer may issue that satisfies the whole request | Compare the uses the verifier permits across requests and future facts |

Minimizing over `Emits` alone cannot improve the program. For a
superoptimizer, start with the emitted list as a known solution and
an upper bound on instruction count. Search a **separate** relation
that admits other equivalent translations. A checked three-instruction
replacement improves on four even if we never prove that two are
impossible. If stack depth matters too, specify how to handle a
shorter program that needs a deeper stack.

### Can the ordering be a predicate?

**Keep the request fixed. Change just the second predicate.** Alice
wants to read an object. Reader can also view metadata and list
objects. Auditor can also view metadata and history. Either standard
role costs one credit. A custom ReadOnly role costs two. Assume
these four operations exhaust the possible uses and no other facts
can change what a role permits.

The [Lean experiment](../lean/CheckPreferred.lean) uses two ordinary
Shikaku predicates per selection. The first asks whether the candidate
grants every requested permission. The second asks whether candidate
`x` is at least as good as rival `y`. Try two policies for that question.

- **Least authority.** Does `y` grant every permission that `x` grants?
- **Lowest fee.** Does `x` cost at most as much as `y`?

| Request | Least authority | Lowest fee |
| --- | --- | --- |
| Read | ReadOnly | Reader |
| Read and view metadata | No least grant | Reader |
| View history | Auditor | Auditor |
| List objects and view history | Infeasible | Infeasible |

The metadata row is the interesting one. Reader and Auditor are
incomparable by authority and tied on price. Reversing the catalog
selects Auditor for price. It still cannot produce a least grant by
authority. Choosing price is a separate policy decision. An issuer
that promises least authority cannot switch to price on failure.

Let `P(x)` be the first predicate and `R(x, y)` the second. A least
witness satisfies

```text
P(x) ∧ ∀ y, P(y) → R(x, y)
```

The reference selector `choose` tries each candidate against every
viable alternative, including itself. It takes the first that passes.
If none passes, it distinguishes an empty viable set (`infeasible`)
from a nonempty one with no winner (`noLeast`). This works for any
Boolean comparison. To interpret the result over the whole witness
type, we require **coverage**. Every viable witness must occur in the
catalog. Duplicates and ineligible entries are harmless.

### Can we choose in two passes?

**Keep one candidate. Then check it against everyone.** For read
and metadata, skip ReadOnly. Reader comes before Auditor. On price,
Reader stays because it costs no more. On authority, Reader cannot
stay because Auditor lacks the permission to list objects. Auditor
survives the scan, but the final check against Reader fails because
Reader lacks history access. Issuing the survivor without checking
would turn `noLeast` into a grant.

In the [Lean experiment](../lean/CheckPreferred.lean), `ok` evaluates
the viability predicate `P` and `le` evaluates the comparison `R`.
Start with no candidate (`c = none`). Skip ineligible entries and
take the first viable one. Keep the current candidate `x` whenever
it ranks at least as well as the challenger `y`, including on a tie.

```lean
def step (ok : W → Bool) (le : W → W → Bool) (c : Option W) (y : W) : Option W :=
  if ok y then
    match c with
    | none => some y
    | some x => if le x y then some x else some y
  else c
```

Why can we discard one of them? If `le x y` returns false,
`y` refutes `x`. If it returns true and `y` would win, then for each
viable `z` we have `R(x, y)` and `R(y, z)`. **Transitivity** gives
`R(x, z)`, so `x` also wins and comes first. This argument only uses
transitivity on viable entries. It needs neither a total order nor
a way to construct a new grant from two existing grants.

`linear` folds that rule over the catalog, then calls `wins` on the
survivor. A failed check at this point still leaves evidence that
someone was viable.

```lean
def linear (xs : List W) (ok : W → Bool) (le : W → W → Bool) : Answer W :=
  match xs.foldl (step ok le) none with
  | none => .infeasible
  | some x => if wins xs ok le x then .chosen x else .noLeast
```

For `n` catalog entries, let `m` count viable occurrences. Trying
every pair can take up to `m * m` calls to `R`. The first pass needs
one comparison per viable entry after the first. The second pass
compares the survivor with at most `m` entries, including itself.
That gives at most `(m - 1) + m = 2 * m - 1` comparisons when `m > 0`,
and zero otherwise. Testing viability once per entry in each pass
and once for the survivor costs at most `2 * n + 1` calls to `P`.
This is linear in `n` for fixed-cost predicates. Proving transitivity
is separate work.

For the three roles, `preorder` checks reflexivity and transitivity
for both policies. Lean uses the [inferred witness technique](LEAST_AUTHORITY.md#who-writes-the-table)
to specialize all eight answers, including both failures. The emitted
function selects an answer by request and criterion. No catalog scan
or new instruction reaches the VM.

From `lean/`, check the proofs and inspect the compiler trace for
`Preferred.build`.

```sh
lake build
lake env lean -DwarningAsError=true CheckPreferred.lean
```

### Can the scan miss a winner?

**We can check every grant we issue and still miss the only winner.**
Ask for a plain read. Keep all three roles, but try the `broken`
comparison in the [Lean experiment](../lean/CheckPreferred.lean).

Reader ranks at least as well as Auditor, and Auditor ranks at least
as well as ReadOnly. Yet Reader and ReadOnly are incomparable. Lean
checks that this violates transitivity and that Auditor ranks at least
as well as every viable role.

| Catalog order | Candidate after each entry | Final check |
| --- | --- | --- |
| Reader, Auditor, ReadOnly | Reader, Reader, ReadOnly | ReadOnly fails against Reader. Return `noLeast`. |
| ReadOnly, Auditor, Reader | ReadOnly, Auditor, Auditor | Auditor passes. Return `chosen Auditor`. |

The same winner exists in both orders. The first scan missed it.
Read the proof of `linear_complete` one case at a time. Both catalogs
cover every viable role, so two cases work for any comparison.

- **Soundness** (`linear_sound`). If the result is `chosen x`, then
  `x` is viable and ranks at least as well as every viable witness.
  The final check establishes this for any comparison, even `broken`.
- **Infeasibility** (`linear_infeasible_iff`). The result is
  `infeasible` exactly when no witness is viable. After the first
  viable entry the scan can replace its candidate but never lose it.

Only the `noLeast` case uses transitivity. A failed final check
refutes the survivor. To rule out **every** winner we need
**completeness**. If a least witness exists, the scan must find one.
`linear_complete` proves this when the comparison is transitive on
viable witnesses. Asking for metadata excludes ReadOnly, so even
`broken` satisfies this hypothesis for that request.

Now restore the ordinary authority comparison and drop roles from
the catalog. With just Reader and Auditor, the scan reports `noLeast`
for a plain read. With only Reader, it issues Reader. Both answers
miss ReadOnly, which grants just the requested permission. Even an
exhaustive check cannot compare against a rival it never sees.

Under transitivity, `linear_eq` proves exact agreement with `choose`
on **the same catalog**, even with omissions. This also preserves the
first winner on a tie. Soundness and completeness alone allow either
one-credit role, while `issue_eq` tells us which one the issuer chose.

### When would a SAT solver help?

The size of the input matters. Scanning a list of `n` grants takes
linear work, but listing every mask over `k` permissions can take
`2^k` entries. If predicates describe that space implicitly, we can
ask whether a least witness exists without first building the list.
With finite Boolean encodings of both predicates, the question has
two quantifier blocks.

```text
∃ x, ∀ y, P(x) ∧ (P(y) → R(x, y))
```

This is **2QBF**. The 2 counts quantifier blocks. In
[2-SAT][two-sat] it limits the literals in each clause. Having two
Shikaku predicates implies neither a clause size limit nor a Horn
formula.

Adapt [Janota and Marques-Silva's Algorithm 1][two-qbf] to this
question. Each round starts with a SAT query for a viable `x` that
ranks at least as well as every rival seen so far. If one exists,
fix `x` and ask the solver for a refutation.

```text
P(y) ∧ ¬R(x, y)
```

A model supplies a new rival. Require the next candidate to rank
at least as well as that rival, even if the rival already failed as
a candidate. Verify `P(x)` and check a proof that the refutation
query is unsatisfiable to certify `x`. If the candidate query is
unsatisfiable before any rival is added, the request is infeasible.
After a refutation, the same result means viable witnesses exist but
none is least. A timeout establishes neither result. This search
can return any least witness. Matching catalog order needs a tie-break.
The same idea drives [counterexample-guided synthesis](#how-would-we-automate-the-search)
when the candidate is itself a program.

**Which permissions are unavoidable?** Suppose witnesses are permission
masks ordered by inclusion. First check that `P` is satisfiable.
For each permission bit `b`, ask whether `P(x) ∧ ¬b(x)` is satisfiable.
If it is impossible to omit `b`, include it in the result. These
forced positive bits form the positive part of the [SAT backbone][backbone]
(see section 3.2 for iterative SAT testing).
Their mask is the [intersection of all viable masks](LEAST_AUTHORITY.md#the-intersection-test).
Every viable mask contains that intersection. A least mask must
also be a subset of every viable mask, so it can contain nothing
else. A least mask exists exactly when the intersection is viable.

For read and metadata the intersection contains just those two
permissions. Neither viable role has exactly that mask. Even a
2-SAT constraint such as `list OR history` can rule out the intersection
while allowing either permission on its own.

There is a useful special case. If viability over the permission bits
is **Horn**, each clause has at most one positive literal. Read a
clause as a rule whose premises force one bit or forbid that combination.
For example, `¬history OR read` forces read whenever history is set.
Start with no bits and apply rules whose premises hold, including
rules with no premises. Every bit added is forced in all models.
If a forbidden combination appears, no model exists. Otherwise, at
the fixed point every rule holds and we have the least mask. The
[bottom-up Horn algorithm][horn] counts unmet premises and visits
each affected occurrence once, giving linear work in the formula
size. This guarantee depends on the encoding and the inclusion order.
It says nothing about minimizing fees.

### What does deterministic mean?

Fix the inputs. The rules constrain the possible answers. A procedure
chooses one. Ask three separate questions.

| Guarantee | What must agree? | Example |
| --- | --- | --- |
| Syntactic uniqueness | All witnesses are equal as values. | For one scalar tree and continuation, `Emits` fixes every instruction. |
| Semantic uniqueness | All witnesses agree on the observations we specify. | On a viable cover, [`Combines`](LEAST_AUTHORITY.md#can-two-combinations-give-different-answers) fixes every permission, even when tags differ. |
| Deterministic selection | A fixed procedure returns the same answer on the same inputs. | Always pick [Reader](LEAST_AUTHORITY.md#minimal-and-least) on a tie. Auditor could still satisfy the read and permit different uses. |

The first two are properties of a relation. The third belongs to an
implementation. If two issuers must agree byte for byte, make the
encoding and the selection rule part of the protocol.

Even issuers that compare the same requests and future facts can
disagree on permissions. Reader and Auditor are both minimal, yet
only Reader can list objects. For a least-authority protocol, fix
the same viable grants and the same `allows` predicate over those
requests and facts. Require each issuer to return a **least** grant.
Then [`Least.sameUses`](LEAST_AUTHORITY.md#minimal-and-least) gives
agreement on every use.

## Can SAT find a program?

At tick 39, a Boolean satisfiability (SAT) solver can find a lifetime
that works for **this request**. Instead, let the unknowns describe a
**program**. What formula could we run again tomorrow, without a solver?

Try a small family of formulas for the [grant](#how-long-must-a-grant-last).
Choose three eight-bit constants `a`, `b`, and `c`. Compute
`a * start + b * now + c` modulo 256. Keep the cap as a separate check.
We supply the form of the expression and the requests by hand. The
solver picks constants that satisfy the four constraints.

Run `lake env lean --stdin` from `lean/` with the following input.
**Expect a counterexample.** We deliberately claim no constants work
so that Lean's SAT-backed `bv_decide` prints a satisfying assignment.

```lean
import Std.Tactic.BVDecide

abbrev Tick := BitVec 8

def covers (s n cap w : Tick) : Prop := s ≤ n ∧ n - s < w ∧ w ≤ cap

def candidate (a b c s n : Tick) : Tick := a*s + b*n + c

example (a b c : Tick) :
    ¬ (covers 10 39 32 (candidate a b c 10 39) ∧
       covers 11 39 29 (candidate a b c 11 39) ∧
       covers 10 40 31 (candidate a b c 10 40) ∧
       covers 10 39 30 (candidate a b c 10 39)) := by
  unfold covers candidate
  bv_decide
```

With just the first request, one run returned `(0, 0, 32)`. Always
returning 32 fails the next request. With all four it returned
`(255, 1, 1)`. Why? The last three caps each leave exactly one legal
lifetime. Increasing the start by one reduces the result by one.
Increasing the current tick by one adds one. Since 255 represents -1
modulo 256, the formula simplifies to `now - start + 1`.

**The examples suggest a formula. They do not prove it.** In particular,
the eight-bit expression wraps at age 255. In [`Grant.shortest`](../lean/Shikaku/Grant.lean)
we first require `start <= now` and `now - start < cap`. Only then do
we increment the age. `shortest_spec` proves over **all natural numbers**
that failure means no solution and success gives the least one.
The guard and generalization are ours. The proof uses the original
`validAt` predicate and needs no solver result or new axiom.

### How would we automate the search?

For a fixed candidate program `g`, ask for a request `x` and witness
`w` satisfying

```text
P(x, w) AND NOT P(x, g(x))
```

A model shows exactly where the program misses an available answer.
Add that request to the examples, synthesize again, and repeat. This is
*counterexample-guided inductive synthesis* (CEGIS). With a faithful
encoding, a proof of unsatisfiability establishes that `g` works whenever
any witness exists. Conversely, if `P(x, g(x))` holds, we already have a
witness. So that one check also decides feasibility. This assumes a total
`g` on admitted inputs. For the shortest lifetime, also ask whether
some viable `w` is smaller than `g(x)`. Exhausting a grammar only rules
out programs in that grammar.

### Can we discover optimizations offline?

**Search offline. Prove the rewrite once in Lean.** When the possible
answers fit in a [small table](SUPEROPTIMIZATION.md#what-the-current-table-proves),
we can check them all. For a comparison of arbitrary words we can
instead prove one rule that works for every choice of input slots.
The [scalar builder](#can-a-checker-produce-a-compiler) still uses one
rule per expression. What would justify giving it another choice?

Try two ways to find the [shorter comparison](#what-would-an-optimizer-choose).

- **Equality saturation.** Give a tool like [`egg`][egg] two identities.
  We can express `a <= b` as `!(b < a)` and cancel a double negation.
  An *e-graph* records `!(a <= b)`, `!!(b < a)`, and `b < a` as equivalent.
  The first step costs an extra instruction. A search that insists
  on improving at every step would miss this path. Keep all three
  forms and extract the one with the fewest VM instructions.
- **Satisfiability modulo theories (SMT).** Give the solver two word
  loads and one comparison. Leave the operand order and comparison
  open. Ask for a program that agrees with the original for every
  pair of words. The [counterexample loop](#how-would-we-automate-the-search)
  above lets us start with a few pairs and add any that break a proposal.

Either search could suggest `b < a`. How do we check it once for every
policy? Let `i` and `j` be the slots holding `a` and `b`, `p` the instructions
before the match, and `k` the instructions after it. For any facts `f`
and starting stack `s`, both programs must give the same VM result and
require the same input table lengths. After [building Shikaku](LEAN.md#ask-lean),
run `lake env lean --stdin` from `lean/` with the following proof.

```lean
import Shikaku.Codegen
open Shikaku

theorem reverseComparison (i j : UInt8) (f : Facts) (s : Stack) (p k : List Op) :
    let direct := Op.word i :: .word j :: .le :: .not :: k
    let shorter := Op.word j :: .word i :: .lt :: k
    run f (p ++ direct) s = run f (p ++ shorter) s ∧
    requiredInputs (p ++ direct) = requiredInputs (p ++ shorter) := by
  constructor
  · induction p generalizing s with
    -- At the match, both sequences pass the same flag to k.
    | nil => simp [run, step, ← decide_not, Nat.not_le]
    -- An earlier step either fails on both sides or gives both the same stack.
    | cons op p ih => cases h : step f op s <;> simp [run, h, ih]

  -- Each load raises the required length to at least its index plus one.
  -- Taking the maximum in either order gives the same bound.
  · simp [requiredInputs, InputShape.record, Nat.max_comm, Nat.max_left_comm]
```

Try keeping the loads in their original order. The proof fails.
For `a = 12` and `b = 20`, the original returns false and `a < b`
returns true. Even with the correct order, the theorem leaves the
budget out. With no surrounding code and a budget of three, only
the shorter program fits.

Could we let a Rust SAT solver supply part of that proof? In the
[comparison experiment](../lean/lrat/README.md), Lean checks a six-line
certificate for one comparison step. Induction lifts that step to
every word width. We then prove that the serialized programs agree
even on short input tables when the original fits both instruction limits.
See [why we forked SMT-Rex](SAT.md) for the solver comparison, the
limits of a decision budget, and how the same search could help an issuer.

The search can be expensive, incomplete, or even buggy. If we cannot
prove a proposed rule, leave it out. For a rule we keep, use its theorem
to prove that the compiler pass applies it correctly. Ordinary compilation
then needs only to match the pattern, emit the replacement, and
[validate the resulting program](BACKENDS.md#validate-each-translation).
Neither the compiler nor the VM needs the search tool.

The authors of [Souper (section 3.2)][souper] generalized 40 optimizations
by hand, checked the generalizations with Alive, and implemented them
in the Visual C++ compiler.

### From a relation to reusable code

- [Comfusy, definition 1][comfusy] turns a choice in supported theories
  into a feasibility test and expressions that compute a witness. For
  the grant these are the guard and the incremented age.
- [Sketch][sketch] uses cooperating SAT queries to fill holes and look
  for counterexamples. [Synthesis of Loop-free Programs][loop-free]
  uses SMT to choose the order and wiring of a collection of operations.
  The constraint encoding can be quadratic in the number of components.
  The resulting straight-line program only runs the operations. Solver
  time is a separate cost.
- [Arjun][arjun] can synthesize Boolean functions of the inputs, called
  *Skolem functions*, and write them as Verilog or an AND-inverter graph.
  Such a circuit can be far larger than a short program over whole words.
- [Quantitative syntax-guided synthesis][qsygus] puts costs on grammar
  choices. Restrict the grammar to cheap operations and check actual
  stack depth separately. Two trees of the same size can have different
  peaks because the right child runs with the left result still live.

### Can we synthesize a compiler one instruction at a time?

Suppose we want to improve the code we emit for every comparison.
We could search again each time we see one. What if the witness we
asked for were a *translation rule* that works for all operands?

Van Geffen and colleagues' [JitSynth][jitsynth] uses Rosette to
synthesize a small compiler for each source instruction form.
Their Lean proof (section 3, theorem 1) shows how correct translators
compose. Distinct source registers and memory addresses map to distinct
target registers and addresses. Every source instruction expands to
the same number of target instructions so the program counters stay
in step. For Shikaku, [the comparison proof](#can-we-discover-optimizations-offline)
shows how to reuse a rule that changes instruction count. It preserves
the stack computation in any surrounding code and keeps the same
input requirements.

How much of the search can we skip? A *sketch* is a program with
holes. A [metasketch][metasketch] organizes families of sketches by
cost. Once we have a correct translation of cost `c`, the filter in
definition 2 must retain every sketch that could beat `c`. Keeping
extra sketches costs time. Losing a cheaper one can invalidate a
claim of optimality. In Bornholt, Torlak, Grossman, and Ceze's
`sobel-y` experiment (figure 8), Synapse found the optimum in 112
seconds and spent another 1,628 seconds ruling out improvements.
We could ship a checked rewrite as soon as it improves the code and
reserve [the stronger claim](PHILOSOPHY.md#let-search-do-the-hard-work)
for a search that accounts for every cheaper alternative.

## How to find a witness

Start from the typed rule, while names, types, and dependencies are
still available. The same predicate might support several procedures.
Choose a strategy for each requested [mode](MODES.md), then check that
the procedure keeps every requirement.

1. **Schedule known producers.** Mark the caller's inputs as known.
   If a primitive can produce a missing value from known arguments,
   schedule it and mark its results as known. Repeat until the output
   is available and all checks have run. In the [issuer](MODES.md#schedule-the-requirements-at-compile-time),
   computing the tag makes encoding possible. In verification, decoding
   supplies a tag to check. Reject a missing producer or a dependency
   cycle in this fragment.
2. **Propagate constraints.** Unify equal terms and narrow intervals
   before considering alternatives. The grant reduces an entire word
   of choices to two endpoints. A direct constructor can return the
   lower one. Do this once in the compiler when the rule permits it.
3. **Compare alternatives.** For a small finite set, enumerate candidates
   and minimize a stated cost. A larger compiler could save the best
   translations of each subtree. Keep alternatives when one needs
   fewer instructions but the other uses less stack.
4. **Ask a solver.** For interacting constraints, a solver could
   propose data for Lean to check with the original rule. To establish
   impossibility, justify the encoding in the other direction too.
   Every real solution must give a solution to the encoded problem.

### Prior art

- [Mercury](INFLUENCES.md#logic-programming-types-and-modes) gives a
  vocabulary for inputs, outputs, and determinism. Isabelle/HOL's
  [`code_pred`][isabelle] infers modes for inductive rules and derives
  executable equations with correctness theorems. Depth-first execution
  can still diverge. Termination and resource bounds need their own arguments.
- [Rupicola, section 2.2][rupicola] leaves a target stack program
  unknown. Applying a proof rule for addition creates two smaller
  compilation goals and determines how to join their results. This
  is the precedent for the `Emits` example above.
- [The CoCompiler][cocompiler] reimplemented four compiler passes as
  relations to translate between Lustre and C. Running backwards
  recovers a possible source. C outside the compiler's image needed
  additional normalization. Shikaku bytecode likewise cannot tell us
  whether a word originally represented a timestamp or a tick.
- [Multi-stage Relational Programming, table 1][staged] measures what
  happens when part of the work runs ahead of a query. For `proofo 3`,
  staging took 325 ms and proof synthesis took 1,097 ms. The unstaged
  query exceeded five minutes. On `replicate-unknown` the staged query
  took 288 ms against 237 ms unstaged. Measure compilation, construction,
  and checking separately before drawing conclusions for Shikaku.
- [Proof-carrying authorization](INFLUENCES.md#proof-carrying-authorization)
  lets a requester supply a derivation for the reference monitor to
  check. [A Proof-Carrying File System, section V][pcfs] separates incomplete
  proof search from checking evidence at the point of use.
  [Miniscript's planner][miniscript] works out which available assets
  a particular spending path needs and estimates its weight before
  gathering the final evidence. A plan can be useful even when another
  party still has to act. It cannot stand in for their approval.

## Tools to try in Lean

Keep the compiler in Lean. The following libraries are research leads
for separate experiments. The [main build](../lean/lakefile.toml)
continues to use Lean's standard library.

- **[Aesop][aesop]** searches for proofs using configurable rules.
  Goals can share unknowns. In `Emits`, solving one premise fixes
  the continuation for the other. Try a dedicated rule set when
  ordinary constructor application stops being enough.
- **[Palamedes][palamedes]** uses [Aesop proof search][pal-search] to
  synthesize a generator for a predicate `P`. We found no SAT call in
  that synthesis path. A generator's *support* is the set of values it
  can produce. Use `cgenerator_search` to retain a `CorrectGen P`,
  which pairs the generator with a proof that its support equals `P`.
  This says nothing about the chance of seeing a particular sample
  within a fixed budget. The [paper, section 6][pal-paper] reports
  successful synthesis on 30 of 32 main benchmarks. It found generators
  for 80% in under three seconds. Sampling them is a separate cost.
- **[Specimen][specimen]** derives random generators, deterministic
  enumerators, and partial checkers from inductive relations. Its
  [Cedar example][cedar] generates an environment and a well-typed
  authorization policy together. Try it for testing mode schedules
  and generating valid compiler inputs. A fuel-limited checker can
  run out of fuel. Generated tests leave the general theorem open.
- **`bv_decide`** can suggest a candidate as above. Proving the
  eight-bit minimum directly with it on Lean 4.37.1 introduced a
  `_native.bv_decide` axiom outside the project's allowlist. For
  refutations, [LRAT-Catcher][lrat] offers kernel checking. A certificate
  about a Boolean formula still needs a proof connecting that formula
  to the intended policy.
- **[LeanCSP][leancsp]** models constraint satisfaction problems.
  Its [assignment checker][sat] uses Lean's kernel to check a proposed
  solution. Its [pseudo-Boolean refutation path][unsat] uses a native
  evaluation axiom. Check the assumptions of each path against the
  [axiom audit](AUDIT.md#a-second-implementation) before using a result.

### What a small experiment established

A standalone experiment used [Palamedes at `c2012b84`][palamedes] on
Lean 4.31.0 with Shikaku's [scalar definitions at `1a5a77de`][scalar].
It was run separately from the repository's [pinned toolchain](../lean/lean-toolchain).
The `Emits` example above also runs on the pinned toolchain without
Palamedes.

- **One solution.** For a load, literal, and comparison, the rules
  fixed the intermediate instruction list. Palamedes eliminated that
  unknown and produced a generator returning the finished list directly.
- **Two solutions.** Given both translations of `!(a <= b)`, the
  sampler could draw either. A separate Lean interpreter collected
  both, proved the list contained exactly the permitted solutions,
  and selected the three-instruction program even with the longer
  one listed first. Lean checked both translations on total facts,
  any incoming stack, and any continuation.
- **An interval.** After the start check, Palamedes took the derived
  bounds on the lifetime. The interpreter returned `[30, 31, 32]` at
  tick 39 and `[]` at tick 42. We separately wrote a direct constructor
  and proved it returns the minimum whenever a solution exists. With
  a cap of `u64::MAX` it still returned 30 at tick 39.

The interpreter handled returns, binary choices, and guards. It reported
unsupported generators separately from an empty solution list. The
experiment supplied the arithmetic reduction and the rewrite rule by
hand. It did not derive an issuer or a general compiler from Shikaku
source, encode the instructions, or verify the Rust implementation.

## Could the VM return a witness?

**Smart compiler, deliberately simple VM.** Keep the compiler in Lean.
The first target for a generated builder is an ordinary Lean function.
There are two places where a hard search might arise.

- **While compiling the rule.** Lean can look for a schedule, rewrite
  constraints, or prove that a direct formula works for every request.
  The formula can use facts that will only arrive at runtime.
- **After a request arrives.** Some choices depend on the actual data
  and still need search. Lean could call the [Rust SAT library](SAT.md)
  to propose a candidate. Give the Rust VM the finished candidate and
  the ordinary checking program.

If Lean can derive a cheap construction, could it also emit bytecode
for it? Consider two possible experiments.

### Encode a small choice with existing predicates

Suppose the issuer offers exactly two lifetimes, 30 and 32 ticks,
and promises the shorter one whenever possible. For the same start
and current tick, validity at 30 implies validity at 32. Lean could
prove that fact once and generate a wrapper for two Boolean checks.

| Valid for 32? | Valid for 30? | Result |
| --- | --- | --- |
| No | No | No offered lifetime works |
| Yes | No | Return 32 |
| Yes | Yes | Return 30 |

Run both checks on one snapshot. Treat an error or the impossible
fourth combination as a failure. For a start at tick 10, tick 39
selects 30, tick 40 selects 32, and tick 42 selects neither. Today
the wrapper can call the same [grant program](../lean/Shikaku/Grant.lean)
twice with different lifetimes. Charge eight VM instructions in total
and account for the wrapper separately.

The wrapper decodes a choice specific to this menu. Generating
one check per possible `u64` would take `2^64` checks. Even generating one
check per bit needs a single consistent choice. If the permitted
two-bit answers are `01` and `10`, both bits can individually be one,
yet `11` is invalid.

### Return a fixed record directly

A future format could describe typed output slots and a success flag.
Lean would emit straight-line instructions to fill a bounded scratch
record. The VM would validate the layout, initialized fields, stack,
storage, and cost up front. Release the complete record only on success.
On failure the caller gets no usable partial output. Prove that passing
the record back to the original rule succeeds for the fixed inputs.

Require an example that justifies extending the VM. Compare the whole
cost with a Lean builder and today's Boolean checker, including output
bytes and repeated work. Unrolling a comparison of every pair of
`n` fields still costs `n * (n - 1) / 2` comparisons. A static bound
doesn't make that a good lowering. Keep unification, backtracking,
and solver calls out of the instruction set. If no simple lowering
exists, keep the procedure in Lean.

## State transitions

A contract could check a candidate next state, effects, and remaining
authority together. The host must commit them against the same state
that was checked. A valid transition can record a denied action.
In the [launch example](../README.md#where-were-headed), the host
must consume an already committed handoff even if the final check
errors and no witness is returned. An affine type could limit reuse
inside a program. It cannot by itself prevent a concurrent replay.

For a ledger, fix the prior state and check a proposed block.
[The Extended UTXO Model, section 4][eutxo] gives a narrower precedent.
Given a valid transition and a corresponding ledger, the authors show
how to construct a transaction when the remaining constraints are
satisfiable and the target state is nonfinal. Choosing a desirable
transition is a separate problem.
A rule that allows an empty block may have a trivial witness. Selecting
transactions and reaching consensus are additional tasks.

## What to try next

Keep the comparison with the previous emitter through the v0.2 VM
soft freeze. [RFC 0003](../rfcs/0003-rule-derived-emission.md#when-to-retire-the-reference)
explains when to revisit it. If an optimizer offers several
alternatives, give it a separate relation and prove
its selection policy. Constructor order should never decide which
program ships. Before allowing a new translation, decide what the host can
observe and how to compare resource costs. In particular, a program
that uses less budget can succeed where its predecessor ran out.
Check the [exact artifact the host installs](BACKENDS.md#validate-each-translation).

[Could Shikaku compile itself?](BOOTSTRAPPING.md) Start with a predicate
that checks a proposed translation. Leave the instructions blank and
try to derive the emitter. The grant example shows why two programs
can pass VM validation even though only one follows the rules.

[mincore]: https://groups.csail.mit.edu/sdg/pubs/2008/mincore-fm08.pdf
[jitsynth]: https://www.cs.utexas.edu/~isil/jitsynth.pdf#page=10
[metasketch]: https://homes.cs.washington.edu/~djg/papers/popl16.pdf#page=4
[cedar-implies]: https://docs.rs/cedar-policy-symcc/latest/cedar_policy_symcc/struct.CedarSymCompiler.html#method.check_implies_with_counterexample_opt
[cedar-verifier]: https://github.com/cedar-policy/cedar-spec/blob/4720ffd9b8fb77a641662eab556cf245ff1d0dd2/cedar-lean/Cedar/SymCC/Verifier.lean#L67-L71
[symcert]: https://cdn.amazon.science/9f/c9/5d18658a41c48628b686493aa327/scipub-approval152134-46496997-symcert-verifying-smtbased-policy-analyses.pdf
[leanette]: https://unsat.cs.washington.edu/papers/porncharoenwase-leanette.pdf
[cedar-compiler]: https://github.com/cedar-policy/cedar-spec/blob/4720ffd9b8fb77a641662eab556cf245ff1d0dd2/cedar-lean/Cedar/Thm/SymCC/Compiler.lean#L161-L172
[comfusy]: https://lara.epfl.ch/~kuncak/papers/KuncakETAL10Comfusy.pdf#page=3
[two-qbf]: https://satassociation.org/proceedings/SAT11/papers/SAT2011-page-225.pdf#page=5
[two-sat]: https://doi.org/10.1016/0020-0190(79)90002-4
[backbone]: https://sat.inesc-id.pt/~mikolas/ecai10.pdf#page=3
[horn]: https://doi.org/10.1016/0743-1066(84)90014-1
[sketch]: https://people.csail.mit.edu/asolar/papers/Solar-LezamaTBSS06.pdf#page=9
[egg]: https://arxiv.org/pdf/2004.03082#page=5
[souper]: https://arxiv.org/pdf/1711.04422#page=9
[loop-free]: https://susmitjha.github.io/papers/pldi11.pdf#page=6
[arjun]: https://github.com/meelgroup/arjun#usage
[qsygus]: https://cseweb.ucsd.edu/~ldantoni/papers/cav18-qsygus.pdf#page=3
[lrat]: https://github.com/leansolving/lrat-catcher#trust-base
[pal-search]: https://github.com/hgoldstein95/palamedes-lean/blob/c2012b84fc4ad8ee03e3528838175b959fcc9cf8/Palamedes/Synthesizer/CGeneratorSearch.lean#L373-L406
[isabelle]: https://www.cst.cam.ac.uk/research/hvg/Isabelle/dist/library/Doc/Codegen/Inductive_Predicate.html
[rupicola]: https://jamner.net/papers/rupicola-PLDI22.pdf#page=4
[cocompiler]: https://arxiv.org/abs/2510.00210
[staged]: https://namin.seas.harvard.edu/pubs/pldi-staged-mk.pdf#page=20
[pcfs]: https://www.cs.cmu.edu/~fp/papers/oakland10.pdf
[miniscript]: https://docs.rs/miniscript/latest/miniscript/plan/index.html
[aesop]: https://github.com/leanprover-community/aesop
[palamedes]: https://github.com/hgoldstein95/palamedes-lean/tree/c2012b84fc4ad8ee03e3528838175b959fcc9cf8
[pal-paper]: https://lemonidas.github.io/pdf/Palamedes.pdf#page=17
[specimen]: https://github.com/strata-org/specimen
[cedar]: https://github.com/strata-org/specimen/blob/accc8a4e8f63a3314254719e6d2de03c55cda520/SpecimenTest/CedarExample/CedarPolicyGenerators.lean
[leancsp]: https://github.com/leansolving/leancsp
[sat]: https://github.com/leansolving/leancsp/blob/c01a83743f86faaadf31cd27c972653ad2dd73c8/CSP/L2S/Witness.lean
[unsat]: https://github.com/leansolving/leancsp/blob/c01a83743f86faaadf31cd27c972653ad2dd73c8/CSP/L2S/Backends/PB/GenericEncode.lean
[scalar]: https://github.com/shikaku-lang/shikaku/tree/1a5a77de6c86a8de3fcbde371fe3ba551fcdd963431177b3cfc7c51764e08ad5/lean/Shikaku
[eutxo]: https://omelkonian.github.io/data/publications/eutxo.pdf#page=13
