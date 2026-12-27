import Shikaku.Core
import Shikaku.Time

/-!
# A compiler to a stack machine

Consider `(lt word:0 word:1)` with the inputs 12 and 20 from the
[instruction table](../../docs/GRAMMAR.md#bytecode). The expression tree
puts `lt` at the root, but the machine needs the operands first. It
pushes 12, pushes 20, then replaces both with `true`. Getting the pop
order wrong would ask whether 20 is less than 12.

The [source tree](Core.lean) rules out ill-typed expressions. A list of
instructions can still start with a comparison on an empty stack. Define
what happens even on bad input. Then use one rule per expression to
construct the [instruction witness](../../docs/WITNESSES.md#can-a-checker-produce-a-compiler).
`Emits.sound` proves the stack effect of every permitted translation.
`Emits.unique` rules out a second choice for the same tree and tail.
[Wire.lean](Wire.lean) adds encoding and resource limits.
See [the compiler walkthrough](../../docs/DESIGN.md#from-an-expression-to-bytes)
for how these proofs fit together.
-/

set_option autoImplicit false

namespace Shikaku

/-- A single instruction. A load carries a slot number, whereas an
operator such as `lt` obtains both arguments from the operand stack. -/
inductive Op where
  | bool (b : Bool) | flag (i : UInt8) | word (i : UInt8) | ident (i : UInt8)
  | lit (n : UInt64) | not | and | or | eqWord | eqId | lt | le | within
  | sumCmp (op : SumCmp)
  | bits (op : BitTest)

/-- A tagged value, like a Rust enum. A heterogeneous stack needs the tag
so an instruction can check what it is about to consume. -/
inductive Value where
  | flag (b : Bool)
  | word (n : Nat)
  | ident (x : Identifier)

/-- `v :: s` means `v` is on top of the older entries in `s`. -/
abbrev Stack := List Value

/-- Give the result of `Expr.eval` its machine tag. For instance,
`pack .word 12` is the stack entry `.word 12`. -/
def pack : (t : Ty) → t.Val → Value
  | .flag, b => .flag b
  | .word, n => .word n
  | .ident, x => .ident x

/-- The top is the head. Operands are pushed left to right, so the
rightmost is popped first. Failed pattern matches stop the machine. -/
def step (f : Facts) : Op → Stack → Option Stack
  -- A leaf never inspects the previous stack. It adds a single entry.
  | .bool b, s => some (.flag b :: s)
  | .flag i, s => some (.flag (f.flags i) :: s)
  | .word i, s => some (.word (f.words i) :: s)
  | .ident i, s => some (.ident (f.ids i) :: s)
  | .lit n, s => some (.word n.toNat :: s)

  -- Only the prefix consumed by the operator needs the expected tags.
  -- Keeping s intact preserves any earlier operand of an enclosing node.
  | .not, .flag a :: s => some (.flag (!a) :: s)
  | .and, .flag b :: .flag a :: s => some (.flag (a && b) :: s)
  | .or, .flag b :: .flag a :: s => some (.flag (a || b) :: s)
  | .eqWord, .word b :: .word a :: s => some (.flag (decide (a = b)) :: s)
  | .eqId, .ident b :: .ident a :: s => some (.flag (decide (a = b)) :: s)
  | .lt, .word b :: .word a :: s => some (.flag (decide (a < b)) :: s)
  | .le, .word b :: .word a :: s => some (.flag (decide (a ≤ b)) :: s)
  | .bits op, .word b :: .word a :: s => some (.flag (op.test a b) :: s)

  -- Reject now < start before using age. For machine-word inputs with
  -- now >= start, the age fits even when start + width would overflow.
  | .within, .word now :: .word width :: .word start :: s =>
    some (.flag (validAt start width now) :: s)
  | .sumCmp op, .word c :: .word b :: .word a :: s =>
    some (.flag (op.test a b c) :: s)

  -- Underflow and a wrong tag both stop execution. A valid comparison
  -- that yields false has already returned some with a flag on top.
  | _, _ => none

/-- Consume the instructions in order. As with Rust's `Option::and_then`,
`bind` passes only a successful step's stack to the remaining code.
The caller checks the final stack shape. -/
def run (f : Facts) : List Op → Stack → Option Stack
  | [], s => some s
  | op :: ops, s => (step f op s).bind (run f ops)

namespace ScalarWitness

/-- `Emits e k out` means that `out` contains the instructions for expression
`e` followed by continuation `k`. Construct the rightmost child first so that
each child knows its continuation. The VM executes the list left to right. -/
inductive Emits : {t : Ty} → Expr t → List Op → List Op → Prop where
  -- A leaf pushes a value without inspecting the old stack. Its one
  -- instruction goes directly in front of the known continuation.
  | bool (b : Bool) (k : List Op) : Emits (.bool b) k (.bool b :: k)
  | flag (i : UInt8) (k : List Op) : Emits (.flag i) k (.flag i :: k)
  | word (i : UInt8) (k : List Op) : Emits (.word i) k (.word i :: k)
  | ident (i : UInt8) (k : List Op) : Emits (.ident i) k (.ident i :: k)
  | lit (n : UInt64) (k : List Op) : Emits (.lit n) k (.lit n :: k)

  -- The operand of a negation must run just before the negation itself.
  | not {a : Expr .flag} {k out : List Op} :
      Emits a (.not :: k) out → Emits (.not a) k out

  -- For each binary operation, the right operand supplies the middle
  -- list m. The left operand prepends its code to m. Both operands
  -- always run, even when one would determine the Boolean result.
  | and {a b : Expr .flag} {k m out : List Op} :
      Emits b (.and :: k) m → Emits a m out → Emits (.and a b) k out
  | or {a b : Expr .flag} {k m out : List Op} :
      Emits b (.or :: k) m → Emits a m out → Emits (.or a b) k out
  | eqWord {a b : Expr .word} {k m out : List Op} :
      Emits b (.eqWord :: k) m → Emits a m out → Emits (.eqWord a b) k out
  | eqId {a b : Expr .ident} {k m out : List Op} :
      Emits b (.eqId :: k) m → Emits a m out → Emits (.eqId a b) k out
  | lt {a b : Expr .word} {k m out : List Op} :
      Emits b (.lt :: k) m → Emits a m out → Emits (.lt a b) k out
  | le {a b : Expr .word} {k m out : List Op} :
      Emits b (.le :: k) m → Emits a m out → Emits (.le a b) k out
  | bits {op : BitTest} {a b : Expr .word} {k m out : List Op} :
      Emits b (.bits op :: k) m → Emits a m out → Emits (.bits op a b) k out

  -- With three operands the final child determines the tail for the
  -- middle child, whose code in turn determines the tail for the first.
  | within {start width now : Expr .word} {k r m out : List Op} :
      Emits now (.within :: k) r → Emits width r m → Emits start m out →
      Emits (.within start width now) k out
  | sumCmp {op : SumCmp} {a b c : Expr .word} {k r m out : List Op} :
      Emits c (.sumCmp op :: k) r → Emits b r m → Emits a m out →
      Emits (.sumCmp op a b c) k out

/-- Leave the instruction list open and apply the rule for the root.
Each premise specifies both a strict subtree and its continuation.
The recursive result's proof fills the premise. Unification determines
the code in the first underscore because exactly one rule matches. -/
def build {t : Ty} (e : Expr t) (k : List Op) : {out // Emits e k out} := by
  cases e <;> exact ⟨_, by constructor <;> exact (build _ _).property⟩
termination_by structural e

/-- Two derivations with the same inputs must produce the same program.
This prevents overlapping rules from silently making the result depend
on the order in which Lean tries constructors. -/
theorem Emits.unique {t : Ty} {e : Expr t} {k a b : List Op}
    (left : Emits e k a) (right : Emits e k b) : a = b := by
  -- Split the second derivation at the same root as the first. Each
  -- child determines the next child's continuation, from right to left.
  induction left generalizing b <;> cases right <;> grind

/-- The VM's age test and the expression's mathematical endpoint agree.
Here `decide` turns the interval proposition into the Boolean on the stack. -/
private theorem window (start width now : Nat) :
    validAt start width now = decide (start ≤ now ∧ now < start + width) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, validAt_iff]

/-- Prove correctness of every derivation directly against the Lean VM.
The incoming stack may already hold results of earlier siblings. The
continuation may even fail after consuming the value we supply. -/
theorem Emits.sound {t : Ty} {e : Expr t} {k out : List Op}
    (h : Emits e k out) (f : Facts) (s : Stack) :
    run f out s = run f k (pack t (e.eval f) :: s) := by
  -- Each child hypothesis removes its code from the front of the
  -- remaining program and pushes its value. Generalizing the stack
  -- lets the next hypothesis apply with the previous result still live.
  induction h generalizing s <;>
    simp [*, Expr.eval, pack, run, step, window]

end ScalarWitness

/-- Build the code for `e` directly onto the continuation `k`.
Project the list from the witness. The proof is erased at runtime. -/
def emit {t : Ty} (e : Expr t) (k : List Op) : List Op :=
  (ScalarWitness.build e k).val

/-- The compiler computes exactly the unique list permitted by the rules.
This property only needs the rules and the construction above. -/
theorem ScalarWitness.emits_iff {t : Ty} (e : Expr t) (k out : List Op) :
    ScalarWitness.Emits e k out ↔ out = emit e k := by
  have built := (ScalarWitness.build e k).property
  constructor
  · exact fun h => h.unique built
  · intro h
    rw [h]
    exact built

/-- Running `e` before `k` is equivalent to pushing its source value onto
`s` and running `k`. This must hold for every old stack and every suffix,
even a suffix that eventually fails. Otherwise we could prove a property
of a complete program without being able to use it for its subtrees. -/
theorem emit_correct {t : Ty} (f : Facts) (e : Expr t) (k : List Op) (s : Stack) :
    run f (emit e k) s = run f k (pack t (e.eval f) :: s) :=
  (ScalarWitness.build e k).property.sound f s

/-- A complete policy has a Boolean result and no following code. -/
def compile (p : Expr .flag) : List Op := emit p []

/-- Start with no older values and stop after the policy. With both lists
empty, `emit_correct` leaves exactly one flag and execution succeeds. -/
theorem compile_correct (f : Facts) (p : Expr .flag) :
    run f (compile p) [] = some [.flag (p.eval f)] :=
  emit_correct f p [] []

end Shikaku
