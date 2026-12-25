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
what happens even on bad input, then prove `emit_correct` for the code
we generate. [Wire.lean](Wire.lean) adds encoding and resource limits.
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

/-- `k` is the continuation, the instructions that must come next.
`emit e k` builds the code for `e` directly onto that tail. Each node
prepends one instruction without copying either child's list. -/
def emit : {t : Ty} → Expr t → List Op → List Op
  | _, .bool b, k => .bool b :: k
  | _, .flag i, k => .flag i :: k
  | _, .word i, k => .word i :: k
  | _, .ident i, k => .ident i :: k
  | _, .lit n, k => .lit n :: k

  -- A unary operation needs only one child before its instruction.
  | _, .not a, k => emit a (.not :: k)

  -- In emit a (emit b (.lt :: k)), the code for a runs first. Next
  -- comes b, then the comparison, then k. Constructing the lists inside
  -- out is what lets us prepend in constant time.
  | _, .and a b, k => emit a (emit b (.and :: k))
  | _, .or a b, k => emit a (emit b (.or :: k))
  | _, .eqWord a b, k => emit a (emit b (.eqWord :: k))
  | _, .eqId a b, k => emit a (emit b (.eqId :: k))
  | _, .lt a b, k => emit a (emit b (.lt :: k))
  | _, .le a b, k => emit a (emit b (.le :: k))
  | _, .bits op a b, k => emit a (emit b (.bits op :: k))

  -- The same rule for three operands leaves c on top of b on top of a,
  -- exactly the now, width, start order expected by step.
  | _, .within a b c, k => emit a (emit b (emit c (.within :: k)))
  | _, .sumCmp op a b c, k => emit a (emit b (emit c (.sumCmp op :: k)))

/-- Use the original grant theorem to justify the machine's age check.
The expression semantics use the mathematical endpoint instead. -/
private theorem validAt_eq (start width now : Nat) :
    validAt start width now = decide (start ≤ now ∧ now < start + width) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, validAt_iff]

/-- Running `e` before `k` is equivalent to pushing its source value onto
`s` and running `k`. This must hold for every old stack and every suffix,
even a suffix that eventually fails. Otherwise we could prove a property
of a complete program without being able to use it for its subtrees. -/
theorem emit_correct {t : Ty} (f : Facts) (e : Expr t) (k : List Op) (s : Stack) :
    run f (emit e k) s = run f k (pack t (e.eval f) :: s) := by
  -- In the lt case, first use the claim for the left child, with the
  -- right child and comparison still to run. Now the right child starts
  -- with the left result on its stack. Generalizing k and s lets us
  -- apply the claim again with that shorter suffix and larger stack.
  --
  -- simp uses the child hypotheses (*) in each constructor case, then
  -- reduces the operator on the resulting tags. Only within needs a
  -- separate identity to reconcile subtraction with addition.
  induction e generalizing k s <;>
    simp [emit, *, Expr.eval, pack, run, step, validAt_eq]

/-- A complete policy has a Boolean result and no following code. -/
def compile (p : Expr .flag) : List Op := emit p []

/-- Start with no older values and stop after the policy. With both lists
empty, `emit_correct` leaves exactly one flag and execution succeeds. -/
theorem compile_correct (f : Facts) (p : Expr .flag) :
    run f (compile p) [] = some [.flag (p.eval f)] :=
  emit_correct f p [] []

end Shikaku
