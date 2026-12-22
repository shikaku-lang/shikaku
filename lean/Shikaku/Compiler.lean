import Shikaku.Core
import Shikaku.Time

/-!
# A compiler to a stack machine

Keep the machine untyped so its semantics can describe malformed programs.
The induction below proves that generated code never underflows, consumes
an unrelated stack value, or produces an ill-typed result.
-/

set_option autoImplicit false

namespace Shikaku

inductive Op where
  | bool (b : Bool) | flag (i : UInt8) | word (i : UInt8) | ident (i : UInt8)
  | lit (n : UInt8) | not | and | or | eqWord | eqId | lt | le | within

inductive Value where
  | flag (b : Bool)
  | word (n : Nat)
  | ident (x : Identifier)

abbrev Stack := List Value

def pack : (t : Ty) → t.Val → Value
  | .flag, b => .flag b
  | .word, n => .word n
  | .ident, x => .ident x

/-- The top is the head. Operands are pushed left to right, so the
rightmost is popped first. Failed pattern matches stop the machine. -/
def step (f : Facts) : Op → Stack → Option Stack
  | .bool b, s => some (.flag b :: s)
  | .flag i, s => some (.flag (f.flags i) :: s)
  | .word i, s => some (.word (f.words i) :: s)
  | .ident i, s => some (.ident (f.ids i) :: s)
  | .lit n, s => some (.word n.toNat :: s)
  | .not, .flag a :: s => some (.flag (!a) :: s)
  | .and, .flag b :: .flag a :: s => some (.flag (a && b) :: s)
  | .or, .flag b :: .flag a :: s => some (.flag (a || b) :: s)
  | .eqWord, .word b :: .word a :: s => some (.flag (decide (a = b)) :: s)
  | .eqId, .ident b :: .ident a :: s => some (.flag (decide (a = b)) :: s)
  | .lt, .word b :: .word a :: s => some (.flag (decide (a < b)) :: s)
  | .le, .word b :: .word a :: s => some (.flag (decide (a ≤ b)) :: s)
  | .within, .word now :: .word width :: .word start :: s =>
    -- A negative age is outside the window. Otherwise subtraction fits
    -- in one word, even if the mathematical sum start + width would not.
    some (.flag (validAt start width now) :: s)
  | _, _ => none

def run (f : Facts) : List Op → Stack → Option Stack
  | [], s => some s
  | op :: ops, s => (step f op s).bind (run f ops)

/-- Emit before a continuation, avoiding repeated list concatenation.
For a binary node, evaluate the left subtree, then the right, then
reduce their two results and continue with the rest of the program. -/
def emit : {t : Ty} → Expr t → List Op → List Op
  | _, .bool b, k => .bool b :: k
  | _, .flag i, k => .flag i :: k
  | _, .word i, k => .word i :: k
  | _, .ident i, k => .ident i :: k
  | _, .lit n, k => .lit n :: k
  | _, .not a, k => emit a (.not :: k)
  | _, .and a b, k => emit a (emit b (.and :: k))
  | _, .or a b, k => emit a (emit b (.or :: k))
  | _, .eqWord a b, k => emit a (emit b (.eqWord :: k))
  | _, .eqId a b, k => emit a (emit b (.eqId :: k))
  | _, .lt a b, k => emit a (emit b (.lt :: k))
  | _, .le a b, k => emit a (emit b (.le :: k))
  | _, .within a b c, k => emit a (emit b (emit c (.within :: k)))

/-- Use the original grant theorem to justify the machine's age check.
The expression semantics use the mathematical endpoint instead. -/
private theorem validAt_eq (start width now : Nat) :
    validAt start width now = decide (start ≤ now ∧ now < start + width) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, validAt_iff]

/-- Quantify over both the untouched stack and the remaining code so each
induction hypothesis applies in the middle of an enclosing expression. -/
theorem emit_correct {t : Ty} (f : Facts) (e : Expr t) (k : List Op) (s : Stack) :
    run f (emit e k) s = run f k (pack t (e.eval f) :: s) := by
  induction e generalizing k s <;>
    simp [emit, *, Expr.eval, pack, run, step, validAt_eq]

def compile (p : Expr .flag) : List Op := emit p []

theorem compile_correct (f : Facts) (p : Expr .flag) :
    run f (compile p) [] = some [.flag (p.eval f)] :=
  emit_correct f p [] []

end Shikaku
