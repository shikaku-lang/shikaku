import Shikaku.ByteWire

/-!
# How can we compile a length before the payload arrives?

In [the upload policy](../../examples/upload-window.shk), slot zero is
bounded by 4,096 bytes, but the right operand of the sum test is its
actual length. Lower the [checked plan](Surface/Plan.lean) to a byte
load and a length instruction. The bound stays in the program's contract
table even if the predicate never reads this slot.

The named and [core](../../examples/upload-window.core.shk) forms use
the same emitter. Assembly checks instruction cost, stack depth, and
comparison charges over the resulting [program](ByteWire.lean).
-/

set_option autoImplicit false

namespace Shikaku.Bytes

open Surface

/-- Retain the [scalar compiler's](Compiler.lean) evaluation order.
Prepend each instruction to its continuation `k`, the operations that
will consume this result. A byte operand may already be on the stack. -/
private def scalar {t : Ty} (e : Expr t) (k : List Instr) : List Instr :=
  (Shikaku.emit e []).foldr (fun op tail => .scalar op :: tail) k

/-- Both cases leave one word. Loading the view before asking for its
length costs an extra instruction but needs no extra live operand. -/
private def word : WordTerm → List Instr → List Instr
  | .scalar e, k => scalar e k
  | .len i, k => .load i :: .len :: k

mutual
/-- Compile the arguments from left to right before their operator.
For instance, the last term of `offset + count <= len(payload)` runs
with both addends live. The sum instruction consumes all three words.
The selector, Boolean, and comparison nodes keep their scalar meanings. -/
private def emitPlan : Plan → List Instr → List Instr
  | .scalar e, k => scalar e k
  | .bytesEqual a b, k => .load a :: .load b :: .equal :: k
  | .compare op a b, k =>
    let cmp : Op := match op with
      | .eq => .eqWord
      | .lt => .lt
      | .le => .le
    word a (word b (.scalar cmp :: k))
  | .sum op a b c, k => word a (word b (word c (.scalar (.sumCmp op) :: k)))
  | .neg p, k => emitPlan p (.scalar .not :: k)
  | .either a b, k => emitPlan a (emitPlan b (.scalar .or :: k))
  | .block first rest, k => emitPlan first (emitConjuncts rest k)
  | .casesOf s first rest, k =>
    scalar (testAt s 0) (emitPlan first (.scalar .and :: emitArms s 1 rest k))

-- The preceding conjunct is live. Defer its AND until the entire
-- suffix has run, matching the right association of Surface.conjoin.
private def emitConjuncts : List Plan → List Instr → List Instr
  | [], k => k
  | p :: rest, k => emitPlan p (emitConjuncts rest (.scalar .and :: k))

-- In contrast, Surface.select folds from the left. The first arm
-- supplies an accumulated flag. For each following arm, test position
-- i in entry order and evaluate its body even when the test is false.
-- Combining immediately leaves just one flag for the next position.
private def emitArms (s : Selector) (i : Nat) : List Plan → List Instr → List Instr
  | [], k => k
  | p :: rest, k =>
    scalar (testAt s i) (emitPlan p (.scalar .and :: .scalar .or :: emitArms s (i + 1) rest k))
end

/-- Keep both sets of guards outside the user expression. An invalid
selector or narrow word denies even if the expression starts with
negation. Byte length checks belong to admission, before this code. -/
def lower (entry : Surface.Checked) : Program :=
  -- Widths.protect appends a comparison and AND to the accumulated
  -- decision per narrow input. Build this suffix from right to left
  -- to retain the entry's ascending slot order.
  let widths := entry.widths.foldr (fun (i, n) k =>
    scalar (Widths.guard i n) (.scalar .and :: k)) []

  -- guardPolicy instead prepends each selector test to the previous
  -- expression. Two guards a, b give b AND (a AND body), so both
  -- ANDs follow the body and precede the first width check.
  let joins := List.replicate entry.guards.length (Instr.scalar .and)
  let body := emitPlan entry.body (joins ++ widths)
  ⟨entry.contracts, entry.guards.foldl (fun k test => scalar test k) body⟩

/-- Core expressions include their own selector and width checks.
Preserve every declared contract, including those with no load. -/
def lowerCore (contracts : List (UInt8 × Contract)) (body : Plan) : Program :=
  ⟨contracts, emitPlan body []⟩

end Shikaku.Bytes
