import Shikaku.Codegen
import Shikaku.Validation

/-!
# Can the host supply every load before it starts the VM?

[The quota policy](../../examples/quota.shk) reads slots 0, 1, and 2.
Two words cannot suffice, even when the request would be denied.
For arbitrary decoded instructions, compare the [length calculation](Codegen.lean)
with execution that looks up each slot in a finite table and fails on
a missing input. This is a Lean model, not a proof of the Rust code.
-/

set_option autoImplicit false

namespace Shikaku

/-- Use machine words at the boundary, embedding them in natural numbers
on load. A table can be empty even when another has all 256 slots. -/
structure FiniteFacts where
  flags : List Bool := []
  words : List UInt64 := []
  ids : List Identifier := []

/-- Are the three tables long enough? No values are needed for this check. -/
def FiniteFacts.covers (f : FiniteFacts) (s : InputShape) : Bool :=
  decide (s.flags ≤ f.flags.length ∧ s.words ≤ f.words.length ∧ s.ids ≤ f.ids.length)

/-- Ask directly whether this instruction can read its operand. -/
def FiniteFacts.present (f : FiniteFacts) : Op → Bool
  | .flag i => f.flags[i.toNat]?.isSome
  | .word i => f.words[i.toNat]?.isSome
  | .ident i => f.ids[i.toNat]?.isSome
  | _ => true

/-- After scanning a prefix, the full requirements fit exactly when
the prefix already fits and every load in the suffix is present. -/
private theorem covers_fold (f : FiniteFacts) (ops : List Op) (s : InputShape) :
    f.covers (ops.foldl InputShape.record s) = (f.covers s && ops.all f.present) := by
  induction ops generalizing s with
  | nil => simp
  | cons op rest ih =>
    -- Move the first instruction into the scanned prefix. Each load
    -- replaces one bound by max(old, index + 1). That maximum fits iff
    -- the old bound fits and the index is strictly below the length.
    rw [List.foldl_cons, ih, List.all_cons, ← Bool.and_assoc]
    have record : f.covers (s.record op) = (f.covers s && f.present op) := by
      cases op <;> try exact (Bool.and_true _).symm
      all_goals
        rw [Bool.eq_iff_iff]
        simp [FiniteFacts.covers, InputShape.record, FiniteFacts.present,
          Nat.max_le, Nat.succ_le_iff, and_assoc, and_left_comm, and_comm]
    rw [record]

/-- The computed lengths suffice iff every referenced slot is present.
The reverse implication rules out charging for unused trailing slots. -/
theorem requirements_iff (f : FiniteFacts) (ops : List Op) :
    f.covers (requiredInputs ops) = true ↔ ∀ op ∈ ops, f.present op = true := by
  -- An empty prefix requires no slots. Unpack the suffix's Boolean
  -- test into a statement about every instruction in the program.
  rw [requiredInputs, covers_fold]
  simp [FiniteFacts.covers]

/-- Extend the finite tables to the total model in [Core](Core.lean).
Only the comparison proof uses these defaults for missing slots. -/
def FiniteFacts.total (f : FiniteFacts) : Facts where
  flags i := f.flags[i.toNat]?.getD false
  words i := (f.words[i.toNat]?.getD 0).toNat
  ids i := f.ids[i.toNat]?.getD (representatives.ids i)

/-- A failed lookup returns none, never a default. Non-load instructions
only inspect the stack, so the existing step function suffices. -/
private def stepFinite (f : FiniteFacts) (op : Op) (s : Stack) : Option Stack :=
  match op with
  | .flag i => f.flags[i.toNat]?.map fun b => .flag b :: s
  | .word i => f.words[i.toNat]?.map fun n => .word n.toNat :: s
  | .ident i => f.ids[i.toNat]?.map fun x => .ident x :: s
  | _ => step f.total op s

/-- Execute each step on finite inputs, stopping at the first failure. -/
private def runFinite (f : FiniteFacts) : List Op → Stack → Option Stack
  | [], s => some s
  | op :: rest, s => (stepFinite f op s).bind (runFinite f rest)

/-- For a complete run, checking all reads in advance is equivalent to
performing each lookup as needed. Both executions may still fail on
an invalid stack. -/
private theorem runFinite_eq (f : FiniteFacts) (ops : List Op) (s : Stack) :
    runFinite f ops s = if ops.all f.present then run f.total ops s else none := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    -- A successful lookup supplies exactly the value in the total
    -- table. A failed lookup cannot consult that table's default.
    have first : stepFinite f op s = if f.present op then step f.total op s else none := by
      cases op <;> try rfl
      case flag i =>
        cases h : f.flags[i.toNat]? <;>
          simp [stepFinite, step, FiniteFacts.present, FiniteFacts.total, h]
      case word i =>
        cases h : f.words[i.toNat]? <;>
          simp [stepFinite, step, FiniteFacts.present, FiniteFacts.total, h]
      case ident i =>
        cases h : f.ids[i.toNat]? <;>
          simp [stepFinite, step, FiniteFacts.present, FiniteFacts.total, h]

    -- Only a successful step reaches the suffix. The induction
    -- hypothesis applies to its new stack, whatever the operands were.
    rw [runFinite, first, run, List.all_cons]
    cases f.present op <;> cases step f.total op s <;> simp [ih]

/-- The same decoder, limits, budget, and final shape as [execute](Wire.lean),
but a load can fail on a short table. Keep denial distinct from failure. -/
def executeFinite (f : FiniteFacts) (bytes : List UInt8) (budget : Nat) : Option Bool := do
  let ops ← deserialize bytes
  guard (fits ops && decide (ops.length ≤ budget))
  let [.flag result] ← runFinite f ops [] | none
  return result

/-- The length check preserves the decision on sufficient inputs, and
rejects exactly those short tables that cannot yield a decision. -/
theorem executeFinite_eq (f : FiniteFacts) (bytes : List UInt8) (budget : Nat)
    (ops : List Op) (decoded : deserialize bytes = some ops) :
    executeFinite f bytes budget =
      if f.covers (requiredInputs ops) then execute f.total bytes budget else none := by
  -- Substitute the decoded instructions. The prefix proof replaces
  -- the per-load tests by the three comparisons on the host tables.
  have same : f.covers (requiredInputs ops) = ops.all f.present := by
    rw [Bool.eq_iff_iff, requirements_iff, List.all_eq_true]
  rw [same]
  cases h : ops.all f.present <;>
    simp [executeFinite, execute, decoded, runFinite_eq, h, guard, -List.all_eq_true]
  rfl

/-- For any decoded bytes, validation, enough instructions, and enough
slots are jointly necessary and sufficient for a Boolean answer. -/
theorem preparation_iff (f : FiniteFacts) (bytes : List UInt8) (budget : Nat)
    (ops : List Op) (decoded : deserialize bytes = some ops) :
    (executeFinite f bytes budget).isSome = true ↔
      validate bytes = true ∧ ops.length ≤ budget ∧ f.covers (requiredInputs ops) = true := by
  -- The table check is independent of the budget. Once it passes,
  -- validation_iff accounts for all remaining causes of failure.
  rw [executeFinite_eq f bytes budget ops decoded]
  cases f.covers (requiredInputs ops) <;> simp [validation_iff, instructionCount, decoded]

end Shikaku
