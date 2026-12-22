import Shikaku.Wire

/-!
# Specializing the VM at a fixed instruction stream

Run the stack machine once with typed expressions in place of values.
Each slot now describes a calculation on future facts. The result has
no instruction fetches, stack operations, or dynamic type checks.
-/

set_option autoImplicit false

namespace Shikaku

private inductive Slot where
  | flag (e : Expr .flag)
  | word (e : Expr .word)
  | ident (e : Expr .ident)

private def Slot.eval (f : Facts) : Slot → Value
  | .flag e => .flag (e.eval f)
  | .word e => .word (e.eval f)
  | .ident e => .ident (e.eval f)

/-- Keep facts as variables. Pop the rightmost operand first, just like
`step`, but build a node instead of executing its operation. -/
private def residualStep : Op → List Slot → Option (List Slot)
  | .bool b, s => some (.flag (.bool b) :: s)
  | .flag i, s => some (.flag (.flag i) :: s)
  | .word i, s => some (.word (.word i) :: s)
  | .ident i, s => some (.ident (.ident i) :: s)
  | .lit n, s => some (.word (.lit n) :: s)
  | .not, .flag a :: s => some (.flag (.not a) :: s)
  | .and, .flag b :: .flag a :: s => some (.flag (.and a b) :: s)
  | .or, .flag b :: .flag a :: s => some (.flag (.or a b) :: s)
  | .eqWord, .word b :: .word a :: s => some (.flag (.eqWord a b) :: s)
  | .eqId, .ident b :: .ident a :: s => some (.flag (.eqId a b) :: s)
  | .lt, .word b :: .word a :: s => some (.flag (.lt a b) :: s)
  | .le, .word b :: .word a :: s => some (.flag (.le a b) :: s)
  | .within, .word c :: .word b :: .word a :: s => some (.flag (.within a b c) :: s)
  | _, _ => none

/-- Evaluating the residual stack commutes with a single VM step.
Only `within` changes its arithmetic: the residual tree uses the exact
endpoint, whereas the machine checks the age. -/
private theorem step_correct (f : Facts) (op : Op) (s : List Slot) :
    (residualStep op s).map (List.map (Slot.eval f)) = step f op (s.map (Slot.eval f)) := by
  have age (a b c : Nat) : validAt a b c = decide (a ≤ c ∧ c < a + b) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, validAt_iff]
  cases op <;> try rfl
  all_goals cases s <;> try rfl
  all_goals rename_i a s; cases a <;> try rfl
  all_goals cases s <;> try rfl
  all_goals rename_i b s; cases b <;> try rfl
  all_goals cases s <;> try rfl
  all_goals rename_i c s; cases c <;> simp [residualStep, step, Slot.eval, Expr.eval, age]

private def residual : List Op → List Slot → Option (Expr .flag)
  | [], [.flag p] => some p
  | [], _ => none
  | op :: ops, s => (residualStep op s).bind (residual ops)

/-- The VM accepts exactly one Boolean. Preserve this condition even
on bytecode that did not come from the Shikaku compiler. -/
private def result : Stack → Option Bool
  | [.flag b] => some b
  | _ => none

private theorem residual_correct (f : Facts) (ops : List Op) (s : List Slot) :
    (residual ops s).map (fun p => p.eval f) =
      (run f ops (s.map (Slot.eval f))).bind result := by
  induction ops generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons a s => cases a <;> cases s <;> rfl
  | cons op ops ih =>
    rw [residual, run, ← step_correct]
    cases residualStep op s with
    | none => rfl
    | some next => exact ih next

/-- Fix the bytecode and budget now, leaving the input tables unknown. -/
def specialize (bytes : List UInt8) (budget : Nat) : Option (Expr .flag) := do
  let ops ← deserialize bytes
  guard (fits ops && decide (ops.length ≤ budget))
  residual ops []

/-- For every byte string, budget, and total input, specialization
preserves the decision, including rejection as distinct from false. -/
theorem specialize_correct (bytes : List UInt8) (budget : Nat) (f : Facts) :
    (specialize bytes budget).map (fun p => p.eval f) = execute f bytes budget := by
  cases h : deserialize bytes with
  | none => simp [specialize, execute, h]
  | some ops =>
    have eq := residual_correct f ops []
    simp only [List.map_nil] at eq
    by_cases ok : fits ops = true ∧ ops.length ≤ budget
    · simp [specialize, execute, h, guard, ok.1, ok.2, eq]
      cases run f ops [] with
      | none => rfl
      | some s =>
        cases s with
        | nil => rfl
        | cons a s => cases a <;> cases s <;> rfl
    · simp [specialize, execute, h, guard, ok]
      rfl

end Shikaku
