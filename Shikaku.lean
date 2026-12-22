import Std

namespace Shikaku

/-- A grant starts at tick `start` and lasts for `lifetime` ticks.
Compare its age with its lifetime to avoid computing an expiration
time that might overflow a machine word. Check the start separately
because subtraction on natural numbers stops at zero. -/
def validAt (start lifetime now : Nat) : Bool :=
  decide (start ≤ now ∧ now - start < lifetime)

/-- The age check accepts exactly the half-open interval [start, start + lifetime). -/
theorem validAt_iff (start lifetime now : Nat) :
    validAt start lifetime now = true ↔ start ≤ now ∧ now < start + lifetime := by
  -- Expose the proposition behind the Boolean, then solve the inequalities.
  rw [validAt, decide_eq_true_eq]
  omega

end Shikaku
