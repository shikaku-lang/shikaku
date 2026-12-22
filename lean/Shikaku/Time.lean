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

/-- Machine-word version: only subtract after checking that the
unsigned difference will be representable. No endpoint is computed. -/
def validAt64 (start lifetime now : UInt64) : Bool :=
  if start ≤ now then decide (now - start < lifetime) else false

/-- For every input triple, the bounded calculation agrees with the
mathematical predicate, even if the upper endpoint exceeds 2^64 - 1. -/
theorem validAt64_eq (start lifetime now : UInt64) :
    validAt64 start lifetime now = validAt start.toNat lifetime.toNat now.toNat := by
  -- In the first branch the guard justifies replacing the word
  -- difference by natural subtraction. Otherwise both checks reject.
  rw [Bool.eq_iff_iff]
  unfold validAt64 validAt
  split
  · rename_i h
    simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le now start h,
      UInt64.le_iff_toNat_le.mp h]
  · rename_i h
    simp [← UInt64.le_iff_toNat_le, h]

end Shikaku
