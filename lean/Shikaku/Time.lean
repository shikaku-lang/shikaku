import Std

/-!
# When is a grant valid?

In [grant.shk](../../examples/grant.shk), let `word:0` be tick 10, `word:1`
be a lifetime of 30 ticks, and `word:2` be the tick we are testing. We
want tick 10 and tick 39 to pass, and ticks 9 and 40 to fail. A lifetime
of zero leaves no valid tick, even at the instant of the claim.

The [language rule](../../docs/GRAMMAR.md#inputs-and-evaluation) uses an
unbounded sum. A Rust `u64` might have no room for that sum. First prove
the age test over natural numbers, then prove that Lean's `UInt64` gives
the same answer on every triple of machine words. [Grant.lean](Grant.lean)
connects this interval to a particular Shikaku v0.2 program.
-/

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
  -- Replace "the decision returned true" with the condition it decided.
  -- This turns a program result into a statement about natural numbers.
  rw [validAt, decide_eq_true_eq]

  -- Before the start both sides fail the first test. Otherwise adding
  -- start to both sides of now - start < lifetime recovers the endpoint
  -- test since (now - start) + start = now. omega checks the arithmetic.
  omega

/-- Subtract only when the difference fits. For example, if `now` is
`u64::MAX`, `start = now - 1`, and `lifetime = 3`, the age is 1 even
though the mathematical end is two ticks beyond the word range. -/
def validAt64 (start lifetime now : UInt64) : Bool :=
  if start ≤ now then decide (now - start < lifetime) else false

/-- For every input triple, the bounded calculation agrees with the
mathematical predicate, even if the upper endpoint exceeds 2^64 - 1. -/
theorem validAt64_eq (start lifetime now : UInt64) :
    validAt64 start lifetime now = validAt start.toNat lifetime.toNat now.toNat := by
  -- Two Booleans agree if they are true under exactly the same conditions.
  -- Open both definitions and split on the guard in the machine version.
  rw [Bool.eq_iff_iff]
  unfold validAt64 validAt
  split

  -- Here h says start <= now. It licenses moving toNat through the
  -- subtraction, so comparing machine words reduces to comparing ages.
  · rename_i h
    simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le now start h,
      UInt64.le_iff_toNat_le.mp h]

  -- Here h denies the lower bound. Rewrite the natural comparison back
  -- into a word comparison so the same h rejects both windows.
  · rename_i h
    simp [← UInt64.le_iff_toNat_le, h]

end Shikaku
