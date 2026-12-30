import Quota
import QuotaAot
import Shikaku.Quota

/-!
# Does the generated Rust agree with the quota bytecode?

With 90 bytes used, a 10-byte request fits a 100-byte limit exactly.
With a full word already used, even one more byte exceeds any word-sized
limit. Check both boundaries by proving agreement for every input.

Aeneas translates the table-based and named Rust fixtures independently.
Both must agree with execution of the twelve bytes in
`Shikaku.Quota.program` with a budget of four.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std

namespace QuotaProof

/-- Keep all 64 bits when moving a Shikaku word into the Rust model. -/
def word (x : UInt64) : U64 := ⟨x.toBitVec⟩

@[simp] theorem word_val (x : UInt64) : (word x).val = x.toNat := by rfl

/-- The entry block assigns used, request, and limit to slots 0, 1, and 2. -/
def words (used request limit : UInt64) : Array U64 3#usize :=
  .from [word used, word request, word limit] (by simp)

/-- The Rust model returns normally and the finite VM returns the same
Boolean. Both the flag table and the identifier table are empty. -/
theorem agrees (used request limit : UInt64) :
    quota.allowed (.empty _) (words used request limit) (.empty _) ⦃ b =>
      Shikaku.executeFinite { words := [used, request, limit] }
        Shikaku.Quota.program 4 = some b ⦄ := by
  -- Reduce the VM to its Nat comparison. On the Rust side, evaluate
  -- the three checked reads and remove the lifts of infallible casts.
  -- Only the addition can still fail.
  simp [Shikaku.Quota.finite_decision, quota.allowed, lift, Array.index_usize, words]

  -- Both operands retain their values when widened. Their sum is at
  -- most 2 * (2^64 - 1), below 2^128. The addition rule checks that
  -- bound and gives the exact value to use in the final comparison.
  step
  simp_all

/-- info: 'QuotaProof.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuotaProof.agrees

/-- The standalone method reads the named fields directly. Supply
the same words to both sides without passing through a table adapter. -/
theorem fits (used request limit : UInt64) :
    quota_aot.Inputs.fits
      { q := { used := word used, request := word request, limit := word limit } } ⦃ b =>
      Shikaku.executeFinite { words := [used, request, limit] }
        Shikaku.Quota.program 4 = some b ⦄ := by
  -- Only the widened addition can fail. As in the packed version,
  -- its exact result fits in 65 bits, with 63 more bits to spare.
  simp [Shikaku.Quota.finite_decision, quota_aot.Inputs.fits, lift]
  step
  simp_all

/-- info: 'QuotaProof.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuotaProof.fits

end QuotaProof
