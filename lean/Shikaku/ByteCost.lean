import Init

/-!
# Can the byte comparisons in one policy share a 64-bit counter?

[RFC 0002](../../rfcs/0002-byte-inputs.md#charge-for-the-bytes-compared)
reserves 32 byte pairs for comparing a 32-byte fingerprint with a
candidate of at most 64 bytes. Comparing them twice reserves 64 pairs.
Two charges of `2^63` pairs would instead wrap to zero in a machine
word. Reject that total before evaluating the policy.

The input is one charge per emitted equality, even in an inactive arm.
No input bytes are needed to compute the required budget. This proof
concerns the sum, not how a validator derives the individual charges.
-/

set_option autoImplicit false

namespace Shikaku.Bytes

/-- A 64-bit counter represents `2^64` values starting at zero. -/
private def maxPairs : UInt64 := (2^64 - 1 : Nat).toUInt64

/-- With `used` pairs already reserved, the remaining capacity is
`maxPairs - used`. Test that difference before adding the next charge,
since testing the sum itself could miss a wrap to zero. -/
private def accumulate (used : UInt64) : List UInt64 → Option UInt64
  | [] => some used
  | charge :: rest =>
    if charge ≤ maxPairs - used then accumulate (used + charge) rest
    else none

/-- Start with no pairs reserved. An empty list needs a budget of zero;
`none` means no 64-bit budget can suffice. -/
def totalCharge (charges : List UInt64) : Option UInt64 :=
  accumulate 0 charges

/-- At any prefix, the result depends only on the sum of the prefix's
reserved pairs and the remaining charges, computed in `Nat`. -/
private theorem accumulate_eq (used : UInt64) (charges : List UInt64) :
    accumulate used charges =
      let n := used.toNat + (charges.map UInt64.toNat).sum
      if n < 2 ^ 64 then some n.toUInt64 else none := by
  -- The recursive call changes the prefix total, so the induction
  -- hypothesis must hold for every value of the accumulator.
  induction charges generalizing used with
  | nil =>
    -- Without further charges, the stored word itself is the exact sum.
    simpa [accumulate] using used.toNat_lt
  | cons charge rest ih =>
    -- Every prefix held in a word fits. The subtraction therefore
    -- agrees with subtraction in Nat, where we can rearrange the test.
    have used_lt := used.toNat_lt
    have bound : maxPairs.toNat = 2 ^ 64 - 1 := rfl
    have fits : used ≤ maxPairs := by
      rw [UInt64.le_iff_toNat_le, bound]
      omega

    -- Replace the remaining capacity with its exact natural value.
    -- The two cases now ask whether this charge fits that capacity.
    simp only [accumulate, List.map_cons, List.sum_cons, UInt64.le_iff_toNat_le,
      UInt64.toNat_sub_of_le _ _ fits, bound]
    split
    · -- The next addition is exact. Grouping it with the prefix
      -- preserves the natural sum required by the induction hypothesis.
      have safe : used.toNat + charge.toNat < 2 ^ 64 := by omega
      rw [ih, UInt64.toNat_add, Nat.mod_eq_of_lt safe, Nat.add_assoc]

    · -- A prefix already exceeds the limit. All later charges are
      -- nonnegative, so none can make the complete sum fit.
      rw [ite_eq_right (by omega)]

/-- The result is the exact mathematical total if it fits, or `none`.
Convert each charge to a natural number *before* summing. -/
theorem totalCharge_eq (charges : List UInt64) :
    totalCharge charges =
      let n := (charges.map UInt64.toNat).sum
      if n < 2 ^ 64 then some n.toUInt64 else none := by
  -- The initial prefix contributes zero to the natural sum.
  simpa [totalCharge] using accumulate_eq 0 charges

/-- A rejected total always exceeds the largest word, and every
oversized total is rejected. -/
theorem totalCharge_none_iff (charges : List UInt64) :
    totalCharge charges = none ↔ 2 ^ 64 ≤ (charges.map UInt64.toNat).sum := by
  -- Only the second branch returns none. Its condition is the
  -- negation of the strict bound in the first branch.
  simp [totalCharge_eq]

end Shikaku.Bytes
