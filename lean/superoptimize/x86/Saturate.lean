import x86.WordOps
import Saturation

/-!
# Why do both x86 backends add 0x80000000 before clipping?

With wrapping addition, MAX + 1 gives MIN. SAR by 31 produces -1, and adding
0x80000000 gives MAX. Fixed-point scaling uses that same ADD
to toggle the top bit of a correction. Check both uses independently
of where the caller passes the inputs.

See Intel SDM, volume 2, ADD, SAR, and CMOVO. Model signed overflow
as OF set exactly when the mathematical sum is out of range. Assume
normal execution and observe only the low 32 bits of the result.
-/

set_option autoImplicit false

namespace Superoptimize.X86
open Saturation (Word clamp)

/-- Adding a word containing only bit 31 flips that bit. No carry
can enter any of the 32 positions because all lower addend bits are
zero. A carry out of bit 31 falls outside the returned word. -/
theorem add_top (x : Word) :
    x + BitVec.intMin 32 = x ^^^ BitVec.intMin 32 := by
  have clear (i : Nat) (lt : i < 32) : BitVec.carry i x (BitVec.intMin 32) false = false := by
    induction i with
    | zero => exact BitVec.carry_zero
    | succ i ih =>
      rw [BitVec.carry_succ, ih (by omega), BitVec.getLsbD_intMin,
        decide_eq_false (by omega)]
      cases x.getLsbD i <;> rfl

  -- With every incoming carry cleared, the sum and XOR agree bitwise.
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [BitVec.getLsbD_add lt, clear i lt, BitVec.getLsbD_xor]
  simp

/-- The two CMOV encodings choose the same value. On overflow the
wrapped sum has the opposite sign from the mathematical sum. -/
theorem cmov_add (x y : Word) :
    (if x.saddOverflow y then (x + y).sshiftRight 31 + BitVec.intMin 32
     else x + y).toInt = clamp (x.toInt + y.toInt) := by
  -- Convert the final addition into the XOR in the shared endpoint.
  rw [add_top]
  exact Saturation.add_overflow x y

/-- On both architectures the scaling correction XORs the high word
with the sign of the low word. The mask can then retain exactly
the bits in which the low word differs from its saturation limit. -/
theorem finish_scale (x : Word) (factor : BitVec 8) :
    let q := Saturation.scale x factor
    let lo := q.setWidth 32
    let hi := (q.sshiftRight 32).setWidth 32
    let sign := lo.sshiftRight 31
    (lo ^^^ (((sign ^^^ lo) + BitVec.intMin 32) &&& (hi ^^^ sign))).toInt =
      clamp (x.toInt * factor.toNat / 128) := by
  -- The remaining difference from the common XOR correction is
  -- operand order. Both AND and XOR commute on words.
  dsimp only
  rw [add_top, BitVec.and_comm, BitVec.xor_comm (BitVec.sshiftRight _ 31)]
  exact Saturation.scale_xor x factor

end Superoptimize.X86
