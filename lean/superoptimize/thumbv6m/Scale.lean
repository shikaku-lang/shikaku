import thumbv6m.Arithmetic

/-!
# How does Thumb-1 scale an integer without SMULL?

The [scale probe](../../../superoptimize/thumbv6m/scale.shk) multiplies
the signed high 24 bits and unsigned low byte separately. It doubles
the first product and adds the second divided by 128. Only the low
byte can contribute a fractional part, so the sum equals the full
product rounded down after scaling.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv6m
open Arm
open Saturation (Word clamp)

def scaleCode : List UInt8 :=
  [0xd0,0xb5, 0x02,0xaf, 0xc9,0xb2, 0x02,0x12, 0x4a,0x43, 0xd3,0x0f, 0xd4,0x17, 0x64,0x00,
   0xe3,0x18, 0xc0,0xb2, 0x48,0x43, 0xc1,0x09, 0x52,0x00, 0x00,0x20, 0x51,0x18, 0x58,0x41,
   0xca,0x17, 0x13,0x46, 0x4b,0x40, 0x01,0x24, 0xe4,0x07, 0x5c,0x40, 0x50,0x40, 0x20,0x40,
   0x48,0x40, 0xd0,0xbd]

/-- Let h and l be the high and low partial products. The shifted
sum is 2h + floor(l / 128). Reduce modulo 2^32 for its low word. -/
private theorem low (h l : Word) :
    ((h <<< 1) + (l >>> 7)) =
      (2#64 * h.signExtend 64 + (l >>> 7).signExtend 64).setWidth 32 := by
  apply BitVec.toNat_inj.mp
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_signExtend, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (2#64).toNat = 2 by decide]
  repeat' split
  all_goals omega

/-- Doubling a signed word shifts a replicated sign into the
high word and carries out bit 31. ADCS then adds the carry from
the low-word addition. Expand shifts as products and quotients
and distinguish signs to recover the high word of the sum. -/
private theorem high (h l : Word) :
    ((h.sshiftRight 31 <<< 1) + (h >>> 31)) + carry (h <<< 1) (l >>> 7) =
      ((2#64 * h.signExtend 64 + (l >>> 7).signExtend 64).sshiftRight 32).setWidth 32 := by
  apply BitVec.toNat_inj.mp
  simp only [carry, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_signExtend, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_sshiftRight, BitVec.msb_eq_decide,
    decide_eq_true_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (2#64).toNat = 2 by decide]
  repeat' split
  all_goals omega

/-- The product of two bytes is below 2^16. Its sign is zero,
so LSR and ASR agree when removing the fractional bits. -/
private theorem byteShift (x y : BitVec 8) :
    ((x.setWidth 32 * y.setWidth 32) >>> 7) =
      (x.setWidth 32 * y.setWidth 32).sshiftRight 7 := by
  have small := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sshiftRight,
    BitVec.msb_eq_decide, decide_eq_false (by
      rw [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32),
        BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
      omega)]
  rfl

/-- UXTB and masking select the same eight bits. -/
private theorem byteMask (x : Word) :
    (x.setWidth 8).setWidth 32 = x &&& 255#32 := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32), BitVec.toNat_setWidth, BitVec.toNat_and,
    show (255#32).toNat = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- Reconcile the unsigned low multiply and shift with the
signed operations in the shared split-product expression. -/
private theorem splitProduct (x : Word) (factor : BitVec 8) :
    let h := x.sshiftRight 8 * factor.setWidth 32
    let l := (x.setWidth 8).setWidth 32 * factor.setWidth 32
    2#64 * h.signExtend 64 + (l >>> 7).signExtend 64 = Saturation.scaleSplit x factor := by
  dsimp only [Saturation.scaleSplit]
  rw [byteShift, byteMask, BitVec.ofInt_natCast, BitVec.ofNat_toNat]

theorem scale_correct (r : Regs) :
    framed scaleCode r = some (clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128)) := by
  let x := r 0
  let factor := (r 1).setWidth 8
  let h := x.sshiftRight 8 * factor.setWidth 32
  let l := (x.setWidth 8).setWidth 32 * factor.setWidth 32

  -- ADDS writes the low word into r1. ADCS adds the carry and
  -- the upper half of 2h to a zero in r0, producing the high word.
  let z := (h <<< 1) + (l >>> 7)
  let upper := 0#32 + ((h.sshiftRight 31 <<< 1) + (h >>> 31)) + carry (h <<< 1) (l >>> 7)
  let delta := BitVec.intMin 32 ^^^ (z.sshiftRight 31 ^^^ z)
  change some ((((upper ^^^ z.sshiftRight 31) &&& delta) ^^^ z).toInt) = _

  -- Reassemble the two words, then put the correction and mask
  -- in the order used by the shared split-product theorem.
  dsimp only [z, upper, delta]
  rw [BitVec.zero_add, low h l, high h l, splitProduct x factor,
    BitVec.xor_comm (BitVec.intMin 32), BitVec.xor_comm (BitVec.sshiftRight _ 31),
    BitVec.xor_comm _ (BitVec.setWidth 32 _)]
  exact congrArg some (Saturation.split_xor x factor)

def scaleProbe : Probe where
  name := "thumbv6m/scale"
  code := scaleCode
  Regs := Regs
  result := framed
  expected := fun r => clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128)
  correct := scale_correct

end Superoptimize.Thumbv6m
