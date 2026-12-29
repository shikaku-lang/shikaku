import Probe
import Saturation
import riscv.Instructions

/-!
# Which product bits survive fixed-point scaling?

The input in a0 is a signed 32-bit integer. The factor in a1 is an
unsigned byte. With factor = 255, the input -2^31
produces a product below -2^38. The most negative possible product
is still above -2^39, so 40 signed bits suffice. The RV32IMAC body uses
two instructions to obtain a 64-bit product. The RV64GC body needs only
one. Prove that both return the clipped integer quotient in a0.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV
open Saturation (Word clamp)

/-- At entry, a0 holds a sign-extended input and a1 a zero-extended
factor. All other registers are arbitrary. -/
structure ScaleArgs (width : Nat) where
  x : Word
  factor : BitVec 8
  scratch : Regs width

def ScaleArgs.initial {width : Nat} (s : ScaleArgs width) : Regs width :=
  fun i => if i = 10 then s.x.signExtend width
    else if i = 11 then BitVec.ofInt width s.factor.toNat else s.scratch i

/-- Every unsigned byte is a nonnegative signed 32-bit value,
so a signed product can use this widened operand. -/
private theorem factorWide (factor : BitVec 8) :
    (BitVec.ofInt 32 factor.toNat).signExtend 64 = BitVec.ofInt 64 factor.toNat := by
  have := factor.isLt
  rw [BitVec.signExtend, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

private def upper (p : BitVec 64) : Word := (p.sshiftRight 32).setWidth 32

/-- Output bits 0..24 come from bits 7..31 of the low half. Bits
25..31 come from bits 0..6 of the high half. These ranges are disjoint,
so OR joins the shifted halves without a carry. -/
private theorem join (p : BitVec 64) :
    (p.setWidth 32 >>> 7) ||| (upper p <<< 25) = (p.sshiftRight 7).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  have h64 : ¬ 64 ≤ i := by omega
  by_cases hi : i < 25
  · simp [upper, BitVec.getLsbD_sshiftRight, h, hi, h64,
      show 7 + i < 32 by omega, show 7 + i < 64 by omega]
  · simp [upper, BitVec.getLsbD_sshiftRight, h, hi, h64,
      show ¬ 7 + i < 32 by omega, show 7 + i < 64 by omega,
      show ¬ 64 ≤ i - 25 by omega, show 32 + (i - 25) = 7 + i by omega]

/-- The shifted high half already has bit 31 of the joined word.
Broadcasting that bit independently of the OR gives the same mask. -/
private theorem sign (p : BitVec 64) :
    (upper p <<< 25).sshiftRight 31 = ((p.sshiftRight 7).setWidth 32).sshiftRight 31 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [upper, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]

  -- Position zero reads bit 31 directly. Every other position
  -- receives a copy of that bit from sign extension.
  by_cases hi : i = 0
  · subst i
    simp
  · simp [show ¬ 31 + i < 32 by omega]

/-- Moving the high half down first preserves bit 63 as the sign.
Both orders read product bit 39 + i, replicating bit 63 beyond it. -/
private theorem scaledUpper (p : BitVec 64) :
    (upper p).sshiftRight 7 = upper (p.sshiftRight 7) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [upper, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_setWidth]
  have h64 : ¬ 64 ≤ i := by omega
  have h32 : ¬ 32 ≤ i := by omega
  have hsum : ¬ 64 ≤ 32 + i := by omega
  by_cases hi : 7 + i < 32
  · simp [h, hi, h64, h32, hsum, show ¬ 64 ≤ 7 + i by omega,
      show 32 + i < 64 by omega, show 32 + (7 + i) = 7 + (32 + i) by omega,
      show 7 + (32 + i) < 64 by omega]
  · simp [h, hi, h64, h32, hsum,
      show 32 + i < 64 by omega, show ¬ 7 + (32 + i) < 64 by omega]

/-- After combining the halves, a2 holds the low word and a0 the upper
word of the scaled product. XOR with a1 compares each upper bit with
the expected sign. The other XORs form the distance to the endpoint. -/
private theorem fromHalves (p : BitVec 64) :
    let z := (p.setWidth 32 >>> 7) ||| (upper p <<< 25)
    let t := (upper p <<< 25).sshiftRight 31
    (((upper p).sshiftRight 7 ^^^ t) &&& (t ^^^ z ^^^ BitVec.intMin 32)) ^^^ z =
      Saturation.xor ((p.sshiftRight 7).setWidth 32) (Saturation.narrowMask (p.sshiftRight 7)) := by
  dsimp only
  rw [join, sign, scaledUpper, BitVec.xor_comm _ ((p.sshiftRight 7).setWidth 32),
    BitVec.xor_comm _ ((p.sshiftRight 7).setWidth 32)]
  rfl

def rv32imacScaleCode : List UInt8 :=
  [0x33, 0x86, 0xa5, 0x02, 0x33, 0x95, 0xa5, 0x02, 0x93, 0x15, 0x95, 0x01,
   0x1d, 0x82, 0x4d, 0x8e, 0x1d, 0x85, 0xfd, 0x85, 0xb3, 0xc6, 0xc5, 0x00,
   0x37, 0x07, 0x00, 0x80, 0x2d, 0x8d, 0xb9, 0x8e, 0x75, 0x8d, 0x31, 0x8d,
   0x82, 0x80]

/-- In the [RV32IMAC probe](../../../superoptimize/rv32imac/scale.shk),
MUL and MULH read the same original operands before a0 is overwritten. -/
theorem rv32imac_scale_correct (s : ScaleArgs 32) :
    run true rv32imacScaleCode s.initial =
      some (clamp (s.x.toInt * s.factor.toNat / 128)) := by
  let p := (BitVec.ofInt 32 s.factor.toNat).signExtend 64 *
    (s.x.signExtend 32).signExtend 64
  let z := (p.setWidth 32 >>> 7) ||| (upper p <<< 25)
  let t := (upper p <<< 25).sshiftRight 31
  change some ((((upper p).sshiftRight 7 ^^^ t) &&& (t ^^^ z ^^^ BitVec.intMin 32)) ^^^ z).toInt = _

  -- Reassemble the halves. Widen a1 losslessly and commute the
  -- factors to match the shared mathematical scaling specification.
  unfold t z
  rw [fromHalves]
  unfold p
  rw [factorWide, BitVec.signExtend_eq, BitVec.mul_comm]
  exact congrArg some (Saturation.scale_xor s.x s.factor)

/-- SRLI and SRAI by 32 differ only above the returned word. Both
leave bit 32 + i in position i for every i below 32. -/
private theorem logicalUpper (q : BitVec 64) :
    (q >>> 32).setWidth 32 = (q.sshiftRight 32).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp [BitVec.getLsbD_sshiftRight, h, show ¬ 64 ≤ i by omega, show 32 + i < 64 by omega]

def rv64gcScaleCode : List UInt8 :=
  [0x33, 0x85, 0xa5, 0x02, 0x1d, 0x85, 0xb7, 0x05, 0x00, 0x80, 0x13, 0x56,
   0x05, 0x02, 0x9b, 0x56, 0xf5, 0x41, 0xa9, 0x8d, 0x35, 0x8e, 0xb5, 0x8d,
   0xf1, 0x8d, 0x2d, 0x8d, 0x82, 0x80]

/-- The Rust function returns i32. Observe bits 31..0 of a0. For
example, with factor = 128, the input -1 returns 0x00000000ffffffff, so
this body does not guarantee a sign-extended register. -/
def scaleResult (bytes : List UInt8) (s : ScaleArgs 64) : Option Int :=
  (execute true bytes s.initial).map fun z => (z.setWidth 32).toInt

/-- In the [RV64GC probe](../../../superoptimize/rv64gc/scale.shk),
SRLI extracts the upper half of the scaled product. SRAIW
broadcasts the sign of its low half. Only the low 32 bits of their
XOR select which bits of the result to correct. -/
theorem rv64gc_scale_correct (s : ScaleArgs 64) :
    scaleResult rv64gcScaleCode s = some (clamp (s.x.toInt * s.factor.toNat / 128)) := by
  let q := (BitVec.ofInt 64 s.factor.toNat * s.x.signExtend 64).sshiftRight 7
  let t := ((q.setWidth 32).sshiftRight 31).signExtend 64
  change some ((q ^^^ (((BitVec.intMin 32).signExtend 64 ^^^ q ^^^ t) &&&
    ((q >>> 32) ^^^ t))).setWidth 32).toInt = _

  -- Project to the returned word first. SRLI now agrees with the
  -- arithmetic shift in narrowMask, leaving only operand order.
  unfold t
  simp only [BitVec.setWidth_xor, BitVec.setWidth_and, low, logicalUpper]
  rw [BitVec.and_comm, show BitVec.intMin 32 ^^^ q.setWidth 32 ^^^ (q.setWidth 32).sshiftRight 31 =
    q.setWidth 32 ^^^ (q.setWidth 32).sshiftRight 31 ^^^ BitVec.intMin 32 by ac_rfl]
  unfold q
  rw [BitVec.mul_comm]
  exact congrArg some (Saturation.scale_xor s.x s.factor)

def rv32imacScaleProbe : Probe where
  name := "rv32imac/scale"
  code := rv32imacScaleCode
  Regs := ScaleArgs 32
  result := fun bytes s => run true bytes s.initial
  expected := fun s => clamp (s.x.toInt * s.factor.toNat / 128)
  correct := rv32imac_scale_correct

def rv64gcScaleProbe : Probe where
  name := "rv64gc/scale"
  code := rv64gcScaleCode
  Regs := ScaleArgs 64
  result := scaleResult
  expected := fun s => clamp (s.x.toInt * s.factor.toNat / 128)
  correct := rv64gc_scale_correct

end Superoptimize.RiscV
