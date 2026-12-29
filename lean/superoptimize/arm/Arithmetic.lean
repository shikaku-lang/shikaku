import Arm

/-!
# Which instructions do A32 and Thumb-2 share?

Both encodings offer QADD on cores with the DSP extension. For scaling,
the probes both use SMULL, then assemble a shifted result from two
32-bit words. The proofs below keep the shift instructions separate
so that a missing high bit changes the model.
-/

set_option autoImplicit false

namespace Superoptimize.Arm
open Saturation (Word clamp)

/-- Arm DDI 0597, QADD (A1 and T1). Signed saturation happens
before conversion to a 32-bit destination. Ignore the sticky Q bit. -/
def qadd (x y : Word) : Word :=
  BitVec.ofInt 32 (clamp (x.toInt + y.toInt))

theorem qadd_correct (x y : Word) :
    (qadd x y).toInt = clamp (x.toInt + y.toInt) := by
  rw [qadd, BitVec.toInt_ofInt, clamp, Int.bmod_eq_of_le (by omega) (by omega)]

private def top (p : BitVec 64) : Word := (p.sshiftRight 32).setWidth 32

/-- LSR and ORR combine the upper 25 bits of the low word and
the bottom seven bits of the high word. Compare bits on each
side of the join with bit i + 7 in the original product. -/
private theorem low (p : BitVec 64) :
    (p.setWidth 32 >>> 7 ||| top p <<< 25) = (p.sshiftRight 7).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases fromLow : i < 25
  · simp [top, BitVec.getLsbD_sshiftRight, hi, fromLow, show 7 + i < 32 by omega, show 7 + i < 64 by omega,
      show ¬64 ≤ i by omega]
  · simp [top, BitVec.getLsbD_sshiftRight, hi, fromLow, show ¬7 + i < 32 by omega, show 7 + i < 64 by omega,
      show ¬64 ≤ i by omega,
      show ¬64 ≤ i - 25 by omega, show 32 + (i - 25) = 7 + i by omega]

/-- ASR on the high word contributes either the original bit
at position 32 + 7 + i or copies of bit 63. -/
private theorem high (p : BitVec 64) :
    (top p).sshiftRight 7 = top (p.sshiftRight 7) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [top, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_setWidth,
    BitVec.msb_eq_getLsbD_last]
  by_cases fromHigh : 7 + i < 32
  · simp [hi, fromHigh, show ¬32 ≤ i by omega, show 32 + i < 64 by omega,
      show 32 + (7 + i) < 64 by omega, show ¬64 ≤ 7 + i by omega,
      show ¬64 ≤ i by omega, show ¬64 ≤ 32 + i by omega,
      show 7 + (32 + i) = 32 + (7 + i) by omega]
  · simp [hi, fromHigh, show ¬32 ≤ i by omega, show 32 + i < 64 by omega,
      show ¬7 + (32 + i) < 64 by omega, show ¬64 ≤ i by omega,
      show ¬64 ≤ 32 + i by omega]

/-- SBFX of a single bit at offset six replicates that bit.
LSL by 25 moves it to bit 31 for the later ASR. -/
private theorem sign (x : Word) :
    (x <<< 25).sshiftRight 31 = (x.extractLsb' 6 1).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft]
  by_cases one : i = 0
  · subst i
    simp
  · simp [hi, show ¬32 ≤ i by omega, show ¬31 + i < 32 by omega, show ¬i < 1 by omega]

/-- The low half contributes no bits to the sign after LSR by seven. -/
private theorem loSign (p : BitVec 64) :
    ((p.setWidth 32 >>> 7 ||| top p <<< 25)).sshiftRight 31 =
      (top p <<< 25).sshiftRight 31 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    show ¬7 + (31 + i) < 32 by omega]
  simp

/-- A byte remains nonnegative when widened through a signed word. -/
theorem unsignedFactor (factor : BitVec 8) :
    (factor.setWidth 32).signExtend 64 = BitVec.ofInt 64 factor.toNat := by
  have fits := BitVec.toNat_setWidth_of_le (b := factor) (by decide : 8 ≤ 32)
  have small : 2 * (factor.setWidth 32).toNat < 2^32 := by
    have := factor.isLt
    omega
  rw [BitVec.signExtend, BitVec.toInt_eq_toNat_of_lt small, fits]

/-- The first nine arithmetic operations of the A32 and Thumb-2
scaling probes have the same operands. They leave the candidate in r0,
the bits to flip in r1, and the mask in r2. -/
def wideScale (r : Regs) : Regs :=
  -- UXTB clears the upper bits of the factor before SMULL. Read
  -- both inputs before replacing them with the product halves.
  let r1 := ((r 1).setWidth 8).setWidth 32
  let product := r1.signExtend 64 * (r 0).signExtend 64
  let r0 := product.setWidth 32
  let r1 := top product

  -- SBFX replicates bit 38 of the product, the sign of the new
  -- low word. EOR compares it with the shifted high word.
  let r2 := (r1.extractLsb' 6 1).signExtend 32
  let r0 := r0 >>> 7
  let r2 := r2 ^^^ r1.sshiftRight 7
  let r0 := r0 ||| (r1 <<< 25)

  -- Recreate the same sign from the shifted high word. XOR
  -- with bit 31 selects the endpoint that repairs an overflow.
  let r1 := r1 <<< 25
  let r1 := r0 ^^^ r1.sshiftRight 31
  let r1 := r1 ^^^ BitVec.intMin 32
  write (write (write r 0 r0) 1 r1) 2 r2

/-- The last AND and EOR implement the mask correction. The
encodings use opposite operand orders for these operations. -/
theorem wideScale_correct (r : Regs) :
    let s := wideScale r
    (s 0 ^^^ (s 2 &&& s 1)).toInt = clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128) := by
  let factor := (r 1).setWidth 8
  let p := (factor.setWidth 32).signExtend 64 * (r 0).signExtend 64
  let z := p.setWidth 32 >>> 7 ||| top p <<< 25
  let hi := top p
  change (z ^^^ ((((hi.extractLsb' 6 1).signExtend 32) ^^^ hi.sshiftRight 7) &&&
    (z ^^^ (hi <<< 25).sshiftRight 31 ^^^ BitVec.intMin 32))).toInt = _

  -- Recover the shifted product and the mask in the order used
  -- by the shared clipping theorem. SMULL reads the factor first.
  dsimp only [hi, z]
  rw [← sign, ← loSign p, low, high, BitVec.xor_comm _ (top (p.sshiftRight 7))]
  dsimp only [p]
  rw [unsignedFactor, BitVec.mul_comm]
  exact Saturation.scale_xor (r 0) factor

end Superoptimize.Arm
