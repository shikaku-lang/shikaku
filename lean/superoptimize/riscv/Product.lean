import Product
import riscv.ProductLoop

/-!
# Can both RISC-V multiplier widths recover the same correction?

Both operands arrive sign-extended. With x = MIN and the coefficient
equal to -1, the scaled value is 2^31. Its high word is zero but the
sign of the low word is one. XOR with a mask of this disagreement
produces MAX. For every other input pair, the two signs agree.

RV32IMAC computes both halves with MUL and MULH. RV64GC uses a single
MUL and observes the low 32 bits of the return register. The
[base ISA loop](ProductLoop.lean) obtains the same result by averaging.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV
open Saturation (Word clamp)
open Product (high join upper lowSign broadcast sxth)

/-- Only the two argument registers are constrained. The factor has
16 or 32 signed bits, extended to the register width at the call. -/
structure ProductArgs (width bits : Nat) where
  x : Word
  y : BitVec bits
  scratch : Regs width

def ProductArgs.initial {width bits : Nat} (s : ProductArgs width bits) : Regs width :=
  fun i => if i = 10 then s.x.signExtend width
    else if i = 11 then s.y.signExtend width else s.scratch i

def rv32imacProduct15Code : List UInt8 :=
  [0x33,0x86,0xa5,0x02, 0x33,0x95,0xa5,0x02, 0x93,0x15,0x15,0x01, 0x3d,0x82,
   0x4d,0x8e, 0x3d,0x85, 0xfd,0x85, 0x31,0x8d, 0x2d,0x8d, 0x82,0x80]

/-- The [15-bit shift](../../../superoptimize/rv32imac/product15.shk)
takes bits 31..15 from the low product and bits 14..0 from its
high half. Bit 14 of that half is the new low word's sign. -/
theorem rv32imac_product15_correct (s : ProductArgs 32 16) :
    run true rv32imacProduct15Code s.initial =
      some (clamp (s.x.toInt * s.y.toInt / 32768)) := by
  let p := (s.y.signExtend 32).signExtend 64 * (s.x.signExtend 32).signExtend 64
  let z := (p.setWidth 32 >>> 15) ||| (high p <<< 17)
  let sign := (high p <<< 17).sshiftRight 31
  change some (((high p).sshiftRight 15 ^^^ z ^^^ sign).toInt) = _

  -- The two compressed XORs apply the high quotient before the
  -- sign mask. Reorder them to isolate the correction in narrowMask.
  unfold z sign p
  rw [sxth, BitVec.signExtend_eq, BitVec.mul_comm, lowSign _ 15 (by decide) (by decide),
    join _ 15 (by decide), upper, BitVec.xor_comm _ (((_ : BitVec 64).sshiftRight 15).setWidth 32),
    BitVec.xor_assoc]
  exact congrArg some (Saturation.product15_mask s.x s.y)

def rv32imacProduct31Code : List UInt8 :=
  [0x33,0x96,0xa5,0x02, 0x33,0x85,0xa5,0x02, 0x93,0x15,0x16,0x00, 0x7d,0x81,
   0x2d,0x8e, 0x4d,0x8d, 0x7d,0x86, 0x31,0x8d, 0x82,0x80]

/-- The [31-bit shift](../../../superoptimize/rv32imac/product31.shk)
uses bit 31 of the low product and bits 30..0 of its high half. One
XOR compares the top two product bits before the shift broadcasts
their disagreement. -/
theorem rv32imac_product31_correct (s : ProductArgs 32 32) :
    run true rv32imacProduct31Code s.initial =
      some (clamp (s.x.toInt * s.y.toInt / 2147483648)) := by
  let p := (s.y.signExtend 32).signExtend 64 * (s.x.signExtend 32).signExtend 64
  let z := (p.setWidth 32 >>> 31) ||| (high p <<< 1)
  change some ((z ^^^ (high p ^^^ (high p <<< 1)).sshiftRight 31).toInt) = _

  -- Distribute the arithmetic shift across XOR. Each term now
  -- computes one of the two sign words used by the shared rule.
  unfold z p
  rw [BitVec.signExtend_eq, BitVec.signExtend_eq, BitVec.mul_comm, broadcast,
    lowSign _ 31 (by decide) (by decide), join _ 31 (by decide), upper]
  exact congrArg some (Saturation.product31_mask s.x s.y)

/-- A Rust i32 observes bits 31..0. As in the unsigned-byte scaling
probe, the upper bits of a0 need not sign-extend that word. -/
def productResult {bits : Nat} (bytes : List UInt8) (s : ProductArgs 64 bits) : Option Int :=
  (execute true bytes s.initial).map fun z => (z.setWidth 32).toInt

/-- For output index i < 32, both shifts read bit 32+i. Logical
zero-fill therefore has no effect on the returned word. -/
private theorem upperWord (q : BitVec 64) :
    (q >>> 32).setWidth 32 = (q.sshiftRight 32).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp [BitVec.getLsbD_sshiftRight, h, show ¬64 ≤ i by omega, show 32 + i < 64 by omega]

def rv64gcProduct15Code : List UInt8 :=
  [0x33,0x85,0xa5,0x02, 0x3d,0x85, 0x93,0x55,0x05,0x02, 0x1b,0x56,0xf5,0x41,
   0x2d,0x8d, 0x31,0x8d, 0x82,0x80]

/-- In the [15-bit shift](../../../superoptimize/rv64gc/product15.shk),
SRLI extracts the high quotient and SRAIW replicates bit 31. -/
theorem rv64gc_product15_correct (s : ProductArgs 64 16) :
    productResult rv64gcProduct15Code s =
      some (clamp (s.x.toInt * s.y.toInt / 32768)) := by
  let q := (s.y.signExtend 64 * s.x.signExtend 64).sshiftRight 15
  let sign := ((q.setWidth 32).sshiftRight 31).signExtend 64
  change some ((q ^^^ (q >>> 32) ^^^ sign).setWidth 32).toInt = _
  unfold sign q
  rw [BitVec.mul_comm, BitVec.setWidth_xor, BitVec.setWidth_xor,
    low, upperWord, BitVec.xor_assoc]
  exact congrArg some (Saturation.product15_mask s.x s.y)

/-- Distribute the second shift over XOR in the Q31 body. The shifted
sign-extended word contributes its bit 31 in every output position. -/
private theorem shiftedSign (p : BitVec 64) (a : Word) :
    ((p ^^^ a.signExtend 64).sshiftRight 31).setWidth 32 =
      (p.sshiftRight 31).setWidth 32 ^^^ a.sshiftRight 31 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_xor,
    BitVec.getLsbD_signExtend]
  simp [h,
    show 31 + i < 64 by omega, show ¬32 ≤ i by omega, show ¬64 ≤ i by omega]

def rv64gcProduct31Code : List UInt8 :=
  [0x33,0x85,0xa5,0x02, 0x93,0x55,0xf5,0x41, 0x1b,0x86,0x05,0x00,
   0x31,0x8d, 0x81,0x91, 0x7d,0x85, 0x2d,0x8d, 0x82,0x80]

/-- In the [31-bit shift](../../../superoptimize/rv64gc/product31.shk),
SEXT.W sign-extends the low quotient before the second SRAI. -/
theorem rv64gc_product31_correct (s : ProductArgs 64 32) :
    productResult rv64gcProduct31Code s =
      some (clamp (s.x.toInt * s.y.toInt / 2147483648)) := by
  let p := s.y.signExtend 64 * s.x.signExtend 64
  let q := p.sshiftRight 31
  change some (((p ^^^ (q.setWidth 32).signExtend 64).sshiftRight 31 ^^^
    (q >>> 32)).setWidth 32).toInt = _
  unfold q p
  rw [BitVec.mul_comm, BitVec.setWidth_xor, shiftedSign, upperWord,
    BitVec.xor_assoc, BitVec.xor_comm ((_ : Word).sshiftRight 31)]
  exact congrArg some (Saturation.product31_mask s.x s.y)

def rv32imacProduct15Probe : Probe where
  name := "rv32imac/product15"
  code := rv32imacProduct15Code
  Regs := ProductArgs 32 16
  result := fun bytes s => run true bytes s.initial
  expected := fun s => clamp (s.x.toInt * s.y.toInt / 32768)
  correct := rv32imac_product15_correct

def rv32imacProduct31Probe : Probe where
  name := "rv32imac/product31"
  code := rv32imacProduct31Code
  Regs := ProductArgs 32 32
  result := fun bytes s => run true bytes s.initial
  expected := fun s => clamp (s.x.toInt * s.y.toInt / 2147483648)
  correct := rv32imac_product31_correct

def rv64gcProduct15Probe : Probe where
  name := "rv64gc/product15"
  code := rv64gcProduct15Code
  Regs := ProductArgs 64 16
  result := productResult
  expected := fun s => clamp (s.x.toInt * s.y.toInt / 32768)
  correct := rv64gc_product15_correct

def rv64gcProduct31Probe : Probe where
  name := "rv64gc/product31"
  code := rv64gcProduct31Code
  Regs := ProductArgs 64 32
  result := productResult
  expected := fun s => clamp (s.x.toInt * s.y.toInt / 2147483648)
  correct := rv64gc_product31_correct

end Superoptimize.RiscV
