import Probe
import Subtract
import riscv.Instructions

/-!
# Does a compressed subtraction preserve both sign comparisons?

For MIN - 1 the wrapped result is MAX. The two XORs must compare
MIN with 1 and with MAX, before a0 loses the original minuend.
Decode the three complete bodies. Only the result in a0 is observed,
including the sign extension of SUBW and SRAIW on RV64.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV
open Saturation (Word clamp)

/-- The RV32I sequence forms the correction in the opposite order
from the Rust expression. Reorder the comparisons and endpoint bits
without commuting the subtraction itself. -/
theorem fullDifference (x y : Word) :
    let z := x - y
    some (((((z ^^^ x) &&& (y ^^^ x)).sshiftRight 31) &&&
      (z ^^^ BitVec.intMin 32 ^^^ z.sshiftRight 31)) ^^^ z).toInt =
      some (clamp (x.toInt - y.toInt)) := by
  intro z
  rw [BitVec.xor_comm _ z, BitVec.xor_comm z x, BitVec.xor_comm y x,
    show z ^^^ BitVec.intMin 32 ^^^ z.sshiftRight 31 =
      z ^^^ z.sshiftRight 31 ^^^ BitVec.intMin 32 by ac_rfl]
  exact congrArg some (Saturation.sub_xor x y)

def rv32iSubtractCode : List UInt8 :=
  [0x33, 0x06, 0xb5, 0x40, 0xb3, 0xc5, 0xa5, 0x00, 0x33, 0x45, 0xa6, 0x00,
   0xb7, 0x06, 0x00, 0x80, 0x33, 0x75, 0xb5, 0x00, 0x93, 0x55, 0xf6, 0x41,
   0xb3, 0x46, 0xd6, 0x00, 0xb3, 0xc5, 0xb6, 0x00, 0x13, 0x55, 0xf5, 0x41,
   0x33, 0x75, 0xb5, 0x00, 0x33, 0x45, 0xc5, 0x00, 0x67, 0x80, 0x00, 0x00]

/-- The [RV32I difference](../../../superoptimize/rv32i/subtract.shk)
returns the clamped subtraction for every incoming register file. -/
theorem rv32i_subtract_correct (r : Regs 32) :
    run false rv32iSubtractCode r = some (clamp ((r 10).toInt - (r 11).toInt)) :=
  fullDifference (r 10) (r 11)

/-- C.XOR overwrites its first source. Thus the comparison of the
minuend with the difference, and both endpoint XORs, reverse the
order in the full-width instructions. -/
private theorem compressedDifference (x y : Word) :
    let z := x - y
    some (((((x ^^^ z) &&& (y ^^^ x)).sshiftRight 31) &&&
      (z.sshiftRight 31 ^^^ (BitVec.intMin 32 ^^^ z))) ^^^ z).toInt =
      some (clamp (x.toInt - y.toInt)) := by
  intro z
  rw [BitVec.xor_comm (z.sshiftRight 31), BitVec.xor_comm (BitVec.intMin 32) z,
      BitVec.xor_comm x z]
  exact fullDifference x y

def rv32imacSubtractCode : List UInt8 :=
  [0x33, 0x06, 0xb5, 0x40, 0xa9, 0x8d, 0x31, 0x8d, 0xb7, 0x06, 0x00, 0x80,
   0x6d, 0x8d, 0x93, 0x55, 0xf6, 0x41, 0xb1, 0x8e, 0xb5, 0x8d, 0x7d, 0x85,
   0x6d, 0x8d, 0x31, 0x8d, 0x82, 0x80]

/-- The [RV32IMAC difference](../../../superoptimize/rv32imac/subtract.shk)
uses compressed comparisons and a compressed mask shift. -/
theorem rv32imac_subtract_correct (r : Regs 32) :
    run true rv32imacSubtractCode r = some (clamp ((r 10).toInt - (r 11).toInt)) :=
  compressedDifference (r 10) (r 11)

def rv64gcSubtractCode : List UInt8 :=
  [0x3b, 0x06, 0xb5, 0x40, 0xa9, 0x8d, 0x31, 0x8d, 0xb7, 0x06, 0x00, 0x80,
   0x6d, 0x8d, 0x9b, 0x55, 0xf6, 0x41, 0xb1, 0x8e, 0xb5, 0x8d, 0x1b, 0x55,
   0xf5, 0x41, 0x6d, 0x8d, 0x31, 0x8d, 0x82, 0x80]

/-- The [RV64GC difference](../../../superoptimize/rv64gc/subtract.shk)
uses 64-bit comparisons. SRAIW discards their high bits, so arbitrary
upper halves of both inputs give the same sign-extended result. -/
theorem rv64gc_subtract_correct (r : Regs 64) :
    run true rv64gcSubtractCode r =
      some (clamp (((r 10).setWidth 32).toInt - ((r 11).setWidth 32).toInt)) := by
  let z := (r 10).setWidth 32 - (r 11).setWidth 32
  let w := z.signExtend 64
  let comparisons := (r 10 ^^^ w) &&& (r 11 ^^^ r 10)
  change some (((((comparisons.setWidth 32).sshiftRight 31).signExtend 64) &&&
    (((w.setWidth 32).sshiftRight 31).signExtend 64 ^^^
      ((BitVec.intMin 32).signExtend 64 ^^^ w))) ^^^ w).toInt = _

  -- Project the full-register comparisons to words. All operands
  -- of the final correction now have a common sign extension.
  unfold comparisons w
  simp only [BitVec.setWidth_and, BitVec.setWidth_xor, low,
    ← BitVec.signExtend_xor, ← BitVec.signExtend_and]
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  exact compressedDifference ((r 10).setWidth 32) ((r 11).setWidth 32)

def rv32iSubtractProbe : Probe where
  name := "rv32i/subtract"
  code := rv32iSubtractCode
  Regs := Regs 32
  result := run false
  expected := fun r => clamp ((r 10).toInt - (r 11).toInt)
  correct := rv32i_subtract_correct

def rv32imacSubtractProbe : Probe where
  name := "rv32imac/subtract"
  code := rv32imacSubtractCode
  Regs := Regs 32
  result := run true
  expected := fun r => clamp ((r 10).toInt - (r 11).toInt)
  correct := rv32imac_subtract_correct

def rv64gcSubtractProbe : Probe where
  name := "rv64gc/subtract"
  code := rv64gcSubtractCode
  Regs := Regs 64
  result := run true
  expected := fun r => clamp (((r 10).setWidth 32).toInt - ((r 11).setWidth 32).toInt)
  correct := rv64gc_subtract_correct

end Superoptimize.RiscV
