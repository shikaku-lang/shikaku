import Probe
import Subtract
import riscv.Instructions

/-!
# Does a compressed subtraction preserve both sign comparisons?

For MIN - 1 the wrapped result is MAX. The two XORs must compare
MIN with 1 and with MAX, before a0 loses the original minuend.
Decode the complete bodies, including the sign extension of SUBW and
SRAIW on RV64. The shorter RV32IMAC blend saves the minuend first.
Its branch reveals whether subtraction overflows, so use it under a
constant-time policy only when both operands are public.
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

def rv32imacSubtractSizeCode : List UInt8 :=
  [0x2a,0x86, 0x0d,0x8d, 0xb1,0x8d, 0x29,0x8e, 0xf1,0x8d,
   0x63,0xd6,0x05,0x00, 0x7d,0x85, 0xb7,0x05,0x00,0x80, 0x2e,0x95, 0x82,0x80]

/-- The five compressed instructions leave the overflow bit in the
sign of a1. Either input alone can affect that bit. For example, MIN
minus 1 overflows, but neither MIN minus 0 nor 0 minus 1 does. -/
theorem rv32imac_subtract_size_overflow (r : Regs 32) :
    (compressedBlock (rv32imacSubtractSizeCode.take 10) r).map (fun s => (s 11).msb) =
      some ((r 10).ssubOverflow (r 11)) := by
  -- C.MV preserves x before C.SUB forms z. The two C.XORs and
  -- C.AND test that both y and z differ in sign from x.
  let x := r 10
  let y := r 11
  change some (((y ^^^ x) &&& (x ^^^ (x - y))).msb) = some (x.ssubOverflow y)
  rw [BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor, BitVec.ssubOverflow_eq]
  cases x.msb <;> cases y.msb <;> cases (x - y).msb <;> decide

/-- Decode the one permitted branch, BGE a1, x0, +12. Bits 4..1 of
the B-immediate are 6 and its higher bits are zero. The branch target
is therefore 12 bytes from the start of the four-byte instruction,
eight bytes past the start of the fallthrough block. Both paths must
reach a return with no trailing data. Keep the branch decision beside
the result so the disclosure and value proofs observe the same run. -/
def rv32imacSubtractSizeExec (bytes : List UInt8) (r : Regs 32) : Option (Bool × Int) := do
  let s ← compressedBlock (bytes.take 10) r
  let 0x63 :: 0xd6 :: 0x05 :: 0x00 :: tail := bytes.drop 10 | none
  let taken := !(s 11).msb
  let result := if taken then run true (tail.drop 8) s else run true tail s
  result.map fun value => (taken, value)

/-- The [size probe](../../../superoptimize/rv32imac/subtract_size.shk)
returns the unmodified difference when the branch is taken. The other
path adds MIN to the arithmetic sign mask, giving MIN for a wrapped
nonnegative difference and MAX for a wrapped negative difference. -/
theorem rv32imac_subtract_size_exec (r : Regs 32) :
    rv32imacSubtractSizeExec rv32imacSubtractSizeCode r =
      some (!((r 10).ssubOverflow (r 11)), clamp ((r 10).toInt - (r 11).toInt)) := by
  let x := r 10
  let y := r 11
  let z := x - y
  let comparisons := (y ^^^ x) &&& (x ^^^ z)
  change (if !comparisons.msb then some z.toInt
    else some (z.sshiftRight 31 + BitVec.intMin 32).toInt).map (fun v => (!comparisons.msb, v)) =
      some (!(x.ssubOverflow y), clamp (x.toInt - y.toInt))

  -- BGE skips the correction for a nonnegative comparison word.
  -- On the other path C.ADD flips just the most significant bit
  -- because adding 2^31 wraps modulo 2^32.
  have flag : comparisons.msb = x.ssubOverflow y :=
    Option.some.inj (rv32imac_subtract_size_overflow r)
  have limit : z.sshiftRight 31 + BitVec.intMin 32 = Saturation.endpoint z := by
    rw [Saturation.endpoint, Saturation.sign]
    split <;> decide
  rw [flag, limit, ← Saturation.sub_overflow]
  cases x.ssubOverflow y <;> rfl

/-- The return-value probe ignores which path supplied the answer. -/
def rv32imacSubtractSizeResult (bytes : List UInt8) (r : Regs 32) : Option Int :=
  (rv32imacSubtractSizeExec bytes r).map Prod.snd

theorem rv32imac_subtract_size_correct (r : Regs 32) :
    rv32imacSubtractSizeResult rv32imacSubtractSizeCode r =
      some (clamp ((r 10).toInt - (r 11).toInt)) := by
  rw [rv32imacSubtractSizeResult, rv32imac_subtract_size_exec]
  rfl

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

def rv32imacSubtractSizeProbe : Probe where
  name := "rv32imac/subtract_size"
  code := rv32imacSubtractSizeCode
  Regs := Regs 32
  result := rv32imacSubtractSizeResult
  expected := fun r => clamp ((r 10).toInt - (r 11).toInt)
  correct := rv32imac_subtract_size_correct

def rv64gcSubtractProbe : Probe where
  name := "rv64gc/subtract"
  code := rv64gcSubtractCode
  Regs := Regs 64
  result := run true
  expected := fun r => clamp (((r 10).setWidth 32).toInt - ((r 11).setWidth 32).toInt)
  correct := rv64gc_subtract_correct

end Superoptimize.RiscV
