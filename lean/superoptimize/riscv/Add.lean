import Probe
import Saturation
import riscv.Instructions

/-!
# Does compressing the sum change its overflow test?

The wrapping sum z overflows exactly when its sign differs from both
inputs. For instance, adding 1 to 2^31 - 1 yields a negative word.
Each body takes the inputs in a0 and a1 and returns the clipped sum in
a0. RV32I puts z on the left of the comparisons. C.XOR on RV32IMAC and
RV64GC overwrites each input with its comparison. Check the entire
register, including the high half on RV64.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV
open Saturation (Word clamp)

/-- For any two words, the full-width instructions produce the clipped
sum. The second XOR with the sign mask occurs after loading MIN, so
reorder the terms before applying the shared saturation rule. -/
theorem fullSum (x y : Word) :
    let z := y + x
    some ((Saturation.addMask x y z &&&
      (z ^^^ BitVec.intMin 32 ^^^ z.sshiftRight 31)) ^^^ z).toInt =
      some (clamp (x.toInt + y.toInt)) := by
  intro z
  rw [BitVec.xor_comm _ z, show z ^^^ BitVec.intMin 32 ^^^ z.sshiftRight 31 =
    z ^^^ z.sshiftRight 31 ^^^ BitVec.intMin 32 by ac_rfl]
  unfold z
  rw [BitVec.add_comm y x]
  exact congrArg some (Saturation.add_xor x y)

def rv32iAddCode : List UInt8 :=
  [0x33, 0x86, 0xa5, 0x00, 0x33, 0x45, 0xa6, 0x00, 0xb3, 0x45, 0xb6, 0x00,
   0xb7, 0x06, 0x00, 0x80, 0x33, 0x75, 0xb5, 0x00, 0x93, 0x55, 0xf6, 0x41,
   0xb3, 0x46, 0xd6, 0x00, 0xb3, 0xc5, 0xb6, 0x00, 0x13, 0x55, 0xf5, 0x41,
   0x33, 0x75, 0xb5, 0x00, 0x33, 0x45, 0xc5, 0x00, 0x67, 0x80, 0x00, 0x00]

/-- The [RV32I sum](../../../superoptimize/rv32i/add.shk) and the
last step of the [RV32I scale](ScaleByte.lean) both use this sequence. -/
theorem rv32i_add_correct (r : Regs 32) :
    run false rv32iAddCode r = some (clamp ((r 10).toInt + (r 11).toInt)) :=
  fullSum (r 10) (r 11)

/-- On the compressed paths a0 and a1 first compare themselves with
a2, which holds z. LUI puts MIN in a3. The two XORs that follow the
AND and the first shift then prepare the correction in a1. -/
private theorem compressedSum (x y : Word) :
    let z := y + x
    some (((((x ^^^ z) &&& (y ^^^ z)).sshiftRight 31) &&&
      (z.sshiftRight 31 ^^^ (BitVec.intMin 32 ^^^ z))) ^^^ z).toInt =
      some (clamp (x.toInt + y.toInt)) := by
  intro z
  rw [BitVec.xor_comm _ z, BitVec.xor_comm x z, BitVec.xor_comm y z,
    show z.sshiftRight 31 ^^^ (BitVec.intMin 32 ^^^ z) =
      z ^^^ z.sshiftRight 31 ^^^ BitVec.intMin 32 by ac_rfl]
  unfold z
  rw [BitVec.add_comm y x]
  exact congrArg some (Saturation.add_xor x y)

def rv32imacAddCode : List UInt8 :=
  [0x33, 0x86, 0xa5, 0x00, 0x31, 0x8d, 0xb1, 0x8d, 0xb7, 0x06, 0x00, 0x80,
   0x6d, 0x8d, 0x93, 0x55, 0xf6, 0x41, 0xb1, 0x8e, 0xb5, 0x8d, 0x7d, 0x85,
   0x6d, 0x8d, 0x31, 0x8d, 0x82, 0x80]

/-- The [RV32IMAC sum](../../../superoptimize/rv32imac/add.shk)
compresses both comparisons without changing the saturation test. -/
theorem rv32imac_add_correct (r : Regs 32) :
    run true rv32imacAddCode r = some (clamp ((r 10).toInt + (r 11).toInt)) :=
  compressedSum (r 10) (r 11)

def rv64gcAddCode : List UInt8 :=
  [0x3b, 0x86, 0xa5, 0x00, 0x31, 0x8d, 0xb1, 0x8d, 0xb7, 0x06, 0x00, 0x80,
   0x6d, 0x8d, 0x9b, 0x55, 0xf6, 0x41, 0xb1, 0x8e, 0xb5, 0x8d, 0x1b, 0x55,
   0xf5, 0x41, 0x6d, 0x8d, 0x31, 0x8d, 0x82, 0x80]

/-- The [RV64GC sum](../../../superoptimize/rv64gc/add.shk) uses
ADDW to form the sum. Both SRAIW instructions sign-extend
their result after discarding bits 63..32. Hence even arbitrary high
bits in the original inputs cannot change either sign mask. -/
theorem rv64gc_add_correct (r : Regs 64) :
    run true rv64gcAddCode r =
      some (clamp (((r 10).setWidth 32).toInt + ((r 11).setWidth 32).toInt)) := by
  let z := (r 11).setWidth 32 + (r 10).setWidth 32
  let w := z.signExtend 64
  let comparisons := (r 10 ^^^ w) &&& (r 11 ^^^ w)
  change some (((((comparisons.setWidth 32).sshiftRight 31).signExtend 64) &&&
    (((w.setWidth 32).sshiftRight 31).signExtend 64 ^^^
      ((BitVec.intMin 32).signExtend 64 ^^^ w))) ^^^ w).toInt = _

  -- First project the comparisons to words. Then pull the common
  -- sign extension outside the remaining bitwise operations.
  unfold comparisons w
  simp only [BitVec.setWidth_and, BitVec.setWidth_xor, low,
    ← BitVec.signExtend_xor, ← BitVec.signExtend_and]
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  exact compressedSum ((r 10).setWidth 32) ((r 11).setWidth 32)

def rv32iAddProbe : Probe where
  name := "rv32i/add"
  code := rv32iAddCode
  Regs := Regs 32
  result := run false
  expected := fun r => clamp ((r 10).toInt + (r 11).toInt)
  correct := rv32i_add_correct

def rv32imacAddProbe : Probe where
  name := "rv32imac/add"
  code := rv32imacAddCode
  Regs := Regs 32
  result := run true
  expected := fun r => clamp ((r 10).toInt + (r 11).toInt)
  correct := rv32imac_add_correct

def rv64gcAddProbe : Probe where
  name := "rv64gc/add"
  code := rv64gcAddCode
  Regs := Regs 64
  result := run true
  expected := fun r => clamp (((r 10).setWidth 32).toInt + ((r 11).setWidth 32).toInt)
  correct := rv64gc_add_correct

end Superoptimize.RiscV
