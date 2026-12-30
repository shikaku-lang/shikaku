import Arm

/-!
# Does QSUB subtract in the right order?

For 0 minus MIN the result is MAX. Reversing the operands produces MIN.
The [A32 probe](../../../superoptimize/arm/subtract.shk) must therefore
connect the first register to the minuend, even though the second one
occupies a higher field in the instruction.
-/

set_option autoImplicit false

namespace Superoptimize.Arm
open Saturation (Word clamp)

/-- Both A32 and Thumb-2 subtract in signed arithmetic and clip
before writing the result. The clipped value fits in the register,
so reading it back as a signed integer changes nothing. -/
theorem qsub_correct (x y : Word) :
    (qsub x y).toInt = clamp (x.toInt - y.toInt) := by
  rw [qsub, BitVec.toInt_ofInt, clamp, Int.bmod_eq_of_le (by omega) (by omega)]

def subtractCode : List UInt8 :=
  [0x00,0x48,0x2d,0xe9, 0x0d,0xb0,0xa0,0xe1, 0x50,0x00,0x21,0xe1, 0x00,0x88,0xbd,0xe8]

/-- Arm DDI 0406, QSUB A1. Restrict the three registers to r0..r3,
which PUSH, MOV r11, sp, and POP leave untouched. Check the AL
condition and the fixed bits on both sides of the destination. -/
def subtractResult (bytes : List UInt8) (r : Regs) : Option Int := do
  let [0x00,0x48,0x2d,0xe9, 0x0d,0xb0,0xa0,0xe1, a,b,c,d, 0x00,0x88,0xbd,0xe8] := bytes | none
  let insn := half a b + 2^16 * half c d
  let m := insn % 16
  let n := insn / 2^16 % 16
  let dst := insn / 2^12 % 16
  guard (insn / 2^20 = 0xe12 ∧ insn / 16 % 256 = 5)
  guard (m < 4 ∧ n < 4 ∧ dst < 4)
  return (write r dst (qsub (r m) (r n)) 0).toInt

/-- The recorded operands select r0 minus r1 for all incoming words. -/
theorem subtract_correct (r : Regs) :
    subtractResult subtractCode r = some (clamp ((r 0).toInt - (r 1).toInt)) :=
  congrArg some (qsub_correct (r 0) (r 1))

def subtractProbe : Probe where
  name := "arm/subtract"
  code := subtractCode
  Regs := Regs
  result := subtractResult
  expected := fun r => clamp ((r 0).toInt - (r 1).toInt)
  correct := subtract_correct

end Superoptimize.Arm
