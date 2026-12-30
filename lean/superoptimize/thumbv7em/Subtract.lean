import arm.Subtract

/-!
# Where does the minuend appear in Thumb-2?

In the [Armv7E-M probe](../../../superoptimize/thumbv7em/subtract.shk)
the first halfword of QSUB names the subtrahend. The second names
both the minuend and destination. They can coincide because the
instruction reads both sources before replacing its destination.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv7em
open Arm
open Saturation (clamp)

def subtractCode : List UInt8 :=
  [0x80,0xb5, 0x6f,0x46, 0x81,0xfa, 0xa0,0xf0, 0x80,0xbd]

/-- Arm DDI 0403, QSUB T1. The nibble 0xa in the second halfword
selects subtraction. Verify PUSH, MOV, and POP around it and exclude
the frame and return address from the arithmetic. -/
def subtractResult (bytes : List UInt8) (r : Regs) : Option Int := do
  let [0x80,0xb5, 0x6f,0x46, a,b,c,d, 0x80,0xbd] := bytes | none
  let first := half a b
  let second := half c d
  let n := first % 16
  let m := second % 16
  let dst := second / 256 % 16
  guard (first / 16 = 0xfa8 ∧ second / 4096 = 15 ∧ second / 16 % 16 = 10)
  guard (n < 4 ∧ m < 4 ∧ dst < 4)
  return (write r dst (qsub (r m) (r n)) 0).toInt

/-- The T32 encoding selects the same signed difference as A32. -/
theorem subtract_correct (r : Regs) :
    subtractResult subtractCode r = some (clamp ((r 0).toInt - (r 1).toInt)) :=
  congrArg some (qsub_correct (r 0) (r 1))

def subtractProbe : Probe where
  name := "thumbv7em/subtract"
  code := subtractCode
  Regs := Regs
  result := subtractResult
  expected := fun r => clamp ((r 0).toInt - (r 1).toInt)
  correct := subtract_correct

end Superoptimize.Thumbv7em
