import arm.Arithmetic

/-!
# When does Thumb-2 provide a saturating add?

Armv7E-M includes the DSP extension. The [add probe](../../../superoptimize/thumbv7em/add.shk)
uses QADD in the space occupied by two 16-bit instructions.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv7em
open Arm

def addCode : List UInt8 :=
  [0x80,0xb5, 0x6f,0x46, 0x81,0xfa, 0x80,0xf0, 0x80,0xbd]

/-- Arm DDI 0403, QADD T1. The first halfword names Rn, the
second Rd and Rm. Restrict operands to r0..r3 to keep the r7 frame
and return address independent of the arithmetic. -/
def addResult (bytes : List UInt8) (r : Regs) : Option Int := do
  let [0x80,0xb5, 0x6f,0x46, a,b,c,d, 0x80,0xbd] := bytes | none
  let first := half a b
  let second := half c d
  let n := first % 16
  let m := second % 16
  let dst := second / 256 % 16
  guard (first / 16 = 0xfa8 ∧ second / 4096 = 15 ∧ second / 16 % 16 = 8)
  guard (n < 4 ∧ m < 4 ∧ dst < 4)
  return (write r dst (qadd (r m) (r n)) 0).toInt

theorem add_correct (r : Regs) :
    addResult addCode r = some (Saturation.clamp ((r 0).toInt + (r 1).toInt)) := by
  exact congrArg some (qadd_correct (r 0) (r 1))

def addProbe : Probe where
  name := "thumbv7em/add"
  code := addCode
  Regs := Regs
  result := addResult
  expected := fun r => Saturation.clamp ((r 0).toInt + (r 1).toInt)
  correct := add_correct

end Superoptimize.Thumbv7em
