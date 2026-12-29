import arm.Arithmetic

/-!
# How many instructions does saturating addition need on Armv7-A?

The [add probe](../../../superoptimize/arm/add.shk) has a single
arithmetic instruction between frame setup and return. QADD reads
the original arguments and clips their sum in hardware.
-/

set_option autoImplicit false

namespace Superoptimize.Arm

def addCode : List UInt8 :=
  [0x00,0x48,0x2d,0xe9, 0x0d,0xb0,0xa0,0xe1, 0x50,0x00,0x01,0xe1, 0x00,0x88,0xbd,0xe8]

/-- Arm DDI 0406, QADD A1. Check the condition AL and the fixed
bits above and below Rd, then restrict all registers to r0..r3.
The PUSH, MOV, and POP using r11 cannot change those registers. -/
def addResult (bytes : List UInt8) (r : Regs) : Option Int := do
  let [0x00,0x48,0x2d,0xe9, 0x0d,0xb0,0xa0,0xe1, a,b,c,d, 0x00,0x88,0xbd,0xe8] := bytes | none
  let insn := half a b + 2^16 * half c d
  let m := insn % 16
  let n := insn / 2^16 % 16
  let dst := insn / 2^12 % 16
  guard (insn / 2^20 = 0xe10 ∧ insn / 16 % 256 = 5)
  guard (m < 4 ∧ n < 4 ∧ dst < 4)
  return (write r dst (qadd (r m) (r n)) 0).toInt

theorem add_correct (r : Regs) :
    addResult addCode r = some (Saturation.clamp ((r 0).toInt + (r 1).toInt)) := by
  exact congrArg some (qadd_correct (r 0) (r 1))

def addProbe : Probe where
  name := "arm/add"
  code := addCode
  Regs := Regs
  result := addResult
  expected := fun r => Saturation.clamp ((r 0).toInt + (r 1).toInt)
  correct := add_correct

end Superoptimize.Arm
