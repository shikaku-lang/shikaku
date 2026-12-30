import pi32v2.Arithmetic
import Subtract

/-!
# Can the subtraction probe avoid a conditional move?

The [probe](../../../superoptimize/pi32v2/subtract.shk) keeps the
wrapped difference in r2, builds the mask in r0, and uses r1 for the
correction. As in [Arithmetic](Arithmetic.lean), observe r0 at RTS.
-/

set_option autoImplicit false

namespace Superoptimize.Schedule
open Saturation (Word clamp)

def subtractCode : List UInt8 :=
  [0x0a,0x1e, 0x90,0xe1,0x21,0x30, 0x18,0x19, 0xb0,0x19, 0xa9,0xbf,
   0x29,0x19, 0x39,0x3f, 0x88,0xbf, 0x90,0x19, 0x28,0x19, 0x80,0x00]

theorem subtract_correct (r : Pi32v2.Reg → Word) :
    result subtractCode r = some (clamp ((r 0).toInt - (r 1).toInt)) := by
  -- The two XORs before AND compare the input signs with one another
  -- and the wrapped result with the first input. Align operand order
  -- with the mask theorem without changing the measured schedule.
  let x := r 0
  let y := r 1
  let z := x - y
  change some (((((x ^^^ y) &&& (z ^^^ x)).sshiftRight 31) &&&
    (z.sshiftRight 31 ^^^ z ^^^ BitVec.intMin 32)) ^^^ z).toInt = _
  rw [BitVec.xor_comm z x, BitVec.and_comm (x ^^^ y),
      BitVec.xor_comm (z.sshiftRight 31), BitVec.xor_comm _ z]
  exact congrArg some (Saturation.sub_xor x y)

def subtractProbe : Probe where
  name := "pi32v2/subtract"
  code := subtractCode
  Regs := Pi32v2.Reg → Word
  result := result
  expected := fun r => clamp ((r 0).toInt - (r 1).toInt)
  correct := subtract_correct

end Superoptimize.Schedule
