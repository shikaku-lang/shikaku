import thumbv6m.Arithmetic
import Subtract

/-!
# How does Thumb-1 clip a difference without a conditional branch?

In the [subtract probe](../../../superoptimize/thumbv6m/subtract.shk),
r2 holds the wrapped difference. The instruction sequence forms the
correction in r4, then uses both sign differences to decide whether to
flip any bits. The last EOR leaves the return value in r0.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv6m
open Arm
open Saturation (clamp)

def subtractCode : List UInt8 :=
  [0xd0,0xb5, 0x02,0xaf, 0x42,0x1a, 0xd3,0x17, 0x53,0x40, 0x01,0x24, 0xe4,0x07, 0x5c,0x40,
   0x41,0x40, 0x50,0x40, 0x08,0x40, 0xc0,0x17, 0x20,0x40, 0x50,0x40, 0xd0,0xbd]

/-- With the decoded registers, the two sign differences give exactly
the mask for overflow of the signed difference. -/
theorem subtract_correct (r : Regs) :
    framed subtractCode r = some (clamp ((r 0).toInt - (r 1).toInt)) := by
  let x := r 0
  let y := r 1
  let z := x - y
  -- EORS r1, r0 reads y before replacing it. The sign bit of the AND
  -- is set when x disagrees with both the result and y.
  let mask := ((x ^^^ z) &&& (y ^^^ x)).sshiftRight 31
  let delta := BitVec.intMin 32 ^^^ (z.sshiftRight 31 ^^^ z)
  change some (((mask &&& delta) ^^^ z).toInt) = _

  -- Put the source of each two-address EOR first to match the
  -- architecture-independent correction.
  dsimp only [mask, delta]
  rw [BitVec.xor_comm y x, BitVec.xor_comm (z.sshiftRight 31),
    BitVec.xor_comm (BitVec.intMin 32), BitVec.xor_comm _ z]
  exact congrArg some (Saturation.sub_xor x y)

def subtractProbe : Probe where
  name := "thumbv6m/subtract"
  code := subtractCode
  Regs := Regs
  result := framed
  expected := fun r => clamp ((r 0).toInt - (r 1).toInt)
  correct := subtract_correct

end Superoptimize.Thumbv6m
