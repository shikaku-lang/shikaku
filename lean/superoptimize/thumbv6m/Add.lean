import thumbv6m.Arithmetic

/-!
# How does Thumb-1 detect overflow without QADD?

The [add probe](../../../superoptimize/thumbv6m/add.shk) builds the
clipping correction in r4. The sign of the AND in r0 determines
whether to apply it. That sign is one when both inputs disagree
with the sign of the wrapped sum.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv6m
open Arm
open Saturation (clamp)

def addCode : List UInt8 :=
  [0xd0,0xb5, 0x02,0xaf, 0x0a,0x18, 0xd3,0x17, 0x53,0x40, 0x01,0x24, 0xe4,0x07, 0x5c,0x40,
   0x51,0x40, 0x50,0x40, 0x08,0x40, 0xc0,0x17, 0x20,0x40, 0x50,0x40, 0xd0,0xbd]

theorem add_correct (r : Regs) :
    framed addCode r = some (clamp ((r 0).toInt + (r 1).toInt)) := by
  let x := r 0
  let y := r 1
  let z := y + x
  -- MOVS and LSLS produce 1 << 31. EOR combines that constant
  -- with the difference between the wrapped sum and its sign.
  let mask := ((x ^^^ z) &&& (y ^^^ z)).sshiftRight 31
  let delta := BitVec.intMin 32 ^^^ (z.sshiftRight 31 ^^^ z)
  change some (((mask &&& delta) ^^^ z).toInt) = _

  -- Commute the two-address operations into the shared XOR rule.
  dsimp only [z, mask, delta]
  rw [BitVec.add_comm y x, BitVec.xor_comm x (x + y), BitVec.xor_comm y (x + y),
    BitVec.xor_comm ((x + y).sshiftRight 31), BitVec.xor_comm (BitVec.intMin 32),
    BitVec.xor_comm _ (x + y)]
  exact congrArg some (Saturation.add_xor x y)

def addProbe : Probe where
  name := "thumbv6m/add"
  code := addCode
  Regs := Regs
  result := framed
  expected := fun r => clamp ((r 0).toInt + (r 1).toInt)
  correct := add_correct

end Superoptimize.Thumbv6m
