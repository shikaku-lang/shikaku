import Arm

/-!
# Where does the Thumb-1 probe broadcast the exceptional sign bit?

In [negate.shk](../../../superoptimize/thumbv6m/negate.shk) the sign
bit survives AND exactly when the original r0 and its wrapped opposite
are both negative. The 16-bit ASRS copies that bit to all 32 positions.
The Cortex-M0 sequence therefore needs a separate shift before EORS.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv6m
open Arm

/-- The entire little-endian probe, starting with PUSH and ending at POP. -/
def code : List UInt8 :=
  [0x80, 0xb5, 0x00, 0xaf, 0x41, 0x42, 0x08, 0x40,
   0xc0, 0x17, 0x48, 0x40, 0x80, 0xbd]

/-- Check the frame and execute four 16-bit instructions. PUSH saves
r7 and lr, ADD sets up r7, and POP restores r7 and returns through pc.
None affects the argument, scratch registers, or returned word. -/
def result (bytes : List UInt8) (r : Regs) : Option Int := do
  let [0x80,0xb5, 0x00,0xaf, a,b, c,d, e,f, g,h, 0x80,0xbd] := bytes | none
  let r ← narrow a b r
  let r ← narrow c d r
  let r ← narrow e f r
  let r ← narrow g h r
  return (r 0).toInt

/-- For every initial register file, r0 is the saturated opposite
of the initial r0. The incoming value of r1 is overwritten by RSBS. -/
theorem negate_correct (r : Regs) :
    result code r = some (Neg.specification (r 0)) := by
  -- The two-address EORS puts the mask on the left. Commuting XOR
  -- recovers the shared arithmetic theorem in its original order.
  let x := r 0
  change some (((x &&& (0 - x)).sshiftRight 31) ^^^ (0 - x)).toInt = _
  rw [BitVec.xor_comm]
  simpa using congrArg some (Neg.xor_correct x)

def negateProbe : Probe where
  name := "thumbv6m/negate"
  code := code
  Regs := Regs
  result := result
  expected := fun r => Neg.specification (r 0)
  correct := negate_correct

end Superoptimize.Thumbv6m
