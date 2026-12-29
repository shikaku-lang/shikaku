import Arm

/-!
# How does the DSP extension shorten this Thumb probe?

In the [Armv7E-M probe](../../../superoptimize/thumbv7em/negate.shk),
MOVS loads zero into r1. QSUB then computes the opposite of r0,
clipping the opposite of -2^31 to 2^31 - 1 in the same instruction.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv7em
open Arm

/-- Thumb stores the two halfwords of QSUB in instruction order.
Within each halfword the low byte comes first. -/
def code : List UInt8 :=
  [0x80, 0xb5, 0x6f, 0x46, 0x00, 0x21, 0x80, 0xfa, 0xa1, 0xf0, 0x80, 0xbd]

/-- Arm DDI 0403, MOVS (immediate) and QSUB, T1 encodings. The
fixed PUSH, MOV, and POP manage r7, sp, and the return address. The
arithmetic is restricted to r0 through r3, independent of that frame. -/
def result (bytes : List UInt8) (r : Regs) : Option Int := do
  let [0x80,0xb5, 0x6f,0x46, a,b, c,d, e,f, 0x80,0xbd] := bytes | none

  -- MOVS has an eight-bit immediate below a three-bit destination.
  let mov := half a b
  let dst := mov / 256 % 8
  guard (mov / 2^11 = 4 ∧ dst < 4)
  let r := write r dst (BitVec.ofNat 32 (mov % 256))

  -- The first halfword names the subtrahend Rn. Bits 11..8 and
  -- 3..0 of the second select the destination and minuend Rm.
  let first := half c d
  let second := half e f
  let n := first % 16
  let m := second % 16
  let out := second / 256 % 16
  guard (first / 16 = 0xfa8 ∧ second / 2^12 = 15 ∧ second / 16 % 16 = 10)
  guard (m < 4 ∧ n < 4 ∧ out < 4)
  return (write r out (qsub (r m) (r n)) 0).toInt

/-- The initial contents of r1 do not affect the result. -/
theorem negate_correct (r : Regs) :
    result code r = some (Neg.specification (r 0)) := by
  -- Reducing the Thumb decoder yields the same subtraction as A32.
  change some (qsub 0#32 (r 0)).toInt = _
  exact congrArg some (qsub_zero (r 0))

def negateProbe : Probe where
  name := "thumbv7em/negate"
  code := code
  Regs := Regs
  result := result
  expected := fun r => Neg.specification (r 0)
  correct := negate_correct

end Superoptimize.Thumbv7em
