import Arm

/-!
# Where did the shift go on Cortex-M3?

In the [Armv7-M probe](../../../superoptimize/thumbv7m/negate.shk),
the Thumb-2 EOR can shift its second operand before combining it
with the first. With a count of 31 this broadcasts the one bit
that distinguishes the most negative input.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv7m
open Arm

/-- The final arithmetic instruction occupies two halfwords. -/
def code : List UInt8 :=
  [0x80, 0xb5, 0x6f, 0x46, 0x41, 0x42, 0x08, 0x40,
   0x81, 0xea, 0xe0, 0x70, 0x80, 0xbd]

/-- Check the same r7 stack frame as Armv7E-M, then execute two
narrow operations and EOR (register), T2 in Arm DDI 0403. -/
def result (bytes : List UInt8) (r : Regs) : Option Int := do
  let [0x80,0xb5, 0x6f,0x46, a,b, c,d, e,f, g,h, 0x80,0xbd] := bytes | none
  let r ← narrow a b r
  let r ← narrow c d r

  -- Rn is in the low nibble of the first halfword. The second
  -- contains Rm, Rd, and the shift type. Restrict the type to ASR
  -- and the registers to the same frame-independent set as before.
  let first := half e f
  let second := half g h
  let n := first % 16
  let m := second % 16
  let out := second / 256 % 16
  guard (first / 16 = 0xea8 ∧ second < 2^15 ∧ second / 16 % 4 = 2)
  guard (m < 4 ∧ n < 4 ∧ out < 4)

  -- Concatenate bits 14..12 and 7..6 into the five-bit amount.
  -- As in the narrow instruction, the encoded zero means 32.
  let count := 4 * (second / 2^12) + second / 64 % 4
  let rhs := (r m).sshiftRight (if count = 0 then 32 else count)
  return (write r out (r n ^^^ rhs) 0).toInt

/-- The returned r0 is the saturated opposite for all initial registers. -/
theorem negate_correct (r : Regs) :
    result code r = some (Neg.specification (r 0)) := by
  -- RSBS sets r1 to the wrapped opposite. The EOR shift expands
  -- bit 31 of the AND into the mask in the XOR correction.
  let x := r 0
  change some ((0 - x) ^^^ (x &&& (0 - x)).sshiftRight 31).toInt = _
  simpa using congrArg some (Neg.xor_correct x)

def negateProbe : Probe where
  name := "thumbv7m/negate"
  code := code
  Regs := Regs
  result := result
  expected := fun r => Neg.specification (r 0)
  correct := negate_correct

end Superoptimize.Thumbv7m
