import Abs
import Probe

/-!
# What does the AArch64 negation probe return at the signed minimum?

The [pattern](../../../superoptimize/aarch64/negate.shk) checks the 16 bytes of `negate_ct`. Decode
the same bytes independently as little-endian words and evaluate their
32-bit register operations. The sign of the wrapping opposite alone
cannot distinguish the minimum from, for example, the opposite of 7.

This model specializes Arm DDI 0602, [A64 base instructions](https://developer.arm.com/documentation/ddi0602/latest),
SUB, AND, and EOR (shifted register), and RET. Assume entry at the
first word and normal execution through RET X30. Observe only W0.
We model neither instruction fetch nor return control flow or timing.
-/

set_option autoImplicit false

namespace Superoptimize.AArch64
open Superoptimize.Abs (Word)

/-- Body of the isolated probe in increasing address order. -/
def code : List UInt8 :=
  [0xe8, 0x03, 0x00, 0x4b, 0x09, 0x00, 0x08, 0x0a,
   0x00, 0x7d, 0x89, 0x4a, 0xc0, 0x03, 0x5f, 0xd6]

/-- Each successive byte contributes eight bits of greater significance. -/
private def word (a b c d : UInt8) : Nat :=
  a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))

/-- The high eleven bits select the operation, width, and shift kind.
Bits 20..16 select Rm, 15..10 the amount, 9..5 Rn, and 4..0 Rd.
Read register 31 as the zero word and discard writes to it. -/
private def step (w : Nat) (regs : Nat → Word) : Option (Nat → Word) := do
  let read := fun i => if i = 31 then (0 : Word) else regs i
  let m := read (w / 2^16 % 32)
  let n := read (w / 2^5 % 32)
  let d := w % 32
  let amount := w / 2^10 % 64
  let op := w / 2^21

  -- Admit SUB and AND only with LSL #0. In the EOR form the
  -- arithmetic shift precedes the XOR and must fit a 32-bit operand.
  let value ←
    if op = 0x4b000000 / 2^21 ∧ amount = 0 then some (n - m)
    else if op = 0x0a000000 / 2^21 ∧ amount = 0 then some (n &&& m)
    else if op = 0x4a800000 / 2^21 ∧ amount < 32 then some (n ^^^ m.sshiftRight amount)
    else none
  return fun i => if i = d ∧ d ≠ 31 then value else regs i

/-- Stop at RET X30. Refuse any other length, unsupported instruction,
or different return register. -/
def result (bytes : List UInt8) (regs : Nat → Word) : Option Int := do
  let [a,b,c,d, e,f,g,h, i,j,k,l, m,n,o,p] := bytes | none
  guard (word m n o p == 0xd65f03c0)
  let r₁ ← step (word a b c d) regs
  let r₂ ← step (word e f g h) r₁
  let r₃ ← step (word i j k l) r₂
  return (r₃ 0).toInt

/-- For all initial register values the returned W0 is the saturated
opposite of the original W0. Both scratch registers are overwritten
before use, so their incoming contents are immaterial. -/
theorem negate_correct (regs : Nat → Word) :
    result code regs = some (Neg.specification (regs 0)) := by
  -- SUB from WZR forms the wrapping opposite in W8. AND in W9
  -- preserves the sign bit only at MIN. EOR broadcasts that bit
  -- before flipping all or none of the bits in W8.
  let x := regs 0
  change some ((0 - x) ^^^ (x &&& (0 - x)).sshiftRight 31).toInt = _
  simpa using congrArg some (Neg.xor_correct x)

def negateProbe : Probe where
  name := "aarch64/negate"
  code := code
  Regs := Nat → Word
  result := result
  expected := fun r => Neg.specification (r 0)
  correct := negate_correct

end Superoptimize.AArch64
