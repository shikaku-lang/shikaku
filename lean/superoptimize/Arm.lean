import Abs
import Probe
import Saturation

/-!
# What can a caller observe after a 32-bit Arm negation?

Negating the minimum signed word in a register produces the same word.
A saturating subtraction instead returns 0x7fffffff. Both A32 and T32
can encode QSUB on cores with the DSP extension. Share its semantics
between the two encodings.

We observe r0 at a normal return. Assume straight-line execution from
entry, a valid stack, and a valid return address. No arithmetic below
reads the flags. The proofs leave the sticky Q bit, stack accesses,
control transfers, and timing outside the result claim.
-/

set_option autoImplicit false

namespace Superoptimize.Arm
open Abs (Word)

abbrev Regs := Nat → Word

/-- Read a little-endian halfword in increasing address order. -/
def half (lo hi : UInt8) : Nat := lo.toNat + 256 * hi.toNat

/-- Source operands are read before the destination is replaced. -/
def write (r : Regs) (d : Nat) (value : Word) : Regs :=
  fun i => if i = d then value else r i

/-- Arm DDI 0597, QSUB (A1 and T1). Subtract as signed integers,
then clip before reducing to a word. In assembly order Rm comes
first, even though Rn occupies the higher instruction bits. -/
def qsub (m n : Word) : Word :=
  BitVec.ofInt 32 (Saturation.clamp (m.toInt - n.toInt))

/-- The smallest possible opposite is -(2^31 - 1), so QSUB from
zero can hit only the positive limit. -/
theorem qsub_zero (x : Word) : (qsub 0#32 x).toInt = Neg.specification x := by
  have bound := BitVec.toInt_lt (x := x)
  -- Clipping to both endpoints puts the integer in range. Remove
  -- the signed reduction, then discard the redundant lower bound.
  rw [qsub, BitVec.toInt_ofInt, Saturation.clamp, BitVec.toInt_zero,
    Int.bmod_eq_of_le (by omega) (by omega), Neg.specification]
  omega

/-- Arm DDI 0403, 16-bit T1 encodings of RSB (immediate), AND and
EOR (register), and ASR (immediate). Bits 5..3 name the source
and bits 2..0 the destination. Restrict both to the argument and
scratch registers r0 through r3 so the frame cannot affect the value. -/
def narrow (lo hi : UInt8) (r : Regs) : Option Regs := do
  let w := half lo hi
  let m := w / 8 % 8
  let d := w % 8
  guard (m < 4 ∧ d < 4)

  -- The logical operations read their destination as the first
  -- argument. RSBS in this encoding subtracts its source from zero.
  let value ←
    if w / 64 = 0x4240 / 64 then some (0 - r m)
    else if w / 64 = 0x4000 / 64 then some (r d &&& r m)
    else if w / 64 = 0x4040 / 64 then some (r d ^^^ r m)
    else if w / 2048 = 0x1000 / 2048 then
      -- ASRS uses bits 10..6 as a five-bit count with zero encoding 32.
      let count := w / 64 % 32
      some ((r m).sshiftRight (if count = 0 then 32 else count))
    else none
  return write r d value

end Superoptimize.Arm
