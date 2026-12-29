import Probe
import Saturation

/-!
# Which flag signals signed overflow on AArch64?

MAX + 1 overflows without an unsigned carry. In the
[add probe](../../../superoptimize/aarch64/add.shk), ADDS sets V
and the intervening ASR and EOR preserve it until CSEL. Selecting
on carry instead would return MIN in this example.

See Arm DDI 0602, A64 ADDS, SBFM, EOR (immediate), CSEL, and RET.
Assume normal execution and observe the low 32 bits of X0 at RET.
-/

set_option autoImplicit false

namespace Superoptimize.AArch64
open Saturation (Word clamp)

def addCode : List UInt8 :=
  [0x08,0x00,0x01,0x2b, 0x09,0x7d,0x1f,0x13, 0x29,0x01,0x01,0x52,
   0x20,0x61,0x88,0x1a, 0xc0,0x03,0x5f,0xd6]

/-- Read the shift amount from the SBFM alias ASR. Fix the remaining
fields to the little-endian encodings in the reviewed function. -/
def addResult (bytes : List UInt8) (r : Nat → Word) : Option Int := do
  let [0x08,0x00,0x01,0x2b, 0x09,0x7d,n,0x13, 0x29,0x01,0x01,0x52,
       0x20,0x61,0x88,0x1a, 0xc0,0x03,0x5f,0xd6] := bytes | none
  guard (n < 32)

  -- ADDS computes W8 modulo 2^32 and sets V for signed overflow.
  -- ASR and EOR form W9. The logical immediate is a single set bit
  -- rotated right once in a 32-bit word. CSEL VS reads W9 if V is set.
  let w8 := r 0 + r 1
  let v := (r 0).saddOverflow (r 1)
  let w9 := w8.sshiftRight n.toNat ^^^ BitVec.intMin 32
  return (if v then w9 else w8).toInt

/-- For any incoming W registers, the conditional select returns
the clamped sum. Neither incoming flags nor scratch registers matter. -/
theorem add_correct (r : Nat → Word) :
    addResult addCode r = some (clamp ((r 0).toInt + (r 1).toInt)) :=
  congrArg some (Saturation.add_overflow (r 0) (r 1))

def addProbe : Probe where
  name := "aarch64/add"
  code := addCode
  Regs := Nat → Word
  result := addResult
  expected := fun r => clamp ((r 0).toInt + (r 1).toInt)
  correct := add_correct

end Superoptimize.AArch64
