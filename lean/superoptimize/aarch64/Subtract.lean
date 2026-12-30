import Probe
import Subtract

/-!
# Which flag distinguishes a wrapped difference from a valid one?

Subtracting one from MIN sets signed overflow even though the unsigned
subtraction needs no borrow. In the
[A64 probe](../../../superoptimize/aarch64/subtract.shk), SUBS sets V,
ASR and EOR preserve it, and CSEL tests it. Observe W0 at a normal RET.
-/

set_option autoImplicit false

namespace Superoptimize.AArch64
open Saturation (Word clamp)

def subtractCode : List UInt8 :=
  [0x08,0x00,0x01,0x6b, 0x09,0x7d,0x1f,0x13, 0x29,0x01,0x01,0x52,
   0x20,0x61,0x88,0x1a, 0xc0,0x03,0x5f,0xd6]

/-- Arm DDI 0602, SUBS, SBFM, EOR (immediate), CSEL, and RET.
Read the count from the SBFM encoding of ASR and restrict it to
a valid 32-bit shift. Check all remaining fields literally. -/
def subtractResult (bytes : List UInt8) (r : Nat → Word) : Option Int := do
  let [0x08,0x00,0x01,0x6b, 0x09,0x7d,n,0x13, 0x29,0x01,0x01,0x52,
       0x20,0x61,0x88,0x1a, 0xc0,0x03,0x5f,0xd6] := bytes | none
  guard (n < 32)

  -- SUBS writes the wrapped difference. On overflow its sign
  -- is inverted. Replicate that sign and flip only bit 31 to
  -- obtain the limit CSEL must select under condition VS.
  let w8 := r 0 - r 1
  let v := (r 0).ssubOverflow (r 1)
  let w9 := w8.sshiftRight n.toNat ^^^ BitVec.intMin 32
  return (if v then w9 else w8).toInt

/-- The shift by 31 reconstructs the endpoint for every input pair. -/
theorem subtract_correct (r : Nat → Word) :
    subtractResult subtractCode r = some (clamp ((r 0).toInt - (r 1).toInt)) :=
  congrArg some (Saturation.sub_overflow (r 0) (r 1))

def subtractProbe : Probe where
  name := "aarch64/subtract"
  code := subtractCode
  Regs := Nat → Word
  result := subtractResult
  expected := fun r => clamp ((r 0).toInt - (r 1).toInt)
  correct := subtract_correct

end Superoptimize.AArch64
