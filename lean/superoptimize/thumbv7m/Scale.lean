import arm.Arithmetic

/-!
# Does Thumb-2 need the DSP extension for scaling?

The [Armv7-M probe](../../../superoptimize/thumbv7m/scale.shk) uses
ordinary Thumb-2 instructions. The Armv7E-M probe shares every byte,
including the r7 frame and the two 16-bit operations at the end.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv7m
open Arm
open Saturation (clamp)

def scaleCode : List UInt8 :=
  [0x80,0xb5, 0x6f,0x46, 0xc9,0xb2, 0x81,0xfb,0x00,0x01, 0x41,0xf3,0x80,0x12,
   0xc0,0x09, 0x82,0xea,0xe1,0x12, 0x40,0xea,0x41,0x60, 0x49,0x06, 0x80,0xea,0xe1,0x71,
   0x81,0xf0,0x00,0x41, 0x11,0x40, 0x48,0x40, 0x80,0xbd]

/-- Decode the two register operations between the wide product
and POP. Keep the incoming registers abstract while reducing the
instruction fields, so the decoder never needs to unfold SMULL. -/
private def finishScale (bytes : List UInt8) (r : Regs) : Option Int := do
  let [a,b, c,d, 0x80,0xbd] := bytes | none
  let r ← narrow a b r
  let r ← narrow c d r
  return (r 0).toInt

private theorem finishScale_correct (r : Regs) :
    finishScale [0x11,0x40,0x48,0x40,0x80,0xbd] r =
      some (r 0 ^^^ (r 1 &&& r 2)).toInt := by rfl

/-- Check the frame setup and the Thumb-2 encodings of the nine
operations modeled by wideScale, ending with the sign-bit flip. -/
def scaleResult (bytes : List UInt8) (r : Regs) : Option Int := do
  let 0x80 :: 0xb5 :: 0x6f :: 0x46 :: 0xc9 :: 0xb2 ::
      0x81 :: 0xfb :: 0x00 :: 0x01 :: rest := bytes | none
  let 0x41 :: 0xf3 :: 0x80 :: 0x12 :: 0xc0 :: 0x09 ::
      0x82 :: 0xea :: 0xe1 :: 0x12 :: rest := rest | none
  let 0x40 :: 0xea :: 0x41 :: 0x60 ::
      0x49 :: 0x06 :: 0x80 :: 0xea :: 0xe1 :: 0x71 :: rest := rest | none
  let 0x81 :: 0xf0 :: 0x00 :: 0x41 ::
      rest := rest | none
  finishScale rest (wideScale r)

theorem scale_correct (r : Regs) :
    scaleResult scaleCode r = some (clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128)) := by
  -- The narrow AND reads r1 before r2 because it overwrites r1.
  change finishScale [0x11,0x40,0x48,0x40,0x80,0xbd] (wideScale r) = _
  rw [finishScale_correct, BitVec.and_comm]
  exact congrArg some (wideScale_correct r)

def scaleProbe : Probe where
  name := "thumbv7m/scale"
  code := scaleCode
  Regs := Regs
  result := scaleResult
  expected := fun r => clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128)
  correct := scale_correct

end Superoptimize.Thumbv7m
