import thumbv7m.Scale

/-!
# Which scaling instructions change on Armv7E-M?

The [Armv7E-M probe](../../../superoptimize/thumbv7em/scale.shk) has
its own pattern and object check. Its instruction bytes and register
semantics coincide with Armv7-M, so reuse the proof for that image.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv7em
open Arm
open Saturation (clamp)

theorem scale_correct (r : Regs) :
    Thumbv7m.scaleResult Thumbv7m.scaleCode r =
      some (clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128)) :=
  Thumbv7m.scale_correct r

def scaleProbe : Probe where
  name := "thumbv7em/scale"
  code := Thumbv7m.scaleCode
  Regs := Regs
  result := Thumbv7m.scaleResult
  expected := fun r => clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128)
  correct := scale_correct

end Superoptimize.Thumbv7em
