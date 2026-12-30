import thumbv7m.Product

/-!
# Does the DSP extension change the product probes?

The Armv7E-M [halfword](../../../superoptimize/thumbv7em/product15.shk)
and [word](../../../superoptimize/thumbv7em/product31.shk) probes
use exactly the Armv7-M sequences. Check each object with its own
pattern and reuse the decoder and theorems for the common bytes.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv7em
open Arm
open Saturation (clamp)

theorem product15_correct (r : Regs) :
    Thumbv7m.productResult Thumbv7m.product15Code r =
      some (clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768)) :=
  Thumbv7m.product15_correct r

theorem product31_correct (r : Regs) :
    Thumbv7m.productResult Thumbv7m.product31Code r =
      some (clamp ((r 0).toInt * (r 1).toInt / 2147483648)) :=
  Thumbv7m.product31_correct r

def product15Probe : Probe :=
  { Thumbv7m.product15Probe with name := "thumbv7em/product15", correct := product15_correct }

def product31Probe : Probe :=
  { Thumbv7m.product31Probe with name := "thumbv7em/product31", correct := product31_correct }

end Superoptimize.Thumbv7em
