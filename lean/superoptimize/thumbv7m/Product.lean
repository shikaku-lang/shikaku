import arm.Product

/-!
# How does Thumb-2 rescale the two halves of a product?

The [halfword](../../../superoptimize/thumbv7m/product15.shk) and
[word](../../../superoptimize/thumbv7m/product31.shk) probes use the
same register operations as A32. The Thumb LSRS immediate occupies
bits 10..6 of the little-endian halfword.
-/

set_option autoImplicit false

namespace Superoptimize.Thumbv7m
open Arm
open Saturation (clamp)

def product15Code : List UInt8 :=
  [0x80,0xb5, 0x6f,0x46, 0x09,0xb2, 0x81,0xfb,0x00,0x01,
   0xc0,0x0b, 0x40,0xea,0x41,0x40, 0x80,0xea,0xe1,0x30, 0x49,0x04,
   0x80,0xea,0xe1,0x70, 0x80,0xbd]

def product31Code : List UInt8 :=
  [0x80,0xb5, 0x6f,0x46, 0x81,0xfb,0x00,0x01,
   0xc0,0x0f, 0x40,0xea,0x41,0x00, 0x81,0xea,0x41,0x01,
   0x80,0xea,0xe1,0x70, 0x80,0xbd]

/-- Arm DDI 0403, LSRS T1. Check the opcode and both r0 fields
before interpreting the five-bit count. Zero encodes a shift by 32. -/
private def count (a b : UInt8) : Option Nat := do
  let w := half a b
  guard (w / 2048 = 1 ∧ w % 64 = 0)
  let n := w / 64 % 32
  return if n = 0 then 32 else n

/-- Check the Thumb frame, register schedule, and return. Only the
first form starts with SXTH. Both pass the decoded LSRS amount to
the shared long multiplication and shifted-register operations. -/
def productResult (bytes : List UInt8) (r : Regs) : Option Int := do
  let 0x80 :: 0xb5 :: 0x6f :: 0x46 :: rest := bytes | none
  match rest with
  | 0x09 :: 0xb2 :: 0x81 :: 0xfb :: 0x00 :: 0x01 :: body =>
    let [a,b, 0x40,0xea,0x41,0x40, 0x80,0xea,0xe1,0x30, 0x49,0x04,
         0x80,0xea,0xe1,0x70, 0x80,0xbd] := body | none
    return (signed15 r (← count a b)).toInt
  | 0x81 :: 0xfb :: 0x00 :: 0x01 :: body =>
    let [a,b, 0x40,0xea,0x41,0x00, 0x81,0xea,0x41,0x01, 0x80,0xea,0xe1,0x70,
         0x80,0xbd] := body | none
    return (signed31 r (← count a b)).toInt
  | _ => none

/-- The decoded shift leaves 17 bits from the low half. -/
theorem product15_correct (r : Regs) :
    productResult product15Code r =
      some (clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768)) :=
  congrArg some (signed15_correct r)

/-- The full signed coefficient leaves just one bit from that half. -/
theorem product31_correct (r : Regs) :
    productResult product31Code r = some (clamp ((r 0).toInt * (r 1).toInt / 2147483648)) :=
  congrArg some (signed31_correct r)

def product15Probe : Probe where
  name := "thumbv7m/product15"
  code := product15Code
  Regs := Regs
  result := productResult
  expected := fun r => clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768)
  correct := product15_correct

def product31Probe : Probe where
  name := "thumbv7m/product31"
  code := product31Code
  Regs := Regs
  result := productResult
  expected := fun r => clamp ((r 0).toInt * (r 1).toInt / 2147483648)
  correct := product31_correct

end Superoptimize.Thumbv7m
