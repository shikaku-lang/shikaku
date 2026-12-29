import arm.Arithmetic

/-!
# How does A32 recombine a shifted long product?

The [scale probe](../../../superoptimize/arm/scale.shk) reads a signed
integer in r0 and an unsigned factor in the low byte of r1. It uses
UXTB before multiplying, so the remaining 24 bits can be arbitrary.
-/

set_option autoImplicit false

namespace Superoptimize.Arm
open Saturation (Word clamp)

def scaleCode : List UInt8 :=
  [0x00,0x48,0x2d,0xe9, 0x0d,0xb0,0xa0,0xe1, 0x71,0x10,0xef,0xe6, 0x91,0x00,0xc1,0xe0,
   0x51,0x23,0xa0,0xe7, 0xa0,0x03,0xa0,0xe1, 0xc1,0x23,0x22,0xe0, 0x81,0x0c,0x80,0xe1,
   0x81,0x1c,0xa0,0xe1, 0xc1,0x1f,0x20,0xe0, 0x02,0x11,0x21,0xe2, 0x01,0x10,0x02,0xe0,
   0x00,0x00,0x21,0xe0, 0x00,0x88,0xbd,0xe8]

/-- Arm DDI 0406, AND and EOR (register) A1 with AL condition,
no flag update, and an unshifted second operand. Restrict all
registers to those preserved by the frame operations. -/
private def logical (opcode : Nat) (op : Word → Word → Word)
    (a b c d : UInt8) (r : Regs) : Option Regs := do
  let insn := half a b + 2^16 * half c d
  let m := insn % 16
  let n := insn / 2^16 % 16
  let dst := insn / 2^12 % 16
  guard (insn / 2^20 = opcode ∧ insn / 16 % 256 = 0)
  guard (m < 4 ∧ n < 4 ∧ dst < 4)
  return write r dst (op (r n) (r m))

/-- Decode the two register operations between the wide product
and POP. Keep the incoming registers abstract while reducing the
instruction fields, so the decoder never needs to unfold SMULL. -/
private def finishScale (bytes : List UInt8) (r : Regs) : Option Int := do
  let [a,b,c,d, e,f,g,h, 0x00,0x88,0xbd,0xe8] := bytes | none
  let r ← logical 0xe00 (· &&& ·) a b c d r
  let r ← logical 0xe02 (· ^^^ ·) e f g h r
  return (r 0).toInt

private theorem finishScale_correct (r : Regs) :
    finishScale [0x01,0x10,0x02,0xe0,0x00,0x00,0x21,0xe0,0x00,0x88,0xbd,0xe8] r =
      some ((r 2 &&& r 1) ^^^ r 0).toInt := by rfl

/-- Check the frame setup and the A32 encodings of the nine
operations modeled by wideScale, ending with the sign-bit flip. -/
def scaleResult (bytes : List UInt8) (r : Regs) : Option Int := do
  let 0x00 :: 0x48 :: 0x2d :: 0xe9 :: 0x0d :: 0xb0 :: 0xa0 :: 0xe1 ::
      0x71 :: 0x10 :: 0xef :: 0xe6 :: rest := bytes | none
  let 0x91 :: 0x00 :: 0xc1 :: 0xe0 :: 0x51 :: 0x23 :: 0xa0 :: 0xe7 ::
      0xa0 :: 0x03 :: 0xa0 :: 0xe1 :: rest := rest | none
  let 0xc1 :: 0x23 :: 0x22 :: 0xe0 :: 0x81 :: 0x0c :: 0x80 :: 0xe1 ::
      0x81 :: 0x1c :: 0xa0 :: 0xe1 :: rest := rest | none
  let 0xc1 :: 0x1f :: 0x20 :: 0xe0 :: 0x02 :: 0x11 :: 0x21 :: 0xe2 ::
      rest := rest | none
  finishScale rest (wideScale r)

theorem scale_correct (r : Regs) :
    scaleResult scaleCode r = some (clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128)) := by
  -- EOR r0, r1, r0 reads the masked correction first.
  change finishScale [0x01,0x10,0x02,0xe0,0x00,0x00,0x21,0xe0,0x00,0x88,0xbd,0xe8] (wideScale r) = _
  rw [finishScale_correct, BitVec.xor_comm]
  exact congrArg some (wideScale_correct r)

def scaleProbe : Probe where
  name := "arm/scale"
  code := scaleCode
  Regs := Regs
  result := scaleResult
  expected := fun r => clamp ((r 0).toInt * ((r 1).setWidth 8).toNat / 128)
  correct := scale_correct

end Superoptimize.Arm
