import Arm
import Product

/-!
# How do two 32-bit registers implement a signed product shift?

The A32 [15-bit](../../../superoptimize/arm/product15.shk) and
[31-bit](../../../superoptimize/arm/product31.shk) probes split the
SMULL product between r0 and r1. To keep the low word of p >> n, use
32 - n bits from r0 and n from r1. In the exceptional case MIN times
-1, this word is MIN and the high word is zero. The EOR sequence
complements the low word to give MAX.

Thumb-2 uses the same operations. Assume a valid stack and normal
return. Only the signed value of r0 is observed.
-/

set_option autoImplicit false

namespace Superoptimize.Arm
open Saturation (Word clamp narrowMask)
open Product (high join upper lowSign broadcast sxth)

/-- SXTH reads only the low 16 bits of r1. After SMULL, LSR and
ORR join the pieces of the quotient. EOR folds in its high word
before LSL and the final shifted EOR apply the sign correction. -/
def signed15 (r : Regs) (shift : Nat) : Word :=
  let r1 := ((r 1).setWidth 16).signExtend 32
  let p := r1.signExtend 64 * (r 0).signExtend 64
  let r0 := p.setWidth 32 >>> shift ||| high p <<< 17
  let r0 := r0 ^^^ (high p).sshiftRight 15
  let r1 := high p <<< 17
  r0 ^^^ r1.sshiftRight 31

/-- With a 31-bit shift, EOR can compare adjacent bits 31 and 30
of the original high word before ASR replicates their difference. -/
def signed31 (r : Regs) (shift : Nat) : Word :=
  let p := (r 1).signExtend 64 * (r 0).signExtend 64
  let r0 := p.setWidth 32 >>> shift ||| high p <<< 1
  let r1 := high p ^^^ (high p <<< 1)
  r0 ^^^ r1.sshiftRight 31

/-- Read SMULL's operands in specification order and recover the
two quotient words in the correction rule for signed 16-bit factors. -/
theorem signed15_correct (r : Regs) :
    (signed15 r 15).toInt = clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768) := by
  unfold signed15
  dsimp only
  rw [sxth, BitVec.mul_comm, lowSign _ 15 (by decide) (by decide),
    join _ 15 (by decide), upper, BitVec.xor_assoc]
  exact Saturation.product15_mask (r 0) ((r 1).setWidth 16)

/-- Distribute the broadcast across the XOR to recover the same
correction rule for full signed words. -/
theorem signed31_correct (r : Regs) :
    (signed31 r 31).toInt = clamp ((r 0).toInt * (r 1).toInt / 2147483648) := by
  unfold signed31
  dsimp only
  rw [BitVec.mul_comm, broadcast, lowSign _ 31 (by decide) (by decide),
    join _ 31 (by decide), upper]
  exact Saturation.product31_mask (r 0) (r 1)

def product15Code : List UInt8 :=
  [0x00,0x48,0x2d,0xe9, 0x0d,0xb0,0xa0,0xe1, 0x71,0x10,0xbf,0xe6, 0x91,0x00,0xc1,0xe0,
   0xa0,0x07,0xa0,0xe1, 0x81,0x08,0x80,0xe1, 0xc1,0x07,0x20,0xe0, 0x81,0x18,0xa0,0xe1,
   0xc1,0x0f,0x20,0xe0, 0x00,0x88,0xbd,0xe8]

def product31Code : List UInt8 :=
  [0x00,0x48,0x2d,0xe9, 0x0d,0xb0,0xa0,0xe1, 0x91,0x00,0xc1,0xe0, 0xa0,0x0f,0xa0,0xe1,
   0x81,0x00,0x80,0xe1, 0x81,0x10,0x21,0xe0, 0xc1,0x0f,0x20,0xe0, 0x00,0x88,0xbd,0xe8]

/-- Arm DDI 0406, A1 encodings. The first byte 0xa0 of LSR
fixes the low shift bit to one. Read the upper four from bits
11..8, requiring Rd = r0. Fix all remaining fields literally. -/
def productResult (bytes : List UInt8) (r : Regs) : Option Int := do
  let 0x00 :: 0x48 :: 0x2d :: 0xe9 :: 0x0d :: 0xb0 :: 0xa0 :: 0xe1 :: rest := bytes | none
  match rest with
  | 0x71 :: 0x10 :: 0xbf :: 0xe6 :: 0x91 :: 0x00 :: 0xc1 :: 0xe0 :: body =>
    let [0xa0,n,0xa0,0xe1, 0x81,0x08,0x80,0xe1, 0xc1,0x07,0x20,0xe0, 0x81,0x18,0xa0,0xe1,
         0xc1,0x0f,0x20,0xe0, 0x00,0x88,0xbd,0xe8] := body | none
    guard (n < 16)
    return (signed15 r (2 * n.toNat + 1)).toInt
  | 0x91 :: 0x00 :: 0xc1 :: 0xe0 :: body =>
    let [0xa0,n,0xa0,0xe1, 0x81,0x00,0x80,0xe1, 0x81,0x10,0x21,0xe0,
         0xc1,0x0f,0x20,0xe0, 0x00,0x88,0xbd,0xe8] := body | none
    guard (n < 16)
    return (signed31 r (2 * n.toNat + 1)).toInt
  | _ => none

theorem product15_correct (r : Regs) :
    productResult product15Code r =
      some (clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768)) :=
  congrArg some (signed15_correct r)

theorem product31_correct (r : Regs) :
    productResult product31Code r = some (clamp ((r 0).toInt * (r 1).toInt / 2147483648)) :=
  congrArg some (signed31_correct r)

def product15Probe : Probe where
  name := "arm/product15"
  code := product15Code
  Regs := Regs
  result := productResult
  expected := fun r => clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768)
  correct := product15_correct

def product31Probe : Probe where
  name := "arm/product31"
  code := product31Code
  Regs := Regs
  result := productResult
  expected := fun r => clamp ((r 0).toInt * (r 1).toInt / 2147483648)
  correct := product31_correct

end Superoptimize.Arm
