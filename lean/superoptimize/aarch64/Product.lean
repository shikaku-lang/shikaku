import Probe
import Product

/-!
# Why can AArch64 finish with two EOR instructions?

The [Q15 probe](../../../superoptimize/aarch64/product15.shk) and
[Q31 probe](../../../superoptimize/aarch64/product31.shk) retain the
whole shifted product in X8. X9 receives the high word. Its low 32
bits, the sign of W8, and W8 itself supply the correction without
separate comparisons. Only the returned W0 is observed.
-/

set_option autoImplicit false

namespace Superoptimize.AArch64
open Saturation (Word clamp)
open Product (sxth)

def product15Code : List UInt8 :=
  [0x28,0x3c,0x40,0x93, 0x08,0x7d,0x20,0x9b, 0x08,0xfd,0x4f,0x93,
   0x09,0xfd,0x60,0xd3, 0x29,0x01,0x08,0x4a, 0x20,0x7d,0x88,0x4a,
   0xc0,0x03,0x5f,0xd6]

def product31Code : List UInt8 :=
  [0x28,0x7c,0x20,0x9b, 0x08,0xfd,0x5f,0x93,
   0x09,0xfd,0x60,0xd3, 0x29,0x01,0x08,0x4a, 0x20,0x7d,0x88,0x4a,
   0xc0,0x03,0x5f,0xd6]

/-- LSR extracts the high word. Both EOR instructions operate on
W registers, so their inputs omit the upper 32 bits. -/
private def finish (x8 : BitVec 64) : Word :=
  let x9 := x8 >>> 32
  let w8 := x8.setWidth 32
  let w9 := x9.setWidth 32 ^^^ w8
  w9 ^^^ w8.sshiftRight 31

/-- LSR and ASR agree on the low 32 bits after a shift by 32.
Reassociate the two EORs to expose the shared narrow mask. -/
private theorem finish_eq (q : BitVec 64) :
    finish q = q.setWidth 32 ^^^ Saturation.narrowMask q := by
  have hi : (q >>> 32).setWidth 32 = (q.sshiftRight 32).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    simp [BitVec.getLsbD_sshiftRight, h, show 32 + i < 64 by omega, show ¬64 ≤ i by omega]
  unfold finish
  dsimp only
  rw [hi, BitVec.xor_comm _ (q.setWidth 32), BitVec.xor_assoc]
  rfl

/-- Arm DDI 0602, SXTH, SMULL, ASR, LSR, EOR and RET. Read the
six-bit shift amount from SBFM. SMULL multiplies signed W registers
and adds XZR. Only the halfword form first extends the low 16 bits. -/
def productResult (bytes : List UInt8) (r : Nat → Word) : Option Int := do
  let (factor, rest) ← match bytes with
    | 0x28 :: 0x3c :: 0x40 :: 0x93 :: 0x08 :: 0x7d :: 0x20 :: 0x9b :: body =>
      some (((r 1).setWidth 16).signExtend 32, body)
    | 0x28 :: 0x7c :: 0x20 :: 0x9b :: body => some (r 1, body)
    | _ => none
  let [0x08,0xfd,n,0x93, 0x09,0xfd,0x60,0xd3, 0x29,0x01,0x08,0x4a,
       0x20,0x7d,0x88,0x4a, 0xc0,0x03,0x5f,0xd6] := rest | none
  guard (64 ≤ n ∧ n < 128)
  let p := factor.signExtend 64 * (r 0).signExtend 64
  return (finish (p.sshiftRight (n.toNat % 64))).toInt

/-- SXTH followed by SMULL sign-extends twice. Combine the two
extensions and put the factors into specification order. -/
theorem product15_correct (r : Nat → Word) :
    productResult product15Code r =
      some (clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768)) := by
  let y := (r 1).setWidth 16
  let p := (y.signExtend 32).signExtend 64 * (r 0).signExtend 64
  change some (finish (p.sshiftRight 15)).toInt = _
  dsimp only [p]
  rw [sxth, BitVec.mul_comm, finish_eq]
  exact congrArg some (Saturation.product15_mask (r 0) y)

/-- W1 supplies all 32 bits directly to the full-width form. -/
theorem product31_correct (r : Nat → Word) :
    productResult product31Code r =
      some (clamp ((r 0).toInt * (r 1).toInt / 2147483648)) := by
  let p := (r 1).signExtend 64 * (r 0).signExtend 64
  change some (finish (p.sshiftRight 31)).toInt = _
  dsimp only [p]
  rw [BitVec.mul_comm, finish_eq]
  exact congrArg some (Saturation.product31_mask (r 0) (r 1))

def product15Probe : Probe where
  name := "aarch64/product15"
  code := product15Code
  Regs := Nat → Word
  result := productResult
  expected := fun r => clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768)
  correct := product15_correct

def product31Probe : Probe where
  name := "aarch64/product31"
  code := product31Code
  Regs := Nat → Word
  result := productResult
  expected := fun r => clamp ((r 0).toInt * (r 1).toInt / 2147483648)
  correct := product31_correct

end Superoptimize.AArch64
