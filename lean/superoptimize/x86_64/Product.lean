import x86_64.Scale
import Product

/-!
# How do both signed products share one x86-64 correction?

Both [Q15](../../../superoptimize/x86_64/product15.shk) and
[Q31](../../../superoptimize/x86_64/product31.shk) sign-extend EDI.
The width of the second load determines whether the coefficient
comes from SI or ESI. No other incoming register bits affect EAX.
-/

set_option autoImplicit false

namespace Superoptimize.X86_64
open Saturation (clamp)

def product15Code : List UInt8 :=
  [0x48,0x63,0xcf, 0x48,0x0f,0xbf,0xc6, 0x48,0x0f,0xaf,0xc1, 0x48,0xc1,0xf8,15,
   0x48,0x89,0xc1, 0x48,0xc1,0xe9,32, 0x31,0xc1, 0xc1,0xf8,31, 0x31,0xc8, 0xc3]

def product31Code : List UInt8 :=
  [0x48,0x63,0xcf, 0x48,0x63,0xc6, 0x48,0x0f,0xaf,0xc1, 0x48,0xc1,0xf8,31,
   0x48,0x89,0xc1, 0x48,0xc1,0xe9,32, 0x31,0xc1, 0xc1,0xf8,31, 0x31,0xc8, 0xc3]

/-- Intel SDM volume 2, MOVSXD, MOVSX, IMUL, SAR, and SHR. Decode
the source width and shift immediates, fixing all register choices. -/
def productResult (bytes : List UInt8) (r : X86.Regs) : Option Int := do
  let 0x48 :: 0x63 :: 0xcf :: rest := bytes | none
  let rcx := (r 7).signExtend 64
  let (rax, tail) ← match rest with
    | 0x48 :: 0x0f :: 0xbf :: 0xc6 :: tail => some (((r 6).setWidth 16).signExtend 64, tail)
    | 0x48 :: 0x63 :: 0xc6 :: tail => some ((r 6).signExtend 64, tail)
    | _ => none
  let [0x48,0x0f,0xaf,0xc1, 0x48,0xc1,0xf8,n, 0x48,0x89,0xc1, 0x48,0xc1,0xe9,k,
       0x31,0xc1, 0xc1,0xf8,s, 0x31,0xc8, 0xc3] := tail | none

  -- SAR rounds the product down. MOV and SHR extract its high
  -- word. XOR combines the halves before SAR destroys the low word.
  let q := (rax * rcx).sshiftRight (n.toNat % 64)
  let eax := q.setWidth 32
  let ecx := (q >>> (k.toNat % 64)).setWidth 32 ^^^ eax
  return (eax.sshiftRight (s.toNat % 32) ^^^ ecx).toInt

/-- SHR and SAR agree on the low half after shifting by 32.
Regroup the XORs so the two sign words form the correction mask. -/
private theorem finish (q : BitVec 64) :
    (q.setWidth 32).sshiftRight 31 ^^^ ((q >>> 32).setWidth 32 ^^^ q.setWidth 32) =
      q.setWidth 32 ^^^ Saturation.narrowMask q := by
  rw [high, BitVec.xor_comm _ (q.setWidth 32), BitVec.xor_comm, BitVec.xor_assoc]
  rfl

theorem product15_correct (r : X86.Regs) :
    productResult product15Code r =
      some (clamp ((r 7).toInt * ((r 6).setWidth 16).toInt / 32768)) := by
  let y := (r 6).setWidth 16
  let q := (y.signExtend 64 * (r 7).signExtend 64).sshiftRight 15
  change some ((q.setWidth 32).sshiftRight 31 ^^^
    ((q >>> 32).setWidth 32 ^^^ q.setWidth 32)).toInt = _
  rw [finish]
  dsimp only [q]
  rw [BitVec.mul_comm]
  exact congrArg some (Saturation.product15_mask (r 7) y)

theorem product31_correct (r : X86.Regs) :
    productResult product31Code r =
      some (clamp ((r 7).toInt * (r 6).toInt / 2147483648)) := by
  let q := ((r 6).signExtend 64 * (r 7).signExtend 64).sshiftRight 31
  change some ((q.setWidth 32).sshiftRight 31 ^^^
    ((q >>> 32).setWidth 32 ^^^ q.setWidth 32)).toInt = _
  rw [finish]
  dsimp only [q]
  rw [BitVec.mul_comm]
  exact congrArg some (Saturation.product31_mask (r 7) (r 6))

def product15Probe : Probe where
  name := "x86_64/product15"
  code := product15Code
  Regs := X86.Regs
  result := productResult
  expected := fun r => clamp ((r 7).toInt * ((r 6).setWidth 16).toInt / 32768)
  correct := product15_correct

def product31Probe : Probe where
  name := "x86_64/product31"
  code := product31Code
  Regs := X86.Regs
  result := productResult
  expected := fun r => clamp ((r 7).toInt * (r 6).toInt / 2147483648)
  correct := product31_correct

end Superoptimize.X86_64
