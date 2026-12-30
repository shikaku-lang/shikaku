import x86.Negate
import Product

/-!
# Which sign does i686 need after a double shift?

The [Q15](../../../superoptimize/x86/product15.shk) and
[Q31](../../../superoptimize/x86/product31.shk) functions multiply two
signed numbers in EDX:EAX. SHRD updates EAX alone. For Q15 the high
word still needs a separate shift. For Q31 all bits of that shifted
high word are copies of its sign, so one SAR can compare both signs.

Assume the argument slots described in [Negate](Negate.lean) are readable.
-/

set_option autoImplicit false

namespace Superoptimize.X86
open Saturation (Word clamp)

def product15Code : List UInt8 :=
  [0x0f,0xbf,0x44,0x24,8, 0xf7,0x6c,0x24,4, 0x0f,0xac,0xd0,15,
   0xc1,0xfa,15, 0x31,0xc2, 0xc1,0xf8,31, 0x31,0xd0, 0xc3]

def product31Code : List UInt8 :=
  [0x8b,0x44,0x24,8, 0xf7,0x6c,0x24,4, 0x0f,0xac,0xd0,31,
   0x31,0xc2, 0xc1,0xfa,31, 0x31,0xd0, 0xc3]

/-- Intel SDM volume 2, SHRD with EAX as destination and EDX as source.
The probes use nonzero counts below 32. -/
private def shrd (p : BitVec 64) (n : Nat) : Word :=
  p.setWidth 32 >>> n ||| Product.high p <<< (32 - n)

/-- Decode both stack displacements and all three shift counts.
MOVSX reads just the low halfword of the coefficient slot. -/
def product15Result (bytes : List UInt8) (r : Entry) : Option Int := do
  let [0x0f,0xbf,0x44,0x24,a, 0xf7,0x6c,0x24,b, 0x0f,0xac,0xd0,n,
       0xc1,0xfa,k, 0x31,0xc2, 0xc1,0xf8,s, 0x31,0xd0, 0xc3] := bytes | none
  let y := (r.load32 (r.regs 4 + a.toBitVec.signExtend 32)).setWidth 16
  let x := r.load32 (r.regs 4 + b.toBitVec.signExtend 32)
  let p := (y.signExtend 32).signExtend 64 * x.signExtend 64

  -- SHRD and SAR divide the pair. EDX accumulates the high word
  -- and the low word before EAX is overwritten with its sign.
  let eax := shrd p (n.toNat % 32)
  let edx := (Product.high p).sshiftRight (k.toNat % 32) ^^^ eax
  return (eax.sshiftRight (s.toNat % 32) ^^^ edx).toInt

/-- MOV now reads the entire coefficient. XOR before SAR combines
the sign of the product and the sign of the narrowed quotient. -/
def product31Result (bytes : List UInt8) (r : Entry) : Option Int := do
  let [0x8b,0x44,0x24,a, 0xf7,0x6c,0x24,b, 0x0f,0xac,0xd0,n,
       0x31,0xc2, 0xc1,0xfa,s, 0x31,0xd0, 0xc3] := bytes | none
  let y := r.load32 (r.regs 4 + a.toBitVec.signExtend 32)
  let x := r.load32 (r.regs 4 + b.toBitVec.signExtend 32)
  let p := y.signExtend 64 * x.signExtend 64
  let eax := shrd p (n.toNat % 32)
  let edx := (Product.high p ^^^ eax).sshiftRight (s.toNat % 32)
  return (eax ^^^ edx).toInt

theorem product15_correct (r : Entry) :
    product15Result product15Code r = some (clamp ((r.load32 (r.regs 4 + 4)).toInt *
      ((r.load32 (r.regs 4 + 8)).setWidth 16).toInt / 32768)) := by
  let x := r.load32 (r.regs 4 + 4)
  let y := (r.load32 (r.regs 4 + 8)).setWidth 16
  let p := (y.signExtend 32).signExtend 64 * x.signExtend 64
  let lo := shrd p 15
  let hi := (Product.high p).sshiftRight 15
  change some (lo.sshiftRight 31 ^^^ (hi ^^^ lo)).toInt = _

  -- Recover the quotient halves and put the XORs in mask order.
  rw [BitVec.xor_comm hi lo, BitVec.xor_comm, BitVec.xor_assoc]
  dsimp only [lo, hi, shrd]
  rw [Product.join p 15 (by decide), Product.upper]
  dsimp only [p]
  rw [Product.sxth, BitVec.mul_comm]
  exact congrArg some (Saturation.product15_mask x y)

theorem product31_correct (r : Entry) :
    product31Result product31Code r = some (clamp ((r.load32 (r.regs 4 + 4)).toInt *
      (r.load32 (r.regs 4 + 8)).toInt / 2147483648)) := by
  let x := r.load32 (r.regs 4 + 4)
  let y := r.load32 (r.regs 4 + 8)
  let p := y.signExtend 64 * x.signExtend 64
  let lo := shrd p 31
  change some (lo ^^^ (Product.high p ^^^ lo).sshiftRight 31).toInt = _
  dsimp only [lo, shrd]
  rw [Product.join p 31 (by decide), Product.broadcast, Product.upper]
  dsimp only [p]
  rw [BitVec.mul_comm]
  exact congrArg some (Saturation.product31_mask x y)

def product15Probe : Probe where
  name := "x86/product15"
  code := product15Code
  Regs := Entry
  result := product15Result
  expected := fun r => clamp ((r.load32 (r.regs 4 + 4)).toInt *
    ((r.load32 (r.regs 4 + 8)).setWidth 16).toInt / 32768)
  correct := product15_correct

def product31Probe : Probe where
  name := "x86/product31"
  code := product31Code
  Regs := Entry
  result := product31Result
  expected := fun r => clamp ((r.load32 (r.regs 4 + 4)).toInt *
    (r.load32 (r.regs 4 + 8)).toInt / 2147483648)
  correct := product31_correct

end Superoptimize.X86
