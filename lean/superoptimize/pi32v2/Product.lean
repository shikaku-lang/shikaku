import pi32v2.Arithmetic
import Product

/-!
# When can pi32v2 clip a product with two XORs?

The [Q15](../../../superoptimize/pi32v2/product15.shk) and
[Q31](../../../superoptimize/pi32v2/product31.shk) functions leave the
quotient in r1_r0. On overflow r0 is MIN, r1 is zero, and r2 receives
all ones. In every other case r1 and r2 agree and cancel each other.
Assume normal execution and the instruction meanings in [Arithmetic](Arithmetic.lean).
-/

set_option autoImplicit false

namespace Superoptimize.Schedule
open Saturation (Word clamp)

def product15Code : List UInt8 :=
  [0x99,0x17, 0xf8,0xe1,0x10,0x10, 0xd0,0xe1,0x0f,0x0c,
   0x8a,0xbf, 0x18,0x19, 0x28,0x19, 0x80,0x00]

def product31Code : List UInt8 :=
  [0xf8,0xe1,0x10,0x10, 0xd0,0xe1,0x0f,0x0d,
   0x8a,0xbf, 0x18,0x19, 0x28,0x19, 0x80,0x00]

/-- In Q15 the leading instruction sign-extends the low halfword.
No assumption is needed about bits 16 through 31 of the argument. -/
theorem product15_correct (r : Pi32v2.Reg → Word) :
    result product15Code r = some (clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768)) := by
  let y := (r 1).setWidth 16
  let p := (y.signExtend 32).signExtend 64 * (r 0).signExtend 64
  let q := p.sshiftRight 15
  change some ((q.setWidth 32 ^^^ Product.high q ^^^ (q.setWidth 32).sshiftRight 31).toInt) = _
  dsimp only [q, p]
  rw [Product.sxth, BitVec.mul_comm, BitVec.xor_assoc]
  exact congrArg some (Saturation.product15_mask (r 0) y)

/-- In Q31 the coefficient already fills r1. The pair shift must
divide by 2^31 before either word is used by the correction. -/
theorem product31_correct (r : Pi32v2.Reg → Word) :
    result product31Code r = some (clamp ((r 0).toInt * (r 1).toInt / 2147483648)) := by
  let q := ((r 1).signExtend 64 * (r 0).signExtend 64).sshiftRight 31
  change some ((q.setWidth 32 ^^^ Product.high q ^^^ (q.setWidth 32).sshiftRight 31).toInt) = _
  dsimp only [q]
  rw [BitVec.mul_comm, BitVec.xor_assoc]
  exact congrArg some (Saturation.product31_mask (r 0) (r 1))

def product15Probe : Probe where
  name := "pi32v2/product15"
  code := product15Code
  Regs := Pi32v2.Reg → Word
  result := result
  expected := fun r => clamp ((r 0).toInt * ((r 1).setWidth 16).toInt / 32768)
  correct := product15_correct

def product31Probe : Probe where
  name := "pi32v2/product31"
  code := product31Code
  Regs := Pi32v2.Reg → Word
  result := result
  expected := fun r => clamp ((r 0).toInt * (r 1).toInt / 2147483648)
  correct := product31_correct

end Superoptimize.Schedule
