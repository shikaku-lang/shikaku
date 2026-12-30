import x86.Negate
import Subtract

/-!
# Why test the sign of a subtraction twice?

In the [i686 probe](../../../superoptimize/x86/subtract.shk), CMP sets
the sign flag for the wrapping difference. SETNS uses it to prepare a
limit. The later SUB sets the overflow flag that decides whether to take
that limit. Assume successful stack accesses as in [Negate](Negate.lean).
See Intel SDM volume 2, CMP, SETNS, SUB, and CMOVO.
-/

set_option autoImplicit false

namespace Superoptimize.X86
open Saturation (Word clamp)

/-- XOR clears the entire register before SETNS writes its low byte.
Nonnegative wrapped results get 1, so adding MAX produces MIN. Negative
wrapped results get 0 and keep MAX. Only overflow uses this value. -/
def limit (z : Word) : Word :=
  (if z.toInt < 0 then 0 else 1) + BitVec.intMax 32

theorem cmov_subtract (x y : Word) :
    (if x.ssubOverflow y then limit (x - y) else x - y).toInt =
      clamp (x.toInt - y.toInt) := by
  have eq (z : Word) : limit z = Saturation.endpoint z := by
    rw [limit, Saturation.endpoint, Saturation.sign]
    split <;> decide
  rw [eq]
  exact Saturation.sub_overflow x y

def subtractCode : List UInt8 :=
  [0x8b,0x44,0x24,4, 0x8b,0x54,0x24,8, 0x31,0xc9, 0x39,0xd0, 0x0f,0x99,0xc1,
   0x81,0xc1,0xff,0xff,0xff,0x7f, 0x29,0xd0, 0x0f,0x40,0xc1, 0xc3]

/-- Read the actual stack displacements and restrict the arithmetic
to the register encodings for EAX, EDX and ECX in this probe. -/
def subtractResult (bytes : List UInt8) (r : Entry) : Option Int := do
  let [0x8b,0x44,0x24,a, 0x8b,0x54,0x24,b, 0x31,0xc9, 0x39,0xd0, 0x0f,0x99,0xc1,
       0x81,0xc1,0xff,0xff,0xff,0x7f, 0x29,0xd0, 0x0f,0x40,0xc1, 0xc3] := bytes | none
  let eax := r.load32 (r.regs 4 + a.toBitVec.signExtend 32)
  let edx := r.load32 (r.regs 4 + b.toBitVec.signExtend 32)
  let ecx := limit (eax - edx)
  return (if eax.ssubOverflow edx then ecx else eax - edx).toInt

theorem subtract_correct (r : Entry) :
    subtractResult subtractCode r =
      some (clamp ((r.load32 (r.regs 4 + 4)).toInt - (r.load32 (r.regs 4 + 8)).toInt)) :=
  congrArg some (cmov_subtract (r.load32 (r.regs 4 + 4)) (r.load32 (r.regs 4 + 8)))

def subtractProbe : Probe where
  name := "x86/subtract"
  code := subtractCode
  Regs := Entry
  result := subtractResult
  expected := fun r => clamp ((r.load32 (r.regs 4 + 4)).toInt - (r.load32 (r.regs 4 + 8)).toInt)
  correct := subtract_correct

end Superoptimize.X86
