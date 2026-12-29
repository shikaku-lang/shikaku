import Arm

/-!
# Can an A32 subtract negate the most negative word?

The [A32 probe](../../../superoptimize/arm/negate.shk) uses five
four-byte instructions, including its stack frame. In QSUB r0, r1, r0
the original r0 is the subtrahend. Reversing the operands would give
the input back even when the desired answer is its opposite.
-/

set_option autoImplicit false

namespace Superoptimize.Arm

/-- The Armv7-A function in little-endian A32 state. -/
def code : List UInt8 :=
  [0x00, 0x48, 0x2d, 0xe9, 0x0d, 0xb0, 0xa0, 0xe1,
   0x00, 0x10, 0xa0, 0xe3, 0x51, 0x00, 0x20, 0xe1,
   0x00, 0x88, 0xbd, 0xe8]

/-- Arm DDI 0406, MOV (immediate) and QSUB, A1 encodings. Require
unconditional execution. PUSH saves r11 and lr, MOV sets up r11, and
POP restores r11 and returns. These steps preserve r0 through r3. -/
def result (bytes : List UInt8) (r : Regs) : Option Int := do
  let [0x00,0x48,0x2d,0xe9, 0x0d,0xb0,0xa0,0xe1, a,b,c,d, e,f,g,h,
       0x00,0x88,0xbd,0xe8] := bytes | none

  -- Only the unrotated MOV immediate is needed. Bits 11..8 set the
  -- rotation and bits 15..12 select the scratch register.
  let mov := half a b + 2^16 * half c d
  let dst := mov / 2^12 % 16
  guard (mov / 2^16 = 0xe3a0 ∧ mov / 2^8 % 16 = 0 ∧ dst < 4)
  let r := write r dst (BitVec.ofNat 32 (mov % 256))

  -- QSUB reads Rm in bits 3..0 and Rn in 19..16. The fixed eight
  -- bits 11..4 distinguish the operation from other arithmetic.
  let sub := half e f + 2^16 * half g h
  let m := sub % 16
  let n := sub / 2^16 % 16
  let out := sub / 2^12 % 16
  guard (sub / 2^20 = 0xe12 ∧ sub / 16 % 256 = 5 ∧ m < 4 ∧ n < 4 ∧ out < 4)
  return (write r out (qsub (r m) (r n)) 0).toInt

/-- MOV writes zero before QSUB reads r1, so no initial scratch
register can influence the saturated opposite returned in r0. -/
theorem negate_correct (r : Regs) :
    result code r = some (Neg.specification (r 0)) := by
  -- Decode the two arithmetic instructions and apply the shared
  -- signed clipping rule with the original r0 as subtrahend.
  change some (qsub 0#32 (r 0)).toInt = _
  exact congrArg some (qsub_zero (r 0))

def negateProbe : Probe where
  name := "arm/negate"
  code := code
  Regs := Regs
  result := result
  expected := fun r => Neg.specification (r 0)
  correct := negate_correct

end Superoptimize.Arm
