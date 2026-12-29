import x86.Negate
import x86.Saturate

/-!
# Which sum does CMOVO select on i686?

The [add pattern](../../../superoptimize/x86/add.shk) checks a pair of
stack loads, followed by two ways to add the same arguments. LEA uses
the addressing hardware to compute a sum without fetching memory.
ADD repeats the sum to set the overflow flag for CMOVO. Assume valid
stack loads as in [the negation probe](Negate.lean).
-/

set_option autoImplicit false

namespace Superoptimize.X86
open Saturation (clamp)

def addCode : List UInt8 :=
  [0x8b,0x44,0x24,0x04, 0x8b,0x4c,0x24,0x08,
   0x8d,0x14,0x08, 0xc1,0xfa,0x1f, 0x81,0xc2,0,0,0,0x80,
   0x01,0xc8, 0x0f,0x40,0xc2, 0xc3]

/-- Specialize Intel SDM volume 2, MOV, LEA, SAR, ADD, CMOVO, and RET
to the recorded register operands. Decode byte displacements and the
shift immediate directly from the input sequence. -/
def addResult (bytes : List UInt8) (r : Entry) : Option Int := do
  let [0x8b,0x44,0x24,a, 0x8b,0x4c,0x24,b,
       0x8d,0x14,0x08, 0xc1,0xfa,n, 0x81,0xc2,0,0,0,0x80,
       0x01,0xc8, 0x0f,0x40,0xc2, 0xc3] := bytes | none

  -- LEA puts the wrapped sum into EDX. SAR and ADD prepare the
  -- saturation limit there before the ADD whose flags we need.
  let eax := r.load32 (r.regs 4 + a.toBitVec.signExtend 32)
  let ecx := r.load32 (r.regs 4 + b.toBitVec.signExtend 32)
  let edx := eax + ecx
  let edx := edx.sshiftRight (n.toNat % 32) + BitVec.intMin 32

  -- ADD overwrites EAX and OF. CMOVO replaces EAX only on overflow.
  let overflow := eax.saddOverflow ecx
  let eax := eax + ecx
  return (if overflow then edx else eax).toInt

/-- Every pair of signed integers in the two argument slots gives
the saturated sum, irrespective of incoming scratch registers. -/
theorem add_correct (r : Entry) :
    addResult addCode r =
      some (clamp ((r.load32 (r.regs 4 + 4)).toInt + (r.load32 (r.regs 4 + 8)).toInt)) := by
  -- The encoded displacements skip the return address and select
  -- consecutive words. The shift count is exactly 31.
  exact congrArg some (cmov_add (r.load32 (r.regs 4 + 4)) (r.load32 (r.regs 4 + 8)))

def addProbe : Probe where
  name := "x86/add"
  code := addCode
  Regs := Entry
  result := addResult
  expected := fun r => clamp ((r.load32 (r.regs 4 + 4)).toInt + (r.load32 (r.regs 4 + 8)).toInt)
  correct := add_correct

end Superoptimize.X86
