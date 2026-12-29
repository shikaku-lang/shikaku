import x86.Saturate

/-!
# Which sum does CMOVNO select on x86-64?

For MAX + 1, the sum in EDI wraps to MIN. The
[add probe](../../../superoptimize/x86_64/add.shk) already has MAX
in EAX, so CMOVNO must keep EAX. Only the low 32 bits of each input
can affect the low 32 bits of the sum.
-/

set_option autoImplicit false

namespace Superoptimize.X86_64
open Saturation (clamp)

def addCode : List UInt8 :=
  [0x8d,0x04,0x37, 0xc1,0xf8,0x1f, 0x05,0,0,0,0x80, 0x01,0xf7, 0x0f,0x41,0xc7, 0xc3]

/-- Specialize Intel SDM volume 2, LEA, SAR, ADD, CMOVNO, and RET to
the recorded register operands. LEA writes EAX, truncating the address
RDI + RSI modulo 2^32 without loading from that address. -/
def addResult (bytes : List UInt8) (r : X86.Regs) : Option Int := do
  let [0x8d,0x04,0x37, 0xc1,0xf8,n, 0x05,0,0,0,0x80, 0x01,0xf7, 0x0f,0x41,0xc7, 0xc3] :=
    bytes | none

  -- Prepare a saturation limit in EAX using the sign of the wrapped
  -- sum. The following ADD overwrites OF before the conditional move.
  let eax := r 7 + r 6
  let eax := eax.sshiftRight (n.toNat % 32) + BitVec.intMin 32
  let overflow := (r 7).saddOverflow (r 6)
  let edi := r 7 + r 6
  -- CMOVNO keeps EAX on overflow and copies EDI for a clear OF.
  return (if overflow then eax else edi).toInt

/-- EAX holds the saturated sum of the incoming EDI and ESI. -/
theorem add_correct (r : X86.Regs) :
    addResult addCode r = some (clamp ((r 7).toInt + (r 6).toInt)) := by
  -- Compared with CMOVO on i686, reversing both the condition and
  -- its operands gives the same equation for the two inputs.
  exact congrArg some (X86.cmov_add (r 7) (r 6))

def addProbe : Probe where
  name := "x86_64/add"
  code := addCode
  Regs := X86.Regs
  result := addResult
  expected := fun r => clamp ((r 7).toInt + (r 6).toInt)
  correct := add_correct

end Superoptimize.X86_64
