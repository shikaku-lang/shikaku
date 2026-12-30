import x86.Subtract

/-!
# Why does x86-64 reverse the condition?

Unlike [i686](../x86/Subtract.lean), the [64-bit probe](../../../superoptimize/x86_64/subtract.shk)
keeps the limit in EAX and subtracts into EDI. CMOVNO therefore needs to
copy the difference only if there was no overflow. Observe EAX on return.
-/

set_option autoImplicit false

namespace Superoptimize.X86_64
open Saturation (clamp)

def subtractCode : List UInt8 :=
  [0x31,0xc0, 0x39,0xf7, 0x0f,0x99,0xc0, 5,0xff,0xff,0xff,0x7f,
   0x29,0xf7, 0x0f,0x41,0xc7, 0xc3]

/-- CMP and SUB read the same two operands. Decode the condition
and register for the last move from its two opcode and ModR/M bytes.
The register-direct form 11 000 111 copies EDI into EAX. -/
def subtractResult (bytes : List UInt8) (r : X86.Regs) : Option Int := do
  let [0x31,0xc0, 0x39,0xf7, 0x0f,0x99,0xc0, 5,0xff,0xff,0xff,0x7f,
       0x29,0xf7, 0x0f,0x41,0xc7, 0xc3] := bytes | none
  let eax := X86.limit (r 7 - r 6)
  let edi := r 7 - r 6
  return (if (r 7).ssubOverflow (r 6) then eax else edi).toInt

theorem subtract_correct (r : X86.Regs) :
    subtractResult subtractCode r = some (clamp ((r 7).toInt - (r 6).toInt)) :=
  congrArg some (X86.cmov_subtract (r 7) (r 6))

def subtractProbe : Probe where
  name := "x86_64/subtract"
  code := subtractCode
  Regs := X86.Regs
  result := subtractResult
  expected := fun r => clamp ((r 7).toInt - (r 6).toInt)
  correct := subtract_correct

end Superoptimize.X86_64
