import x86.WordOps

/-!
# What value does the x86-64 probe return at the signed minimum?

The [pattern](../../../superoptimize/x86_64/negate.shk) follows EDI
from function entry to its final use as the sign mask. Run the same
bytes through [the register model](../x86/WordOps.lean). Only the low
32 bits of the input and output registers matter for this i32 probe.
-/

set_option autoImplicit false

namespace Superoptimize.X86_64

/-- The entire negate_ct body in memory order, including RET. -/
def code : List UInt8 :=
  [0x89, 0xf8, 0xf7, 0xd8, 0x21, 0xc7, 0xc1, 0xff, 0x1f, 0x31, 0xf8, 0xc3]

/-- The returned EAX contains the saturated opposite of the incoming
EDI for every initial register file. -/
theorem negate_correct (r : X86.Regs) :
    X86.run code r = some (Neg.specification (r 7)) := by
  -- MOV and NEG form the wrapping opposite in EAX. AND and SAR
  -- fill EDI with ones only at MIN, where XOR must turn MIN into MAX.
  let x := r 7
  change some (-x ^^^ (x &&& -x).sshiftRight 31).toInt = _
  exact congrArg some (Neg.xor_correct x)

def negateProbe : Probe where
  name := "x86_64/negate"
  code := code
  Regs := X86.Regs
  result := X86.run
  expected := fun r => Neg.specification (r 7)
  correct := negate_correct

end Superoptimize.X86_64
