import riscv.Instructions
import Abs
import Probe

/-!
# Which parts of an RV32 negation still work on RV64?

Negating the smallest signed 32-bit integer wraps back to the same
negative value. The shared [arithmetic proof](../Abs.lean) explains why
ANDing the input with its wrapping opposite can detect this case.
Check the actual encodings of the isolated `negate_ct` functions here.

The [decoder](Instructions.lean) observes the full signed value in
a0 (x10), even on RV64.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV
open Abs (Word)

/-- SUB from x0 gives the wrapping opposite in a1. AND and SRAI in
a0 broadcast the shared sign bit. The machine XORs a1 into the mask,
so exchange the operands to use the correction proved in Abs.lean. -/
private theorem corrected (x : Word) :
    some (((x &&& (0 - x)).sshiftRight 31) ^^^ (0 - x)).toInt = some (Neg.specification x) := by
  rw [BitVec.xor_comm]
  simpa using congrArg some (Neg.xor_correct x)

/-- RV32I uses the full 32-bit encoding for all five instructions.
The [pattern](../../../superoptimize/rv32i/negate.shk) receives these
20 bytes in memory order. -/
def rv32iCode : List UInt8 :=
  [0xb3, 0x05, 0xa0, 0x40, 0x33, 0x75, 0xb5, 0x00, 0x13, 0x55,
   0xf5, 0x41, 0x33, 0x45, 0xb5, 0x00, 0x67, 0x80, 0x00, 0x00]

/-- Decoding this body yields exactly the correction above, regardless
of the incoming value in a1 or any other scratch register. -/
theorem rv32i_correct (r : Regs 32) :
    run false rv32iCode r = some (Neg.specification (r 10)) :=
  corrected (r 10)

/-- RV32IMAC uses the same SUB and compresses the other four
instructions, saving eight bytes in the [body](../../../superoptimize/rv32imac/negate.shk). -/
def rv32imacCode : List UInt8 :=
  [0xb3, 0x05, 0xa0, 0x40, 0x6d, 0x8d, 0x7d, 0x85, 0x2d, 0x8d, 0x82, 0x80]

/-- The compressed instructions read and write the same registers,
so the same correction applies to every input. -/
theorem rv32imac_correct (r : Regs 32) :
    run true rv32imacCode r = some (Neg.specification (r 10)) :=
  corrected (r 10)

/-- RV64GC keeps the compressed logical operations, replacing SUB and
the shift with SUBW and SRAIW in the [14-byte body](../../../superoptimize/rv64gc/negate.shk). -/
def rv64gcCode : List UInt8 :=
  [0xbb, 0x05, 0xa0, 0x40, 0x6d, 0x8d, 0x1b, 0x55, 0xf5, 0x41, 0x2d, 0x8d, 0x82, 0x80]

/-- For every initial register file, including arbitrary high bits in
a0, the entire returned register represents the signed saturated result. -/
theorem rv64gc_correct (r : Regs 64) :
    run true rv64gcCode r = some (Neg.specification ((r 10).setWidth 32)) := by
  -- The two word instructions discard the upper input bits. Sign
  -- extension after SRAIW makes the mask cover the entire register.
  let x := (r 10).setWidth 32
  let opposite := (0 - x).signExtend 64
  change some ((((r 10 &&& opposite).setWidth 32).sshiftRight 31).signExtend 64 ^^^ opposite).toInt = _
  unfold opposite
  rw [BitVec.setWidth_and, low]

  -- Both operands of XOR now have replicated signs. Move the common
  -- sign extension outside XOR to recover the 32-bit correction.
  rw [← BitVec.signExtend_xor, BitVec.toInt_signExtend_of_le (by decide)]
  exact corrected x

def rv32iProbe : Probe where
  name := "rv32i/negate"
  code := rv32iCode
  Regs := Regs 32
  result := run false
  expected := fun r => Neg.specification (r 10)
  correct := rv32i_correct

def rv32imacProbe : Probe where
  name := "rv32imac/negate"
  code := rv32imacCode
  Regs := Regs 32
  result := run true
  expected := fun r => Neg.specification (r 10)
  correct := rv32imac_correct

def rv64gcProbe : Probe where
  name := "rv64gc/negate"
  code := rv64gcCode
  Regs := Regs 64
  result := run true
  expected := fun r => Neg.specification ((r 10).setWidth 32)
  correct := rv64gc_correct

end Superoptimize.RiscV
