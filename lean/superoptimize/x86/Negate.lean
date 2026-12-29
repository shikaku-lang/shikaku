import x86.WordOps

/-!
# Which word does the i686 probe negate?

The [pattern](../../../superoptimize/x86/negate.shk) checks a stack
load followed by operations on EAX and ECX. The argument starts at
ESP + 4, just past the four-byte return address. Model a valid stack
in a flat address space. Read the input once, before the register
operations in [WordOps](WordOps.lean).
-/

set_option autoImplicit false

namespace Superoptimize.X86
open Abs (Word)

/-- The load reads a little-endian 32-bit word at a byte address.
The model assumes the access succeeds. No instruction stores to memory. -/
structure Entry where
  regs : Regs
  load32 : Word → Word

/-- Complete negate_ct function in increasing address order. -/
def code : List UInt8 :=
  [0x8b, 0x44, 0x24, 0x04, 0x89, 0xc1, 0xf7, 0xd9,
   0x21, 0xc8, 0xc1, 0xf8, 0x1f, 0x31, 0xc8, 0xc3]

/-- Decode MOV r32, [ESP + disp8]. See Intel SDM, volume 2,
chapter 2 for the ModR/M and SIB addressing tables. -/
def result (bytes : List UInt8) (r : Entry) : Option Int := do
  -- Mode 01 and r/m 100 require one displacement byte and a SIB
  -- byte. SIB 0x24 uses no index and selects ESP as the base.
  let 0x8b :: m :: 0x24 :: disp :: rest := bytes | none
  guard (m.toNat / 64 == 1 && m.toNat % 8 == 4)
  let dst := m.toNat / 8 % 8

  -- Sign extend the byte offset before adding it to ESP. Continue
  -- decoding immediately after the four-byte load.
  let addr := r.regs 4 + disp.toBitVec.signExtend 32
  run rest (put r.regs dst (r.load32 addr))

/-- For all initial registers and stack contents, EAX returns the
saturated opposite of the argument at ESP + 4. -/
theorem negate_correct (r : Entry) :
    result code r = some (Neg.specification (r.load32 (r.regs 4 + 4))) := by
  -- ECX holds the wrapping opposite. EAX holds the broadcast mask.
  -- XOR in this order agrees with the equation in Neg.xor_correct
  -- because each bit of the result is symmetric in its two operands.
  let x := r.load32 (r.regs 4 + 4)
  change some ((x &&& -x).sshiftRight 31 ^^^ -x).toInt = _
  rw [BitVec.xor_comm]
  exact congrArg some (Neg.xor_correct x)

def negateProbe : Probe where
  name := "x86/negate"
  code := code
  Regs := Entry
  result := result
  expected := fun r => Neg.specification (r.load32 (r.regs 4 + 4))
  correct := negate_correct

end Superoptimize.X86
