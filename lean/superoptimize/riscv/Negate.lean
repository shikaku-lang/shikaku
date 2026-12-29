import Abs
import Probe

/-!
# Which parts of an RV32 negation still work on RV64?

Negating the smallest signed 32-bit integer wraps back to the same
negative value. The shared [arithmetic proof](../Abs.lean) explains why
ANDing the input with its wrapping opposite can detect this case.
Check the actual encodings of the isolated `negate_ct` functions here.

The model follows the RISC-V unprivileged ISA, [RV32I](https://docs.riscv.org/reference/isa/unpriv/rv32)
and [RV64I](https://docs.riscv.org/reference/isa/unpriv/rv64), integer
computational instructions, and [C](https://docs.riscv.org/reference/isa/unpriv/c-st-ext),
integer computation and control transfer. Assume normal straight-line
execution through the return. Observe the signed value in a0 (x10).
Instruction fetch, the destination of the return, and timing are outside
the model.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV
open Abs (Word)

/-- The width is 32 for RV32 and 64 for RV64. Operand fields are
at most five bits, so indices above x31 are never read. -/
abbrev Regs (width : Nat) := Nat → BitVec width

/-- Instructions arrive in little-endian 16-bit parcels. -/
private def parcel (lo hi : UInt8) := lo.toNat + 256 * hi.toNat

/-- Read a register as zero when its index is zero, even if the
initial register table contains a different value there. -/
private def read {width : Nat} (r : Regs width) (i : Nat) :=
  if i = 0 then 0#width else r i

private def put {width : Nat} (r : Regs width) (d : Nat) (v : BitVec width) : Regs width :=
  fun i => if i = d ∧ d ≠ 0 then v else r i

/-- In a 32-bit instruction, bits 11..7 select rd, 19..15 select rs1,
and 24..20 hold either rs2 or the shift distance for RV32I. Bits
14..12 and 31..25 refine the seven-bit opcode. -/
private def full {width : Nat} (w : Nat) (r : Regs width) : Option (Regs width) := do
  let op := w % 128
  let d := w / 2^7 % 32
  let f3 := w / 2^12 % 8
  let x := read r (w / 2^15 % 32)
  let n := w / 2^20 % 32
  let y := read r n
  let f7 := w / 2^25

  -- SUBW and SRAIW take 32-bit operands and sign-extend their 32-bit
  -- results. The full-width AND and XOR can therefore see high bits,
  -- even though the intended Rust operation is on i32.
  let value ←
    if op = 0x33 ∧ f3 = 0 ∧ f7 = 32 then some (x - y)
    else if op = 0x3b ∧ f3 = 0 ∧ f7 = 32 ∧ width = 64 then
      some ((x.setWidth 32 - y.setWidth 32).signExtend width)
    else if op = 0x33 ∧ f3 = 7 ∧ f7 = 0 then some (x &&& y)
    else if op = 0x13 ∧ f3 = 5 ∧ f7 = 32 ∧ width = 32 then some (x.sshiftRight n)
    else if op = 0x1b ∧ f3 = 5 ∧ f7 = 32 ∧ width = 64 then
      some (((x.setWidth 32).sshiftRight n).signExtend width)
    else if op = 0x33 ∧ f3 = 4 ∧ f7 = 0 then some (x ^^^ y)
    else none
  return put r d value

/-- C.AND, C.XOR, and C.SRAI all overwrite their first operand. The
three-bit register indices in bits 9..7 and 4..2 name x8 through x15.
For C.SRAI, bit 12 extends the five low shift bits on RV64. -/
private def compressed {width : Nat} (h : Nat) (r : Regs width) : Option (Regs width) := do
  guard (h % 4 == 1)
  let d := 8 + h / 2^7 % 8
  let y := r (8 + h / 2^2 % 8)
  let amount := h / 2^12 % 2 * 32 + h / 2^2 % 32

  -- Bits 15..10 select the binary group, where 6..5 give the
  -- operation, or the arithmetic shift with its high distance bit.
  let value ←
    if h / 2^10 = 0b100011 ∧ h / 2^5 % 4 = 3 then some (r d &&& y)
    else if h / 2^10 = 0b100011 ∧ h / 2^5 % 4 = 1 then some (r d ^^^ y)
    else if h / 2^13 = 4 ∧ h / 2^10 % 4 = 1 ∧ 0 < amount ∧ amount < width then
      some ((r d).sshiftRight amount)
    else none
  return put r d value

/-- The low two bits distinguish a compressed instruction from the
start of a longer one. Stop only at JALR x0, 0(x1) or C.JR x1 with
no bytes left. Reject any instruction outside the modeled subset. -/
def run {width : Nat} (hasC : Bool) : List UInt8 → Regs width → Option Int
  | [0x67, 0x80, 0, 0], r => some (r 10).toInt
  | [0x82, 0x80], r => if hasC then some (r 10).toInt else none
  | a :: b :: rest, r => do
    let h := parcel a b
    if h % 4 = 3 then
      let c :: d :: tail := rest | none
      run hasC tail (← full (h + 2^16 * parcel c d) r)
    else
      guard hasC
      run hasC rest (← compressed h r)
  | _, _ => none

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

/-- Sign extension changes none of the low 32 bits. SRAIW will read
only these bits of the AND with the sign-extended SUBW result. -/
private theorem low (x : Word) : (x.signExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, ite_eq_left h]
  simp [h, show i < 64 by omega]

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
