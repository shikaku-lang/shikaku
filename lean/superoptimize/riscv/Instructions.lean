/-!
# What does each RISC-V instruction do to the register file?

The probes supply complete little-endian function bodies. For example,
0x82 followed by 0x80 encodes the two-byte C.JR x1 return on RV32IMAC
and RV64GC. The same two bytes cannot terminate an RV32I probe.

Follow the RISC-V unprivileged ISA, [RV32I](https://docs.riscv.org/reference/isa/unpriv/rv32)
and [RV64I](https://docs.riscv.org/reference/isa/unpriv/rv64), integer
computational instructions, [M](https://docs.riscv.org/reference/isa/unpriv/m-st-ext),
multiplication operations, and [C](https://docs.riscv.org/reference/isa/unpriv/c-st-ext),
integer computation and control transfer. The two profiles used here
either have both M and C (RV32IMAC, RV64GC) or neither (RV32I).

Observe the result in a0 (x10). The straight-line executor stops at
the return. Probes with a branch can also decode a block preceding
that branch. Instruction fetch, the destination of the return, and
timing, including any multiplier latency, are outside the model.
-/

set_option autoImplicit false

namespace Superoptimize.RiscV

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
def full {width : Nat} (hasMC : Bool) (w : Nat) (r : Regs width) : Option (Regs width) := do
  let op := w % 128
  let d := w / 2^7 % 32
  let f3 := w / 2^12 % 8
  let x := read r (w / 2^15 % 32)
  let n := w / 2^20 % 32
  let y := read r n
  let f7 := w / 2^25

  -- ADDW, SUBW, and SRAIW sign-extend their 32-bit results. The
  -- full-width AND and XOR can therefore see high bits, even
  -- though the intended Rust operation is on i32.
  let value ←
    if op = 0x33 ∧ f3 = 0 ∧ f7 = 0 then some (x + y)
    else if op = 0x3b ∧ f3 = 0 ∧ f7 = 0 ∧ width = 64 then
      some ((x.setWidth 32 + y.setWidth 32).signExtend width)
    else if op = 0x33 ∧ f3 = 0 ∧ f7 = 32 then some (x - y)
    else if op = 0x3b ∧ f3 = 0 ∧ f7 = 32 ∧ width = 64 then
      some ((x.setWidth 32 - y.setWidth 32).signExtend width)
    else if op = 0x33 ∧ f3 = 7 ∧ f7 = 0 then some (x &&& y)
    else if op = 0x13 ∧ f3 = 5 ∧ f7 = 32 ∧ width = 32 then some (x.sshiftRight n)
    else if op = 0x1b ∧ f3 = 5 ∧ f7 = 32 ∧ width = 64 then
      some (((x.setWidth 32).sshiftRight n).signExtend width)
    else if op = 0x33 ∧ f3 = 4 ∧ f7 = 0 then some (x ^^^ y)

    -- LUI replaces bits 11..0 by zeros before sign extension.
    -- The six-bit RV64 shift distance includes bit 25. A five-bit
    -- distance would misread a shift by 32 as a shift by zero.
    else if op = 0x37 then some ((BitVec.ofNat 32 (w / 4096 * 4096)).signExtend width)
    else if op = 0x13 ∧ f3 = 1 ∧ f7 = 0 ∧ width = 32 then some (x <<< n)
    else if op = 0x13 ∧ f3 = 5 ∧ w / 2^26 = 0 ∧ width = 64 then
      some (x >>> (w / 2^20 % 64))

    -- The signed product loop moves registers and initializes its
    -- accumulator and counter with ADDI immediates zero and one.
    -- The two shifts and OR rotate the one-bit counter to the left.
    else if op = 0x13 ∧ f3 = 0 ∧ w / 2^20 = 0 then some x
    else if op = 0x13 ∧ f3 = 0 ∧ w / 2^20 = 1 then some (x + 1)
    else if op = 0x13 ∧ f3 = 5 ∧ f7 = 0 ∧ width = 32 then some (x >>> n)
    else if op = 0x33 ∧ f3 = 6 ∧ f7 = 0 then some (x ||| y)

    -- RV64 uses SRAI on the full signed product. SEXT.W is ADDIW
    -- with immediate zero and therefore replicates bit 31.
    else if op = 0x13 ∧ f3 = 5 ∧ w / 2^26 = 16 ∧ width = 64 then
      some (x.sshiftRight (w / 2^20 % 64))
    else if op = 0x1b ∧ f3 = 0 ∧ w / 2^20 = 0 ∧ width = 64 then
      some ((x.setWidth 32).signExtend width)

    -- MUL and MULH on RV32 read the low and high halves of the same
    -- signed product. Signed and unsigned multiplication agree modulo
    -- 2^32. On RV64 the single MUL already gives all 64 result bits.
    else if hasMC ∧ op = 0x33 ∧ f7 = 1 ∧ width = 32 ∧ (f3 = 0 ∨ f3 = 1) then
      let p := x.signExtend 64 * y.signExtend 64
      some (if f3 = 0 then p.setWidth width else (p.sshiftRight 32).setWidth width)
    else if hasMC ∧ op = 0x33 ∧ f7 = 1 ∧ width = 64 ∧ f3 = 0 then some (x * y)
    else none
  return put r d value

/-- Compressed instructions in quadrant 2 use full register indices.
Quadrant 1 uses three-bit indices in bits 9..7 and 4..2 for x8 through
x15. For C.SRLI and C.SRAI, bit 12 extends the shift amount on RV64. -/
private def compressed {width : Nat} (h : Nat) (r : Regs width) : Option (Regs width) := do
  -- C.MV copies rs2 to rd. C.ADD adds rs2 to rd in place. Exclude
  -- zero fields, which can denote jumps, a breakpoint, or hints.
  if h % 4 = 2 then
    let d := h / 2^7 % 32
    let s := h / 2^2 % 32
    guard (d != 0 && s != 0)
    if h / 2^12 = 8 then return put r d (r s)
    guard (h / 2^12 == 9)
    return put r d (r d + r s)

  guard (h % 4 == 1)
  let d := 8 + h / 2^7 % 8
  let y := r (8 + h / 2^2 % 8)
  let amount := h / 2^12 % 2 * 32 + h / 2^2 % 32

  -- Bits 15..10 select the binary group, where 6..5 give the
  -- operation, or a shift with its high distance bit.
  let value ←
    if h / 2^10 = 0b100011 ∧ h / 2^5 % 4 = 3 then some (r d &&& y)
    else if h / 2^10 = 0b100011 ∧ h / 2^5 % 4 = 0 then some (r d - y)
    else if h / 2^10 = 0b100011 ∧ h / 2^5 % 4 = 1 then some (r d ^^^ y)
    else if h / 2^10 = 0b100011 ∧ h / 2^5 % 4 = 2 then some (r d ||| y)
    else if h / 2^13 = 4 ∧ h / 2^10 % 4 = 0 ∧ 0 < amount ∧ amount < width then
      some (r d >>> amount)
    else if h / 2^13 = 4 ∧ h / 2^10 % 4 = 1 ∧ 0 < amount ∧ amount < width then
      some ((r d).sshiftRight amount)
    else none
  return put r d value

/-- Run a sequence of two-byte instructions up to the next block
boundary. The public RV32IMAC subtraction tests a1 after ten bytes.
An incomplete parcel or an unmodeled instruction rejects the block. -/
def compressedBlock : List UInt8 → Regs 32 → Option (Regs 32)
  | [], r => some r
  | a :: b :: rest, r => do
    compressedBlock rest (← compressed (parcel a b) r)
  | _, _ => none

/-- The low two bits distinguish a compressed instruction from the
start of a longer one. Stop only at JALR x0, 0(x1) or C.JR x1 with
no bytes left. Reject any instruction outside the modeled subset. -/
def execute {width : Nat} (hasMC : Bool) : List UInt8 → Regs width → Option (BitVec width)
  | [0x67, 0x80, 0, 0], r => some (r 10)
  | [0x82, 0x80], r => if hasMC then some (r 10) else none
  | a :: b :: rest, r => do
    let h := parcel a b
    if h % 4 = 3 then
      let c :: d :: tail := rest | none
      execute hasMC tail (← full hasMC (h + 2^16 * parcel c d) r)
    else
      guard hasMC
      execute hasMC rest (← compressed h r)
  | _, _ => none

/-- Interpret the entire return register as a signed integer. -/
def run {width : Nat} (hasMC : Bool) (bytes : List UInt8) (r : Regs width) : Option Int :=
  (execute hasMC bytes r).map BitVec.toInt

/-- Sign extension changes none of the low 32 bits. A subsequent
word instruction can therefore discard the extension. -/
theorem low (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, ite_eq_left h]
  simp [h, show i < 64 by omega]

end Superoptimize.RiscV
