import Shikaku.Parser

/-!
# What does a verifier need before it can compare fingerprints?

The [fingerprint](../../examples/fingerprint.shk) has two slots, one
exactly 32 bytes and one bounded by 64. A header describes both before
the first load. [RFC 0002](../../rfcs/0002-byte-inputs.md) requires even
an unused slot to survive compilation. See the [format](../../docs/GRAMMAR.md#byte-contracts)
and the independent [Rust decoder](../../rust/src/bytes.rs).
-/

set_option autoImplicit false

namespace Shikaku.Bytes

/-- The original scalar operators keep their encodings and semantics.
A byte load yields a reference which only length and equality consume. -/
inductive Instr where
  | scalar (op : Shikaku.Op)
  | load (slot : UInt8)
  | len
  | equal

/-- The contract table uses ascending slot order, with gaps allowed.
The decoder and validator check that invariant before a run. -/
structure Program where
  contracts : List (UInt8 × Contract)
  code : List Instr

/-- A two-byte count distinguishes no rows (invalid) from all 256.
Every row adds ten bytes, and even a wide literal occupies ten bytes. -/
def maxBytes : Nat := 6 + 10 * 256 + 10 * 1024

/-- Reuse both the compact and the wide scalar encodings unchanged.
Only the new load has a variable operand. -/
def Instr.encode : Instr → List UInt8
  | .scalar op => op.encode
  | .load i => [16, i]
  | .len => [17, 0]
  | .equal => [18, 0]

/-- The tag preserves the distinction between exactly zero and at
most zero. The length always occupies eight little-endian bytes. -/
def row (i : UInt8) (c : Contract) : List UInt8 :=
  let tag : UInt8 := match c with
    | .exact _ => 0
    | .bounded _ => 1
  let n := c.limit
  [i, tag, digit n 0, digit n 1, digit n 2, digit n 3,
    digit n 4, digit n 5, digit n 6, digit n 7]

/-- Encode only after checking the table size and order. Slot numbers
are explicit so a gap needs no filler row and imposes no contract. -/
def Program.encode (p : Program) : List UInt8 :=
  let n := p.contracts.length
  [0x53, 0x48, 0x4b, 2, n.toUInt8, (n / 256).toUInt8] ++
    p.contracts.flatMap (fun (i, c) => row i c) ++ p.code.flatMap Instr.encode

/-- Separate the table before decoding instructions. Consume exactly
`count` complete rows or reject, even if the last length resembles code. -/
private def readRows : Nat → List UInt8 → Option (List (UInt8 × Contract) × List UInt8)
  | 0, bytes => some ([], bytes)
  | k + 1, i :: tag :: a :: b :: c :: d :: e :: f :: g :: h :: rest => do
    let n := fromLE a b c d e f g h
    let contract ← match tag with
      | 0 => some (Contract.exact n)
      | 1 => some (Contract.bounded n)
      | _ => none
    let (rows, code) ← readRows k rest
    return ((i, contract) :: rows, code)
  | _, _ => none

/-- Reading the emitted table preserves every slot and contract and
leaves the instruction stream untouched, for any suffix. -/
theorem rows_roundtrip (rows : List (UInt8 × Contract)) (tail : List UInt8) :
    readRows rows.length (rows.flatMap (fun (i, c) => row i c) ++ tail) = some (rows, tail) := by
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    -- The tag selects the original constructor. Reconstructing the
    -- bound uses the same base-256 identity as a scalar wide literal.
    obtain ⟨i, c⟩ := head
    simp only [row, Contract.limit] at ih
    cases c <;> simp [row, Contract.limit, readRows, digits_roundtrip, ih]

/-- Decode at most 1,024 instructions. Reject an odd trailing byte.
A wide literal consumes its payload before any further opcode test. -/
private def readCode : Nat → List UInt8 → Option (List Instr)
  | _, [] => some []
  | 0, _ => none
  | _, [_] => none
  | k + 1, op :: arg :: rest => do
    if op == 14 then
      let a :: b :: c :: d :: e :: f :: g :: h :: tail := rest | none
      let n := fromLE a b c d e f g h
      guard (arg == 0 && decide (256 ≤ n.toNat))
      return .scalar (.lit n) :: (← readCode k tail)
    let first ← match op, arg with
      | 16, i => some (Instr.load i)
      | 17, 0 => some Instr.len
      | 18, 0 => some Instr.equal
      | _, _ => (Op.decode op arg).map Instr.scalar
    return first :: (← readCode k rest)

/-- A strictly increasing list of byte-sized keys has at most 256
entries. Checking adjacent keys suffices by transitivity of order. -/
def ordered : List (UInt8 × Contract) → Bool
  | [] => false
  | [_] => true
  | (i, _) :: ((j, c) :: tail) => decide (i < j) && ordered ((j, c) :: tail)

/-- Recover the canonical framing from bytes alone. Resource and
stack checks follow in [ByteVM](ByteVM.lean). -/
def decode (bytes : List UInt8) : Option Program := do
  guard (bytes.length ≤ maxBytes)
  let 0x53 :: 0x48 :: 0x4b :: 2 :: lo :: hi :: body := bytes | none
  let n := lo.toNat + 256 * hi.toNat
  guard (1 ≤ n ∧ n ≤ 256)
  let (rows, code) ← readRows n body
  guard (ordered rows)
  return ⟨rows, ← readCode 1024 code⟩

end Shikaku.Bytes
