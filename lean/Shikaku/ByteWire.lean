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
def readRows : Nat → List UInt8 → Option (List (UInt8 × Contract) × List UInt8)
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

/-- Each instruction spends one unit of decoding fuel. Even the eight
extra bytes of a wide literal leave the suffix intact. -/
private theorem readCode_cons (i : Instr) (tail : List UInt8) (k : Nat) :
    readCode (k + 1) (i.encode ++ tail) = (do return i :: (← readCode k tail)) := by
  cases i with
  | scalar op =>
    cases op with
    | bool b => cases b <;> rfl
    | sumCmp cmp => cases cmp <;> rfl
    | bits test => cases test <;> rfl
    | lit n =>
      -- The compact operand reproduces values up to 255 exactly.
      -- For 256 and above, the decoder checks that all eight digits
      -- together describe a number outside the compact range.
      by_cases small : n.toNat < 256
      · have narrow : n.toUInt8.toUInt64 = n := by
          apply UInt64.toNat_inj.mp
          simp [Nat.mod_eq_of_lt small]
        simp only [Instr.encode, Op.encode, ite_eq_left small]
        change (do return Instr.scalar (.lit n.toUInt8.toUInt64) :: (← readCode k tail)) = _
        rw [narrow]
      · have wide : 256 ≤ n.toNat := by omega
        simp [Instr.encode, Op.encode, small, readCode, digits_roundtrip, wide, guard]
    | _ => rfl
  | _ => rfl

/-- A fuel shortage rejects the file instead of dropping instructions.
With enough fuel, induction on the suffix recovers the original code. -/
private theorem readCode_encode (code : List Instr) (k : Nat) :
    readCode k (code.flatMap Instr.encode) = if code.length ≤ k then some code else none := by
  induction code generalizing k with
  | nil => simp [readCode]
  | cons i rest ih =>
    cases k with
    | zero =>
      -- The empty file decodes to no instructions. A single instruction
      -- decodes to a singleton, so its encoding cannot be empty.
      have head : i.encode ≠ [] := by
        intro empty
        have one := readCode_cons i [] 0
        simp [empty, readCode] at one
      rw [readCode.eq_2 _ (by simp [head])]
      simp
    | succ k =>
      rw [List.flatMap_cons, readCode_cons, ih]
      by_cases fits : rest.length ≤ k <;> simp [fits]

/-- Whenever the verifier decodes the serialized program, the result
has exactly the original rows and instructions. The contract bound
prevents the count in the header from wrapping during serialization. -/
theorem decode_encode_of_valid (p : Program) (valid : (decode p.encode).isSome)
    (count : p.contracts.length ≤ 256) : decode p.encode = some p := by
  -- Even at 256 slots the high digit is at most one. Recovering this
  -- count places the first opcode immediately after the last row.
  have digits : p.contracts.length % 256 + 256 * (p.contracts.length / 256 % 256) =
      p.contracts.length := by omega
  obtain ⟨q, decoded⟩ := Option.isSome_iff_exists.mp valid
  rw [decoded]

  -- A successful decode passes the size and ordering guards. The two
  -- round trips then fix both fields of the decoder's result.
  simp [decode, Program.encode, digits, rows_roundtrip, readCode_encode,
    Option.bind_eq_some_iff, guard] at decoded
  obtain ⟨_, _, _, _, ⟨_, rfl⟩, rfl⟩ := decoded
  rfl

end Shikaku.Bytes
