import Shikaku.ByteWire
import Shikaku.Pattern

/-!
# Where does the program start after recognizing a pattern?

Marker 03 keeps the [marker 02 contract table](ByteWire.lean) and
instruction stream. Between them it records the splits to recognize
before evaluating *any* Boolean. A split says how many fields to take
from each end of one view. Each field carries its width or byte count,
with a destination only if it binds a name. For example, matching a
tag byte before borrowing the middle and checking the last byte takes
one split, two literal fields, and a destination for the middle.

The decoder recovers the two lists of fields in memory order and leaves
the decision stream untouched. The [validator](PatternVM.lean) checks
names, types, lengths, and costs without relying on the compiler.
-/

set_option autoImplicit false

namespace Shikaku.Pattern

/-- Reserve eight framing bytes, up to 256 ten-byte contract rows, and
1,024 steps. A split header takes at most seven bytes. A field or body
instruction takes at most ten. No declared input length contributes. -/
def maxBytes : Nat := 8 + 256 * 10 + 1024 * 10

/-- The byte count of an exact span and the value of a literal occupy
a full word. This order describes the bytecode, independently of the
bit order used to parse data at runtime. -/
private def wide (n : UInt64) : List UInt8 :=
  [digit n 0, digit n 1, digit n 2, digit n 3, digit n 4, digit n 5, digit n 6, digit n 7]

private def putField : Field → List UInt8
  | .skip w => [0, w.toUInt8]
  | .bind w i => [1, w.toUInt8, i]
  | .literal w n => [2, w.toUInt8] ++ wide n
  | .discard k => [3] ++ wide k
  | .take i k => [4, i] ++ wide k

private def getField : List UInt8 → Option (Field × List UInt8)
  | 0 :: w :: tail => some (.skip w.toNat, tail)
  | 1 :: w :: i :: tail => some (.bind w.toNat i, tail)
  | 2 :: w :: a :: b :: c :: d :: e :: f :: g :: h :: tail =>
    some (.literal w.toNat (fromLE a b c d e f g h), tail)
  | 3 :: a :: b :: c :: d :: e :: f :: g :: h :: tail =>
    some (.discard (fromLE a b c d e f g h), tail)
  | 4 :: i :: a :: b :: c :: d :: e :: f :: g :: h :: tail =>
    some (.take i (fromLE a b c d e f g h), tail)
  | _ => none

private def getFields : Nat → List UInt8 → Option (List Field × List UInt8)
  | 0, bytes => some ([], bytes)
  | n+1, bytes => do
    let (first, more) ← getField bytes
    let (rest, tail) ← getFields n more
    return (first :: rest, tail)

/-- Counts can exceed 255, but 1,024 instructions suffice for any
admitted program. Test the count before descending into a list. -/
private def putCount (n : Nat) : List UInt8 := [n.toUInt8, (n / 256).toUInt8]

private def getCount : List UInt8 → Option (Nat × List UInt8)
  | a :: b :: tail =>
    let n := a.toNat + 256 * b.toNat
    if n ≤ 1024 then some (n, tail) else none
  | _ => none

private def putRest : Rest → List UInt8
  | .exact => [0]
  | .discard => [1]
  | .bind i => [2, i]

private def getRest : List UInt8 → Option (Rest × List UInt8)
  | 0 :: tail => some (.exact, tail)
  | 1 :: tail => some (.discard, tail)
  | 2 :: i :: tail => some (.bind i, tail)
  | _ => none

private def putSplit (s : Split) : List UInt8 :=
  [s.source] ++ putCount s.front.length ++ putRest s.rest ++ putCount s.back.length ++
    s.front.flatMap putField ++ s.back.flatMap putField

private def getSplit : List UInt8 → Option (Split × List UInt8)
  | [] => none
  | source :: bytes => do
    let (n, bytes) ← getCount bytes
    let (rest, bytes) ← getRest bytes
    let (m, bytes) ← getCount bytes
    let (front, bytes) ← getFields n bytes
    let (back, tail) ← getFields m bytes
    return (⟨source, front, rest, back⟩, tail)

private def getSplits : Nat → List UInt8 → Option (List Split × List UInt8)
  | 0, bytes => some ([], bytes)
  | n+1, bytes => do
    let (first, bytes) ← getSplit bytes
    let (rest, tail) ← getSplits n bytes
    return (first :: rest, tail)

/-- The compiler checks integer and count narrowing before writing.
A malformed independently supplied file must still pass validation. -/
def encode (p : Bytes.Program) (splits : List Split) : List UInt8 :=
  [0x53, 0x48, 0x4b, 3] ++ putCount p.contracts.length ++
    p.contracts.flatMap (fun (i, c) => Bytes.row i c) ++
    putCount splits.length ++ splits.flatMap putSplit ++ p.code.flatMap Bytes.Instr.encode

/-- Separate the two tables from the remaining decision bytes.
Only the validator calls this function on untrusted input, after
the total file length check. -/
def decode (bytes : List UInt8) :
    Option (List (UInt8 × Bytes.Contract) × List Split × List UInt8) := do
  let 0x53 :: 0x48 :: 0x4b :: 3 :: tail := bytes | none
  let (rows, tail) ← getCount tail
  guard (rows ≤ 256)
  let (contracts, tail) ← Bytes.readRows rows tail
  let (count, tail) ← getCount tail
  let (splits, body) ← getSplits count tail
  return (contracts, splits, body)

/-- A field width occupies one byte. The separate static check further
restricts widths to 1 through 64 and enforces literal ranges. -/
private def fitsField : Field → Bool
  | .skip n | .bind n _ | .literal n _ => decide (n < 256)
  | _ => true

private def fitsSplit (s : Split) : Bool :=
  decide (s.front.length ≤ 1024) && decide (s.back.length ≤ 1024) &&
    s.front.all fitsField && s.back.all fitsField

/-- These are the only bounds needed for lossless representation.
Smaller implementation limits, such as the combined instruction
budget, are enforced by validation after decoding. -/
def fitsWire (p : Bytes.Program) (splits : List Split) : Bool :=
  decide (p.contracts.length ≤ 256) && decide (splits.length ≤ 1024) &&
    splits.all fitsSplit

private theorem count_roundtrip (n : Nat) (tail : List UInt8) (fits : n ≤ 1024) :
    getCount (putCount n ++ tail) = some (n, tail) := by
  -- The high base-256 digit is at most four and hence survives the
  -- conversion to UInt8. Recombining both digits recovers the count.
  have eq : n % 256 + 256 * (n / 256 % 256) = n := by omega
  simp [putCount, getCount, eq, fits]

private theorem field_roundtrip (f : Field) (tail : List UInt8) (fits : fitsField f = true) :
    getField (putField f ++ tail) = some (f, tail) := by
  -- Decode integer widths without truncation. Whole words follow the
  -- same eight-digit identity as marker 02 literal operands.
  cases f <;> simp [fitsField] at fits <;>
    simp [putField, getField, wide, digits_roundtrip, Nat.mod_eq_of_lt, *]

private theorem fields_roundtrip (fs : List Field) (tail : List UInt8)
    (fits : fs.all fitsField = true) :
    getFields fs.length (fs.flatMap putField ++ tail) = some (fs, tail) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    -- Recovering the first field leaves every remaining byte, even
    -- when the next field or the first instruction begins with zero.
    simp only [List.all_cons, Bool.and_eq_true] at fits
    obtain ⟨one, more⟩ := fits
    simp only [List.flatMap_cons, List.length_cons, List.append_assoc, getFields,
      field_roundtrip _ _ one, ih more, bind, Option.bind_some, pure]

private theorem rest_roundtrip (r : Rest) (tail : List UInt8) :
    getRest (putRest r ++ tail) = some (r, tail) := by
  cases r <;> rfl

private theorem split_roundtrip (s : Split) (tail : List UInt8) (fits : fitsSplit s = true) :
    getSplit (putSplit s ++ tail) = some (s, tail) := by
  -- The two counts determine exactly where to stop reading each
  -- field list. Reading the suffix must leave the caller's full tail.
  simp only [fitsSplit, Bool.and_eq_true, decide_eq_true_eq] at fits
  obtain ⟨⟨⟨n, m⟩, front⟩, back⟩ := fits
  simp only [putSplit, List.append_assoc, List.cons_append, List.nil_append, getSplit,
    count_roundtrip _ _ n, rest_roundtrip, count_roundtrip _ _ m,
    fields_roundtrip _ _ front, fields_roundtrip _ _ back, Option.bind_some, bind, pure]

private theorem splits_roundtrip (ss : List Split) (tail : List UInt8)
    (fits : ss.all fitsSplit = true) :
    getSplits ss.length (ss.flatMap putSplit ++ tail) = some (ss, tail) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.all_cons, Bool.and_eq_true] at fits
    obtain ⟨one, more⟩ := fits
    simp only [List.flatMap_cons, List.length_cons, List.append_assoc, getSplits,
      split_roundtrip _ _ one, ih more, bind, Option.bind_some, pure]

/-- Reading back every encoded field gives the same pattern program.
This includes the complete input contracts and the *unmodified* suffix
of decision instructions, in their original order. -/
theorem roundtrip (p : Bytes.Program) (splits : List Split) (fits : fitsWire p splits = true) :
    decode (encode p splits) = some (p.contracts, splits, p.code.flatMap Bytes.Instr.encode) := by
  -- Contract rows and patterns have independent counts. The row
  -- theorem accepts arbitrary trailing bytes, including the splits.
  simp only [fitsWire, Bool.and_eq_true, decide_eq_true_eq] at fits
  obtain ⟨⟨n, m⟩, fields⟩ := fits
  have limit : p.contracts.length ≤ 1024 := by omega
  simp only [encode, List.append_assoc, List.cons_append, List.nil_append, decode,
    count_roundtrip _ _ limit, Bytes.rows_roundtrip, count_roundtrip _ _ m,
    splits_roundtrip _ _ fields, bind, pure, guard, n, ite_true, Option.bind_some]

end Shikaku.Pattern
