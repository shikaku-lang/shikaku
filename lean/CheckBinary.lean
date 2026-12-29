import Shikaku.Binary

/-!
# Test the binary pattern model against independent encodings

[The model](Shikaku/Binary.lean) specifies bit extraction and how
a split partitions its input. These examples supply the bytes directly
and fix the expected fields without going through the compiler.
-/

set_option autoImplicit false

namespace BinaryPatterns

-- One byte cannot supply both markers. At exactly two bytes the
-- middle is empty. An internal copy of the trailer belongs to it.
example : cut 1 1 [1] = none := by decide
example : cut 1 1 [1, 255] = some ([1], [], [255]) := by decide
example : cut 1 1 [1, 255, 255] = some ([1], [255], [255]) := by decide

-- A fixed header and checksum leave at most four bytes of payload
-- in a ten-byte frame. Both boundaries still work at length six.
example : cut 4 2 [1, 2, 3, 4, 5, 6] = some ([1, 2, 3, 4], [], [5, 6]) := by decide
example : cut 4 2 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] =
    some ([1, 2, 3, 4], [5, 6, 7, 8], [9, 10]) := by decide

/-- A failed input contract or pattern supplies no Boolean to negate.
Only after recognition can the predicate accept or deny the input. -/
inductive Outcome where
  | admissionFailure
  | recognitionFailure
  | decision (answer : Bool)
  deriving DecidableEq

/-- The record starts with a four-bit tag, an eight-bit count, and a
four-bit kind. The count straddles two bytes. It claims a length in
bytes, so compare eight times its value with the suffix length in bits.
It never controls how much data the reader takes. -/
def recordFits (data : List UInt8) : Outcome :=
  if data.length > 257 then .admissionFailure
  else
    match split [4, 8, 4] (octets data) with
    | some ([2, count, kind], body) => .decision (decide (kind = 4 ∧ 8 * count = body.length))
    | _ => .recognitionFailure

example : recordFits [0x20, 4, 0, 0x91] = .decision false := by decide
example : recordFits [0x20, 0x24, 0, 0x91] = .decision true := by decide
example : recordFits [0x21, 0x24, 0, 0x91] = .decision false := by decide
example : recordFits [0x20, 4] = .decision true := by decide
example : recordFits [0x20] = .recognitionFailure := by decide
example : recordFits [0x20, 5] = .decision false := by decide
example : recordFits [0x30, 4] = .recognitionFailure := by decide

-- Reading backwards, the fields and the exact suffix fix every bit.
example (data : Bits) (h : split [4, 8, 4] data = some ([2, 2, 4], octets [0, 0x91])) :
    data = octets [0x20, 0x24, 0, 0x91] :=
  unique_input (sound h) (sound (by decide))

-- One field straddles two octets. Its value is BC in hexadecimal.
example : split [4, 8, 4] (octets [0xAB, 0xCD]) = some ([10, 188, 13], []) := by decide

-- At a four-bit offset, a full word touches nine bytes. Its first and
-- last four bits share those bytes with the neighboring fields.
example : split [4, 64, 4] (octets [0xAF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFB]) =
    some ([10, 2^64 - 1, 11], []) := by decide

-- A short instruction cannot borrow the first byte a second time.
example : split [8, 8] (octets [2]) = none := by decide

/-!
## Reading an AArch64 ADD in a byte frame

The [ADD immediate diagram](https://support.arm.com/documentation/ddi0602/2023-06/Base-Instructions/ADD--immediate---Add--immediate--)
numbers the destination from bit 0 and the source from bit 5. In
memory the low byte comes first. Splitting the word at each byte
boundary leaves three low bits of the source and six of the immediate
before their respective high fields. See the RFC for the bit table.
-/
namespace A64

def widths := [3, 5, 6, 2, 1, 1, 6, 8]

/-- The fixed zero at bit 23 and high byte 0x91 identify the format.
A wrong register, shift, or immediate makes the policy false. The
rest can hold up to four more bytes after the first instruction. -/
def addOne (code : List UInt8) : Outcome :=
  if code.length > 8 then .admissionFailure
  else
    match split widths (octets code) with
    | some ([rnLo, rd, immLo, rnHi, 0, sh, immHi, 145], _) =>
      .decision (decide (rd = 0 ∧ rnHi = 0 ∧ rnLo = 1 ∧ sh = 0 ∧ immHi = 0 ∧ immLo = 1))
    | _ => .recognitionFailure

/-- Here the opcode bits are part of the decision. A complete SUB
is a negative example. A truncated word still has no decision. -/
def isAdd (code : List UInt8) : Outcome :=
  if code.length > 8 then .admissionFailure
  else
    match split [8, 8, 1, 7, 8] (octets code) with
    | some ([_, _, fixed, _, op], _) => .decision (decide (fixed = 0 ∧ op = 145))
    | _ => .recognitionFailure

/-- The entry receives the entire frame in slot zero. Reserve both
markers before passing the enclosed bytes to the instruction rule. -/
def framedAdd (wire : List UInt8) : Outcome :=
  if wire.length > 10 then .admissionFailure
  else
    match cut 1 1 wire with
    | some ([1], code, [255]) => addOne code
    | _ => .recognitionFailure

-- The fourth byte must come from the code. In the truncated frame
-- the trailer is still present and cannot complete the instruction.
example : framedAdd [1, 0x20, 4, 0, 0x91, 255] = .decision true := by decide
example : framedAdd [1, 0x20, 4, 0, 255] = .recognitionFailure := by decide
example : framedAdd [1, 0x20, 4, 0, 0x91, 254] = .recognitionFailure := by decide
example : framedAdd [1, 255] = .recognitionFailure := by decide
example : framedAdd (List.replicate 11 0) = .admissionFailure := by decide

-- An additional instruction stays in the suffix. Changing any of
-- the six policy fields alone makes an otherwise valid ADD fail.
example : addOne [0x20, 4, 0, 0x91] = .decision true := by decide
example : addOne [0x20, 4, 0, 0x91, 0, 8, 0, 0x91] = .decision true := by decide
example : split widths (octets [0x20, 4, 0, 0x91, 0, 8, 0, 0x91]) =
    some ([1, 0, 1, 0, 0, 0, 0, 145], octets [0, 8, 0, 0x91]) := by decide
example : addOne [0x24, 4, 0, 0x91] = .decision false := by decide
example : addOne [0x20, 5, 0, 0x91] = .decision false := by decide
example : addOne [0, 4, 0, 0x91] = .decision false := by decide
example : addOne [0x20, 4, 0x40, 0x91] = .decision false := by decide
example : addOne [0x20, 4, 1, 0x91] = .decision false := by decide
example : addOne [0x20, 0x24, 0, 0x91] = .decision false := by decide
example : addOne [0x20, 5, 1, 0x91] = .decision false := by decide

-- Moving a literal into the decision matters for both fixed fields.
example : addOne [0x20, 4, 0, 0xD1] = .recognitionFailure := by decide
example : addOne [0x20, 4, 0x80, 0x91] = .recognitionFailure := by decide
example : addOne [0x20, 4, 0] = .recognitionFailure := by decide
example : isAdd [0x20, 4, 0, 0x91] = .decision true := by decide
example : isAdd [0x20, 4, 0, 0xD1] = .decision false := by decide
example : isAdd [0x20, 4, 0x80, 0x91] = .decision false := by decide
example : isAdd [0x20, 4, 0] = .recognitionFailure := by decide

/-- Requiring exactly ADD X0, X1, #3 with no remaining bits fixes
every bit of the candidate. This is an encoding theorem only. -/
theorem add_three (data : Bits)
    (h : split widths data = some ([1, 0, 3, 0, 0, 0, 0, 145], [])) :
    data = octets [0x20, 0x0C, 0, 0x91] :=
  unique_input (sound h) (sound (by decide))

end A64

-- In Thumb, the high five bits of the first halfword live in the
-- second byte. A fixed first split can expose a length discriminator.
-- It cannot itself decide whether to fetch the next halfword.
example : split [8, 5, 3] (octets [0x00, 0xBF]) = some ([0, 23, 7], []) := by decide
example : split [8, 5, 3] (octets [0xAF, 0xF3, 0x00, 0x80]) =
    some ([175, 30, 3], octets [0, 0x80]) := by decide

-- For RV32C and RV64C the low two bits distinguish a compressed
-- parcel. When both are set, the next three bits matter as well.
example : split [3, 3, 2, 8] (octets [0x01, 0x00]) =
    some ([0, 0, 1, 0], []) := by decide
example : split [3, 3, 2, 8] (octets [0xE3, 0x8E, 0x20, 0xFE]) =
    some ([7, 0, 3, 142], octets [0x20, 0xFE]) := by decide

-- The same x86 bytes admit either split. Only the execution mode
-- tells us whether 48 is a prefix or a complete instruction.
example : split [8] (octets [0x48, 0x83, 0xC0, 0xFF]) =
    some ([72], octets [0x83, 0xC0, 0xFF]) := by decide
example : split [8, 8, 2, 3, 3, 8] (octets [0x48, 0x83, 0xC0, 0xFF]) =
    some ([72, 131, 3, 0, 0, 255], []) := by decide

-- A WebAssembly integer group has one continuation bit and seven
-- payload bits. Two encodings of -1 leave different byte counts.
example : split [8, 1, 7] (octets [0x41, 0x7F]) =
    some ([65, 0, 127], []) := by decide
example : split [8, 1, 7] (octets [0x41, 0xFF, 0x7F]) =
    some ([65, 1, 127], octets [0x7F]) := by decide

/-- info: 'BinaryPatterns.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms roundtrip

/-- info: 'BinaryPatterns.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound

/-- info: 'BinaryPatterns.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms complete

/-- info: 'BinaryPatterns.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unique

/-- info: 'BinaryPatterns.unique_input' does not depend on any axioms -/
#guard_msgs in
#print axioms unique_input

/-- info: 'BinaryPatterns.succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms succeeds

/-- info: 'BinaryPatterns.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_iff

/-- info: 'BinaryPatterns.compose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms compose

/-- info: 'BinaryPatterns.byte_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byte_suffix

/-- info: 'BinaryPatterns.cut_isSome_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms cut_isSome_iff

/-- info: 'BinaryPatterns.cut_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_eq_some_iff

/-- info: 'BinaryPatterns.cut_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_length

/-- info: 'BinaryPatterns.A64.add_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms A64.add_three

/-!
## Reading a pi32v2 arithmetic right shift

The [16-bit ASR encoding](https://github.com/fm1-rust/pi32v2-lean/blob/c80da73d30c256c00bb8a64132cbb29ab9d66558/Pi32v2.lean)
stores the low byte first. Read each byte from its most significant bit.
In memory order the pattern is `1sss1ddd 101nnnnn`. The first byte
selects source s and destination d. The second gives the count field n.
This example checks the encoding only. It assumes an instruction boundary.
-/

namespace Asr

/-- The fixed ones in the first byte contribute 128 + 8. The source
begins at bit 4. The second byte starts with binary 101, or 5 x 32.
Both sums fit in a byte even at the largest register and field values. -/
def encode (src dst : Fin 8) (field : Fin 32) : List UInt8 :=
  [UInt8.ofNat (136 + 16 * src.val + dst.val), UInt8.ofNat (160 + field.val)]

def widths := [1, 3, 1, 3, 3, 5]

/-- Decode exactly one instruction. The split binds six numbers before
the decoder checks the fixed values 1, 1, and 5. A field of zero means
32, so the effective count needs more than the five stored bits. -/
def decode (code : List UInt8) : Option (Nat × Nat × Nat) :=
  match split widths (octets code) with
  | some ([1, src, 1, dst, 5, field], []) =>
    some (src, dst, if field = 0 then 32 else field)
  | _ => none

/-- Every encoded instruction exposes the original fields and the
untouched suffix, including when another instruction follows it. -/
theorem split_encode (src dst : Fin 8) (field : Fin 32) (tail : List UInt8) :
    split widths (octets (encode src dst field ++ tail)) =
      some ([1, src.val, 1, dst.val, 5, field.val], octets tail) := by
  -- Check the 64 register pairs and the 32 count fields independently.
  -- These equalities connect the numeric byte encoder to the bit writer.
  have lo : ∀ s d : Fin 8, put 8 (UInt8.ofNat (136 + 16 * s.val + d.val)).toNat =
      put 1 1 ++ put 3 s.val ++ put 1 1 ++ put 3 d.val := by decide
  have hi : ∀ n : Fin 32, put 8 (UInt8.ofNat (160 + n.val)).toNat =
      put 3 5 ++ put 5 n.val := by decide

  -- Build a Splits derivation from the field bounds. Completeness
  -- then guarantees the reader recovers these bindings for any tail.
  apply complete
  simp only [encode, octets, List.cons_append, List.nil_append, List.flatMap_cons, lo, hi,
    List.append_assoc]
  exact .cons (by decide) (.cons src.isLt (.cons (by decide) (.cons dst.isLt
    (.cons (by decide) (.cons field.isLt .nil)))))

/-- The exact decoder consumes both bytes and maps the count once. -/
theorem decode_encode (src dst : Fin 8) (field : Fin 32) :
    decode (encode src dst field) =
      some (src.val, dst.val, if field.val = 0 then 32 else field.val) := by
  -- With an empty suffix the exact pattern accepts the entire input.
  have fields := split_encode src dst field []
  rw [List.append_nil] at fields
  rw [decode, fields]
  rfl

example : decode [0x88, 0xA7] = some (0, 0, 7) := by decide
example : decode [0x8B, 0xA0] = some (0, 3, 32) := by decide

-- Flip each fixed field in turn, then vary the length of the input.
example : decode [0x08, 0xA7] = none := by decide
example : decode [0x80, 0xA7] = none := by decide
example : decode [0x88, 0x87] = none := by decide
example : decode [0x88] = none := by decide
example : decode [0x88, 0xA7, 0xFF] = none := by decide

-- A prefix pattern on that same three-byte input preserves the last byte.
example : split widths (octets [0x88, 0xA7, 0xFF]) =
    some ([1, 0, 1, 0, 5, 7], octets [0xFF]) := by decide

/-- The same recognition rules apply to a stream of instructions. -/
def bySeven (code : List UInt8) : Outcome :=
  if code.length > 4 then .admissionFailure
  else
    match split widths (octets code) with
    | some ([1, src, 1, dst, 5, field], _) => .decision (decide (src = dst ∧ field = 7))
    | _ => .recognitionFailure

example : bySeven [0x88, 0xA7] = .decision true := by decide
example : bySeven [0x88, 0xA7, 0x88, 0xA1] = .decision true := by decide
example : bySeven [0x8B, 0xA7] = .decision false := by decide
example : bySeven [0x88, 0xA0] = .decision false := by decide
example : bySeven [0x88, 0x87] = .recognitionFailure := by decide
example : bySeven [0x88] = .recognitionFailure := by decide
example : bySeven [0x88, 0xA7, 0x88, 0xA1, 0] = .admissionFailure := by decide

/-- Fixing the fields fixes the entire bit string once the suffix is
given. This also checks that the second shift starts at the right byte. -/
example (code : Bits) (h : split widths code =
    some ([1, 0, 1, 0, 5, 7], octets [0x88, 0xA1])) :
    code = octets [0x88, 0xA7, 0x88, 0xA1] :=
  unique_input (sound h) (sound (by decide))

/-- Check the three encoded fields directly. If either input represents
32, the result must also represent 32. Otherwise only the sum can
saturate. These are the four count requirements in the RFC. -/
abbrev counts (a b c : Nat) : Prop :=
  (a ≠ 0 ∨ c = 0) ∧ (b ≠ 0 ∨ c = 0) ∧
  (a + b = c ∨ c = 0) ∧ (c ≠ 0 ∨ a = 0 ∨ b = 0 ∨ 32 ≤ a + b)

def amount (field : Fin 32) : Nat := if field.val = 0 then 32 else field.val

/-- The policy compares five-bit encodings, but the specification
adds the effective counts in the natural numbers before capping. -/
theorem counts_iff (a b c : Fin 32) :
    counts a.val b.val c.val ↔ amount c = min (amount a + amount b) 32 := by
  unfold counts amount
  split <;> split <;> split <;> omega

/-- Check the raw rewrite example. Each split gets only its own input.
The proposed policy compares the encoded fields, so the count test
uses the relation above before any conversion of zero to 32. -/
def replaces (before after : List UInt8) : Outcome :=
  if before.length ≠ 4 ∨ after.length ≠ 2 then .admissionFailure
  else
    match split widths (octets before) with
    | some ([1, src, 1, tmp, 5, a], second) =>
      match split widths second, split widths (octets after) with
      | some ([1, read, 1, dst, 5, b], []), some ([1, input, 1, output, 5, c], []) =>
        .decision (decide (read = tmp ∧ dst = tmp ∧ input = src ∧ output = dst ∧ counts a b c))
      | _, _ => .recognitionFailure
    | _ => .recognitionFailure

/-- Apply the reader to two encoded shifts and any proposed third
shift. The only remaining questions concern register flow and the
effective counts. This does not assume that the first two shifts
actually have the required data flow. -/
theorem replaces_iff (src tmp read dst input output : Fin 8) (a b c : Fin 32) :
    replaces (encode src tmp a ++ encode read dst b) (encode input output c) =
      .decision true ↔
    read = tmp ∧ dst = tmp ∧ input = src ∧ output = dst ∧
      amount c = min (amount a + amount b) 32 := by
  -- The first prefix leaves the entire second instruction. The other
  -- two patterns end exactly at their respective byte boundaries.
  have last := split_encode read dst b []
  have proposed := split_encode input output c []
  rw [List.append_nil] at last proposed
  have size (s d : Fin 8) (n : Fin 32) : (encode s d n).length = 2 := rfl
  have empty : octets [] = [] := rfl
  simp only [replaces, List.length_append, size, split_encode, last, proposed, empty]
  rw [ite_eq_right (by decide), Outcome.decision.injEq, decide_eq_true_eq]
  simp only [counts_iff, Fin.ext_iff]

-- A shift from r0 to r3 followed by one in r3 can only write r3.
example : replaces [0x8B, 0xA7, 0xBB, 0xA1] [0x8B, 0xA8] = .decision true := by decide
example : replaces [0x8B, 0xA7, 0xBB, 0xA1] [0x8C, 0xA8] = .decision false := by decide
example : replaces [0x8B, 0xA7, 0xBC, 0xA1] [0x8C, 0xA8] = .decision false := by decide

-- Only the encoded zero preserves the last bit shifted out at 32.
example : replaces [0x88, 0xBF, 0x88, 0xA1] [0x88, 0xA0] = .decision true := by decide
example : replaces [0x88, 0xBF, 0x88, 0xA1] [0x88, 0xBF] = .decision false := by decide
example : replaces [0x88, 0xA0, 0x88, 0xA1] [0x88, 0xA1] = .decision false := by decide
example : replaces [0x88, 0xA7, 0x88, 0xA1] [0x88, 0x87] = .recognitionFailure := by decide
example : replaces [0x88, 0xA7, 0x88, 0xA1] [0x88] = .admissionFailure := by decide

end Asr

/-- info: 'BinaryPatterns.Asr.split_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Asr.split_encode

/-- info: 'BinaryPatterns.Asr.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Asr.decode_encode

/-- info: 'BinaryPatterns.Asr.counts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Asr.counts_iff

/-- info: 'BinaryPatterns.Asr.replaces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Asr.replaces_iff

end BinaryPatterns
