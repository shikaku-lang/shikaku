import Std

/-!
# Destructuring binary data

Which fields can a pattern bind from a byte string, and what remains?
Remove the markers 01 and FF from the frame `01 20 04 00 91 FF`.
Read the middle as AArch64 code and it adds one to X1. Read it as
a record and it claims zero bytes of contents when two remain.

This model of the [binary patterns proposal](../rfcs/0000-binary-patterns.md)
expands bytes to lists of bits and uses natural numbers. It proves the
splitting rules for arbitrary widths. Source restrictions on widths and
byte alignment, admission, general policy evaluation, and machine costs
are separate obligations.
-/

set_option autoImplicit false

namespace BinaryPatterns

abbrev Bits := List Bool

/-- Read most significant bit first. Appending one bit doubles the
previous value and puts the new bit in the units place. -/
def value (bits : Bits) : Nat :=
  bits.foldl (fun v b => 2 * v + b.toNat) 0

/-- Write exactly `w` bits. Peel off the low bit and write the upper
bits before it. Recur down to width zero even when the value is zero.
The relation below requires the value to fit the requested width. -/
def put : Nat → Nat → Bits
  | 0, _ => []
  | w+1, v => put w (v / 2) ++ [decide (v % 2 = 1)]

@[simp] theorem put_length (w v : Nat) : (put w v).length = w := by
  induction w generalizing v <;> simp [put, *]

/-- Reading a value written at any sufficient width gives it back. -/
theorem value_put (w v : Nat) (fits : v < 2 ^ w) : value (put w v) = v := by
  induction w generalizing v with
  | zero => simp at fits; subst v; rfl
  | succ w ih =>
    -- If v < 2 * 2^w then its quotient by two fits the smaller field.
    rw [Nat.pow_succ] at fits
    have recovers := ih (v / 2) (by omega)

    -- Appending the last bit restores twice the quotient plus the
    -- remainder, which is v for both possible remainders.
    rw [put, value, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold value at recovers
    rw [recovers]
    by_cases low : v % 2 = 1 <;> simp [low] <;> omega

/-- After reading n bits, the result fits in n bits. Writing it at
that width restores every bit, including any leading zeros. -/
theorem roundtrip (bits : Bits) :
    value bits < 2 ^ bits.length ∧ put bits.length (value bits) = bits := by
  -- Induct from the right so each step appends a bit to the prefix
  -- for which both claims already hold.
  rw [← List.reverse_reverse bits]
  generalize bits.reverse = rev
  induction rev with
  | nil => exact ⟨by decide, rfl⟩
  | cons b rev ih =>
    obtain ⟨fits, recovers⟩ := ih

    -- If the prefix gives v, the next value is at most 2*v + 1.
    -- The induction bound on v makes this strictly less than 2^(n+1).
    rw [List.reverse_cons, List.length_append, List.length_singleton, Nat.pow_succ]
    have last : value (rev.reverse ++ [b]) = 2 * value rev.reverse + b.toNat := by
      simp [value]
    rw [last, put]

    -- Writing the high bits recovers the prefix by induction. The
    -- remainder modulo two records the last bit alone.
    have hi : (2 * value rev.reverse + b.toNat) / 2 = value rev.reverse := by
      cases b <;> simp [Bool.toNat] <;> omega
    rw [hi, recovers]
    rw [List.length_reverse] at fits
    cases b <;> simp [Bool.toNat] <;> omega

/-- `Splits ws bits vs rest` specifies a result by reconstruction.
Each value must fit its declared width. Write the values in order,
append the untouched remainder, and the result must be the input. -/
inductive Splits : List Nat → Bits → List Nat → Bits → Prop
  | nil {bits} : Splits [] bits [] bits
  | cons {w ws v vs bits rest} (fits : v < 2 ^ w) (tail : Splits ws bits vs rest) :
      Splits (w :: ws) (put w v ++ bits) (v :: vs) rest

/-- Extract each field from the current view. Check its length before
taking a prefix. A failure at any depth discards all earlier bindings. -/
def split : List Nat → Bits → Option (List Nat × Bits)
  | [], bits => some ([], bits)
  | w :: ws, bits =>
    if w ≤ bits.length then
      (split ws (bits.drop w)).map fun p => (value (bits.take w) :: p.1, p.2)
    else none

variable {ws : List Nat} {bits : Bits} {vs : List Nat} {rest : Bits}

/-- Every legal reconstruction is found by the reader. -/
theorem complete (h : Splits ws bits vs rest) : split ws bits = some (vs, rest) := by
  induction h with
  | nil => rfl
  | @cons w ws v vs bits rest fits _ ih =>
    -- Writing the head consumes exactly w bits. The recursive call
    -- therefore gets precisely the input in the induction hypothesis.
    have field : (put w v ++ bits).take w = put w v := by
      simpa only [put_length] using (List.take_left (l₁ := put w v) (l₂ := bits))
    have tail : (put w v ++ bits).drop w = bits := by
      simpa only [put_length] using (List.drop_left (l₁ := put w v) (l₂ := bits))
    simp [split, field, tail, value_put w v fits, ih]

/-- Every successful read supplies a legal reconstruction. -/
theorem sound (h : split ws bits = some (vs, rest)) : Splits ws bits vs rest := by
  induction ws generalizing bits vs with
  | nil => simp [split] at h; obtain ⟨rfl, rfl⟩ := h; exact .nil
  | cons w ws ih =>
    rw [split] at h
    split at h
    next enough =>
      -- A successful recursive call supplies the tail derivation.
      obtain ⟨⟨xs, ys⟩, hs, he⟩ := Option.map_eq_some_iff.mp h
      injection he with eq₁ eq₂
      subst vs rest

      -- Restore the prefix at its original width, then join it to
      -- the tail. This rules out skipping or duplicating any bits.
      obtain ⟨fits, recovers⟩ := roundtrip (bits.take w)
      rw [List.length_take, Nat.min_eq_left enough] at fits recovers
      have result := Splits.cons fits (ih hs)
      rw [recovers, List.take_append_drop] at result
      exact result
    next => contradiction

/-- Two reconstructions agree on every field and on the entire suffix
because the same deterministic read must produce each of them. -/
theorem unique {us : List Nat} {r : Bits} (h : Splits ws bits vs rest)
    (h' : Splits ws bits us r) : vs = us ∧ rest = r := by
  simpa using (complete h).symm.trans (complete h')

/-- Read the rules backwards. Fixing every field and the remainder
determines a unique input whenever the fields fit. -/
theorem unique_input {other : Bits} (h : Splits ws bits vs rest)
    (h' : Splits ws other vs rest) : bits = other := by
  -- Both derivations write the same head. Induction identifies the
  -- remaining bits, ending with the same prescribed suffix.
  induction h generalizing other with
  | nil => cases h'; rfl
  | cons _ _ ih =>
    cases h' with
    | cons _ tail => rw [ih tail]

/-- The total width fits exactly when the reader can produce bindings.
No bit value can turn a short input into a successful read. -/
theorem succeeds (ws : List Nat) (bits : Bits) :
    (split ws bits).isSome = true ↔ ws.sum ≤ bits.length := by
  induction ws generalizing bits with
  | nil => simp [split]
  | cons w ws ih =>
    -- The first field must fit and the remaining widths must fit
    -- in the shorter view. Together they give the single sum bound.
    by_cases enough : w ≤ bits.length <;> simp [split, enough, ih] <;> omega

/-- The declared widths determine where the next helper starts. -/
theorem suffix (h : Splits ws bits vs rest) : bits.drop ws.sum = rest := by
  induction h with
  | nil => rfl
  | @cons w ws v vs bits rest _ _ ih =>
    -- Consume exactly the width of the head, then use the induction
    -- hypothesis to skip all the other fields.
    have tail : (put w v ++ bits).drop w = bits := by
      simpa only [put_length] using (List.drop_left (l₁ := put w v) (l₂ := bits))
    rw [List.sum_cons, ← List.drop_drop, tail, ih]

/-- Joining patterns and running them in sequence agree on success,
every extracted value, and the exact suffix. Both fail together. -/
theorem compose (first second : List Nat) (input : Bits) :
    split (first ++ second) input = (do
      let (xs, mid) ← split first input
      let (ys, last) ← split second mid
      return (xs ++ ys, last)) := by
  induction first generalizing input with
  | nil => cases e : split second input <;> simp [split, e]
  | cons w first ih =>
    -- A short first field fails on both sides. Otherwise the induction
    -- hypothesis handles the remaining fields on the same smaller view.
    by_cases enough : w ≤ input.length
    · simp only [List.cons_append, split, ite_eq_left enough, ih]
      cases h : split first (input.drop w) with
      | none => rfl
      | some pair =>
        obtain ⟨xs, mid⟩ := pair
        cases e : split second mid <;> simp [e]
    · simp [split, enough]

/-- Expand each byte at width eight and preserve memory order. -/
def octets (xs : List UInt8) : Bits := xs.flatMap fun x => put 8 x.toNat

@[simp] theorem octets_length (xs : List UInt8) : (octets xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [octets] at *; omega

/-- After a byte-aligned prefix of n bytes the next helper receives
the original suffix starting at byte n, even for crossing fields. -/
theorem byte_suffix (xs : List UInt8) (n : Nat) (aligned : ws.sum = 8 * n)
    (h : Splits ws (octets xs) vs rest) : rest = octets (xs.drop n) := by
  -- The successful split makes the first n bytes available.
  rw [← suffix h, aligned]
  have enough := (succeeds ws (octets xs)).mp (by rw [complete h]; rfl)
  rw [aligned, octets_length] at enough
  have hlen : (octets (xs.take n)).length = 8 * n := by
    rw [octets_length, List.length_take, Nat.min_eq_left (by omega)]

  -- Expanding bytes respects concatenation. Drop exactly the expanded
  -- prefix to expose the expansion of the remaining bytes.
  have whole : octets xs = octets (xs.take n) ++ octets (xs.drop n) := by
    unfold octets
    rw [← List.flatMap_append, List.take_append_drop]
  rw [whole, ← hlen, List.drop_left]

/-- Requiring no remainder recognizes exactly the requested length. -/
theorem exact_iff (ws : List Nat) (bits : Bits) :
    (∃ vs, split ws bits = some (vs, [])) ↔ ws.sum = bits.length := by
  constructor
  · rintro ⟨vs, h⟩
    -- The fields fit, and the empty suffix leaves no extra bits.
    have enough := (succeeds ws bits).mp (by rw [h]; rfl)
    have consumed := List.drop_eq_nil_iff.mp (suffix (sound h))
    omega
  · intro fit
    -- At the matching length the reader succeeds, and dropping
    -- the full input forces its remainder to be empty.
    obtain ⟨⟨vs, rest⟩, h⟩ :=
      Option.isSome_iff_exists.mp ((succeeds ws bits).mpr (Nat.le_of_eq fit))
    have empty := suffix (sound h)
    rw [fit, List.drop_length] at empty
    exact ⟨vs, by rw [h, ← empty]⟩

variable {α : Type _}

/-- Reserve the first `p` and last `s` elements of the current view.
The middle gets everything between them. Check that both ends fit
before subtracting so an overlap cannot look like an empty middle. -/
def cut (p s : Nat) (xs : List α) : Option (List α × List α × List α) :=
  if p + s ≤ xs.length then
    let rest := xs.drop p
    let n := rest.length - s
    some (xs.take p, rest.take n, rest.drop n)
  else none

/-- The two ends fit exactly when the cut succeeds. Equality leaves
an empty middle, even when the whole view is empty. -/
theorem cut_isSome_iff (p s : Nat) (xs : List α) :
    (cut p s xs).isSome = true ↔ p + s ≤ xs.length := by
  by_cases fits : p + s ≤ xs.length <;> simp [cut, fits]

/-- Every successful cut gives the prescribed end lengths and recovers
the entire input in order. Conversely, any such decomposition must be
the one returned, so the middle is determined by the view and the ends. -/
theorem cut_eq_some_iff {p s : Nat} {xs front mid back : List α} :
    cut p s xs = some (front, mid, back) ↔
      front.length = p ∧ back.length = s ∧ xs = front ++ mid ++ back := by
  constructor
  · intro h
    -- Success identifies the three pieces and rules out overlap.
    unfold cut at h
    split at h
    next fits =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h

      -- Neither end is truncated. Joining the inner split restores
      -- the remainder, and joining the outer split restores the view.
      refine ⟨?_, ?_, ?_⟩
      · rw [List.length_take]; omega
      · simp only [List.length_drop]; omega
      · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    next => contradiction
  · rintro ⟨rfl, rfl, rfl⟩
    -- Group the middle with the back. Removing the front leaves
    -- exactly that pair, whose length minus the back is the middle's.
    rw [List.append_assoc, cut, ite_eq_left (by simp), List.take_left, List.drop_left]
    simp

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

/-- The middle always fits the type inferred by subtracting the
fixed ends from the input bound. The equation also gives its exact
length when the actual input length is statically known. -/
theorem cut_length {p s n : Nat} {xs front mid back : List α}
    (h : cut p s xs = some (front, mid, back)) (bound : xs.length ≤ n) :
    mid.length = xs.length - (p + s) ∧ mid.length ≤ n - (p + s) := by
  -- Reassembling the input makes its three lengths add up. Remove
  -- the two known end lengths from the equality and the upper bound.
  obtain ⟨rfl, rfl, rfl⟩ := cut_eq_some_iff.mp h
  simp only [List.length_append] at *
  omega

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
