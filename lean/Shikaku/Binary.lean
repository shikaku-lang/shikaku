import Std

/-!
# Destructuring binary data

Which fields can a pattern bind from a byte string, and what remains?
Remove the markers 01 and FF from the frame `01 20 04 00 91 FF`.
Read the middle as AArch64 code and it adds one to X1. Read it as
a record and it claims zero bytes of contents when two remain.

This model of the [binary patterns proposal](../../rfcs/0004-binary-patterns.md)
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

end BinaryPatterns
