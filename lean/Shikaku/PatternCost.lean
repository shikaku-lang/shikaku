import Shikaku.Pattern

/-!
# Do the validated charges cover all the pattern fields?

Read the first two bytes of a record as a four-bit tag, an eight-bit
length, and a four-bit kind. Those reads touch 1, 2, and 1 bytes,
respectively. Reading overlapping bytes twice matters. Counting only
the length of the record would miss the middle two accesses.

We count the reads and steps directly on the lists of source fields,
then prove that the [validator](Pattern.lean) recovers these totals.
A rejection cannot spend more work than the complete traversal.
-/

set_option autoImplicit false

namespace Shikaku.Pattern

/-- Advancing the cursor and reading bytes are different operations.
Spans and ignored integers advance without reading a value. -/
def Field.bits : Field → Nat
  | .skip w | .bind w _ | .literal w _ => w
  | .take _ k | .discard k => 8 * k.toNat

/-- Count the window of whole bytes from the cursor to the last bit
inclusive. Rounding up the end offset and subtracting the index of the
first byte also covers a 64-bit field starting inside an octet. -/
def Field.reads (pos : Nat) : Field → Nat
  | .bind w _ | .literal w _ => (pos + w + 7) / 8 - pos / 8
  | _ => 0

def sideReads (pos : Nat) : List Field → Nat
  | [] => 0
  | f :: fs => f.reads pos + sideReads (pos + f.bits) fs

/-- Both ends start at a byte boundary. Include one length check
even for a split whose fixed parts are empty. -/
def Split.reads (s : Split) : Nat := sideReads 0 s.front + sideReads 0 s.back
def Split.steps (s : Split) : Nat := 1 + s.front.length + s.back.length

/-- A successful sequence exposes an intermediate result. We use the
two equalities to apply the induction hypothesis to the shorter tail. -/
private theorem passes {α β : Type} {a : Except String α} {k : α → Except String β} {b : β} :
    (a >>= k) = .ok b ↔ ∃ x, a = .ok x ∧ k x = .ok b := by
  cases a <;> simp [bind, Except.bind]

private theorem field_counts (pos : Nat) (start : Layout) (f : Field) (endPos : Nat)
    (result : Layout) (ok : Check.field (pos, start) f = .ok (endPos, result)) :
    endPos = pos + f.bits ∧ result.steps = start.steps ∧
    result.reads = start.reads + f.reads pos := by
  -- The implementation uses the offset *within* a byte. Separating
  -- the complete bytes before the cursor yields the difference of
  -- absolute byte indices in the specification.
  have cost (w : Nat) : readCost (pos % 8) w = (pos + w + 7) / 8 - pos / 8 := by
    unfold readCost
    omega
  cases f <;> simp [Check.field] at ok <;> split at ok <;> try contradiction
  all_goals try split at ok <;> try contradiction
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp [Field.bits, Field.reads, cost]

private theorem fields_counts (pos : Nat) (start : Layout) (fields : List Field)
    (endPos : Nat) (result : Layout)
    (ok : fields.foldlM Check.field (pos, start) = .ok (endPos, result)) :
    result.steps = start.steps ∧ result.reads = start.reads + sideReads pos fields := by
  induction fields generalizing pos start with
  | nil =>
    change Except.ok (pos, start) = _ at ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    simp [sideReads]
  | cons f fs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨next, mid⟩, head, tail⟩ := passes.mp ok
    -- Extend the consumed prefix, then shift the starting position
    -- of the remaining fields by exactly the width of this field.
    obtain ⟨rfl, sx, rx⟩ := field_counts pos start f next mid head
    obtain ⟨sy, ry⟩ := ih _ _ tail
    exact ⟨sy.trans sx, by rw [ry, rx, Nat.add_assoc, sideReads]⟩

private theorem side_counts (fs : List Field) (start result : Layout) (n : Nat)
    (ok : Check.side fs start = .ok (n, result)) :
    result.steps = start.steps ∧ result.reads = start.reads + sideReads 0 fs := by
  -- The final alignment check may reject a partial byte, but cannot
  -- change the costs of a complete list.
  unfold Check.side at ok
  obtain ⟨⟨pos, mid⟩, checked, aligned⟩ := passes.mp ok
  simp only at aligned
  split at aligned
  · contradiction
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj aligned)
  exact fields_counts 0 start fs pos mid checked

private theorem split_counts (s : Split) (src : Bytes.Contract) (layout : Layout)
    (ok : s.check src = .ok layout) :
    layout.steps = s.steps ∧ layout.reads = s.reads := by
  -- Each side starts at offset zero in its own view. Checking the
  -- extent and recording the middle creates no additional field reads.
  unfold Split.check at ok
  simp only at ok
  split at ok
  · contradiction
  obtain ⟨⟨p, a⟩, left, rest⟩ := passes.mp ok
  simp only at rest
  obtain ⟨⟨q, b⟩, right, endStep⟩ := passes.mp rest
  obtain ⟨sx, rx⟩ := side_counts _ _ _ _ left
  obtain ⟨sy, ry⟩ := side_counts _ _ _ _ right
  simp only at endStep
  split at endStep
  · contradiction
  cases r : s.rest <;> simp only [r] at endStep
  · split at endStep
    · split at endStep
      · split at endStep
        · cases endStep
          simp [Split.steps, Split.reads, sy, sx, ry, rx]
        · contradiction
      · cases endStep
        simp [Split.steps, Split.reads, sy, sx, ry, rx]
    · contradiction
  · cases endStep
    simp [Split.steps, Split.reads, sy, sx, ry, rx]
  · cases endStep
    simp [Split.steps, Split.reads, sy, sx, ry, rx]

/-- Installing a sequence of local addresses preserves the charges
already assessed. This holds for both banks, including unused locals. -/
private theorem install_counts {α : Type}
    (install : Layout → α → Except String Layout)
    (keeps : ∀ (a b : Layout) (x : α), install a x = .ok b →
      b.steps = a.steps ∧ b.reads = a.reads)
    (xs : List α) (start result : Layout)
    (ok : xs.foldlM install start = .ok result) :
    result.steps = start.steps ∧ result.reads = start.reads := by
  induction xs generalizing start with
  | nil =>
    change Except.ok start = _ at ok
    cases ok
    exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, first, rest⟩ := passes.mp ok
    obtain ⟨sx, rx⟩ := keeps _ _ _ first
    obtain ⟨sy, ry⟩ := ih _ rest
    exact ⟨sy.trans sx, ry.trans rx⟩

private theorem extend_counts (hosts : List (UInt8 × Bytes.Contract)) (s : Split)
    (start result : Layout) (ok : Check.extend hosts start s = .ok result) :
    result.steps = start.steps + s.steps ∧ result.reads = start.reads + s.reads := by
  -- The successful extension had a declared source, passed the size
  -- limit, and installed every local. Neither insertion changes costs.
  unfold Check.extend at ok
  split at ok
  · obtain ⟨localLayout, checked, tail⟩ := passes.mp ok
    simp only at tail
    split at tail
    · contradiction
    obtain ⟨mid, views, words⟩ := passes.mp tail
    have viewKeeps (a b : Layout) (row : UInt8 × Bytes.Contract)
        (h : Check.addView hosts a row = .ok b) : b.steps = a.steps ∧ b.reads = a.reads := by
      unfold Check.addView at h
      split at h
      · contradiction
      split at h
      · contradiction
      cases h
      exact ⟨rfl, rfl⟩
    have wordKeeps (a b : Layout) (i : UInt8)
        (h : Check.addWord a i = .ok b) : b.steps = a.steps ∧ b.reads = a.reads := by
      unfold Check.addWord at h
      split at h
      · contradiction
      split at h
      · contradiction
      cases h
      exact ⟨rfl, rfl⟩

    -- Apply the per-split account after discarding the effects of
    -- local installation. Both counters are additive over splits.
    obtain ⟨sx, rx⟩ := split_counts _ _ _ checked
    obtain ⟨sy, ry⟩ := install_counts _ viewKeeps _ _ _ views
    obtain ⟨sz, rz⟩ := install_counts _ wordKeeps _ _ _ words
    simp only [sz, rz, sy, ry, sx, rx, and_self]
  · contradiction

private theorem all_counts (hosts : List (UInt8 × Bytes.Contract)) (ss : List Split)
    (start result : Layout) (ok : ss.foldlM (Check.extend hosts) start = .ok result) :
    result.steps = start.steps + (ss.map Split.steps).sum ∧
    result.reads = start.reads + (ss.map Split.reads).sum := by
  induction ss generalizing start with
  | nil =>
    change Except.ok start = _ at ok
    cases ok
    simp
  | cons s tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, first, rest⟩ := passes.mp ok
    -- The tail inherits the charges of every preceding split, even
    -- when the decision never loads any of those bindings.
    obtain ⟨sx, rx⟩ := extend_counts _ _ _ _ first
    obtain ⟨sy, ry⟩ := ih _ rest
    simp [sy, ry, sx, rx, Nat.add_assoc]

/-- The recovered costs equal the sum of all step counts and byte
windows described by the fields, independently of any host inputs. -/
theorem check_counts (hosts : List (UInt8 × Bytes.Contract)) (ss : List Split)
    (layout : Layout) (ok : check hosts ss = .ok layout) :
    layout.steps = (ss.map Split.steps).sum ∧ layout.reads = (ss.map Split.reads).sum := by
  unfold check at ok
  split at ok
  · contradiction
  simpa using all_counts hosts ss {} layout ok

end Shikaku.Pattern
