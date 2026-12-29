import Shikaku.ByteCost
import Shikaku.Quota

/-!
# Which byte strings can a policy compare?

In [RFC 0002](../../rfcs/0002-byte-inputs.md), a 33-byte candidate can
enter a comparison with a 32-byte fingerprint, but cannot match it.
A 65-byte candidate must never reach that comparison. Keep the length
evidence with the bytes so that even negating the result respects this
distinction.

A list denotes the contents of one immutable host view, not its backing
storage. This model specifies values, decisions, and byte pairs inspected.
It does not prescribe a memory layout, a wire encoding, or a timing bound.
-/

set_option autoImplicit false

namespace Shikaku.Bytes

/-- Resolved byte counts range from zero through the largest unsigned
word. Exact and bounded are distinct contracts even at zero. -/
inductive Contract where
  | exact (n : UInt64)
  | bounded (n : UInt64)
  deriving Repr, DecidableEq

/-- The largest possible number of bytes in an admitted view. -/
def Contract.limit : Contract → UInt64
  | .exact n | .bounded n => n

/-- Compare in the naturals: narrowing an unchecked length could wrap
an oversized view to an apparently acceptable length. -/
def Contract.accepts (c : Contract) (n : Nat) : Prop :=
  match c with
  | .exact k => n = k.toNat
  | .bounded k => n ≤ k.toNat

instance (c : Contract) (n : Nat) : Decidable (c.accepts n) := by
  cases c <;> unfold Contract.accepts <;> infer_instance

/-- A value of `[u8; N]` or `[u8; 0..=N]` carries evidence about its own
contents. Two values with the same bound can have different lengths. -/
structure View (c : Contract) where
  data : List UInt8
  valid : c.accepts data.length

/-- Check one present slot before allowing a policy to inspect it. -/
def admit (c : Contract) (xs : List UInt8) : Option (View c) :=
  if h : c.accepts xs.length then some ⟨xs, h⟩ else none

/-- Forgetting the proof after admission recovers exactly the original
sequence if the contract holds. Otherwise there is no value to erase. -/
theorem admit_erasure (c : Contract) (xs : List UInt8) :
    (admit c xs).map View.data = if c.accepts xs.length then some xs else none := by
  -- Both sides test the same length. Only the successful branch
  -- constructs a view, whose projection preserves each byte.
  by_cases h : c.accepts xs.length <;> simp [admit, h]

variable {a b : Contract}

/-- An exact length supplies the same upper bound as a bounded slice. -/
theorem View.length_le (v : View a) : v.data.length ≤ a.limit.toNat := by
  have h := v.valid
  cases a with
  | exact _ => exact Nat.le_of_eq h
  | bounded _ => exact h

/-- `len` returns the actual byte count, not the declared maximum. -/
def View.len (v : View a) : UInt64 := v.data.length.toUInt64

/-- Conversion to a word loses no information for an admitted view. -/
theorem View.len_eq (v : View a) : v.len.toNat = v.data.length := by
  -- The upper bound already fits a word. Reducing the actual length
  -- modulo 2^64 therefore leaves it unchanged.
  have h := Nat.lt_of_le_of_lt v.length_le a.limit.toNat_lt
  simp [View.len, Nat.mod_eq_of_lt h]

/-- The upload window may end exactly at the end of the payload.
Reuse the quota test to avoid storing a possibly overflowing endpoint. -/
def fits (v : View a) (offset count : UInt64) : Bool :=
  decide (offset ≤ v.len) && !validAt64 offset count v.len

/-- The check accepts exactly the windows whose mathematical endpoint
is at most the number of bytes supplied, even at the word boundary. -/
theorem fits_iff (v : View a) (offset count : UInt64) :
    fits v offset count = true ↔ offset.toNat + count.toNat ≤ v.data.length := by
  -- The quota lemma gives the sum in Nat; length preservation replaces
  -- its limit with the size of the same view.
  rw [fits, Quota.fits64_iff, View.len_eq]

/-- Reserve one pair per byte of the shorter maximum. Equal lengths
cannot exceed either maximum. Unequal lengths need no content reads. -/
def charge (a b : Contract) : UInt64 := min a.limit b.limit

/-- Return equality and the number of byte pairs inspected. Only two
nonempty lists permit a read. A mismatch consumes the current pair
but no part of either remaining suffix. -/
private def scan : List UInt8 → List UInt8 → Bool × Nat
  | [], [] => (true, 0)
  | x :: xs, y :: ys =>
    if x = y then
      let tail := scan xs ys
      (tail.1, tail.2 + 1)
    else (false, 1)
  | _, _ => (false, 0)

/-- The scan recognizes list equality and can never inspect more pairs
than there are bytes in either input. -/
private theorem scan_spec (xs ys : List UInt8) :
    ((scan xs ys).1 = true ↔ xs = ys) ∧
    (scan xs ys).2 ≤ xs.length ∧ (scan xs ys).2 ≤ ys.length := by
  -- The invariant applies to arbitrary suffixes of the second input.
  -- Exhausting either list stops the scan; both must end to match.
  induction xs generalizing ys with
  | nil => cases ys <;> simp [scan]
  | cons x xs ih =>
    cases ys with
    | nil => simp [scan]
    | cons y ys =>
      -- Matching heads leave just the tail comparison. Add one pair
      -- to its work and one byte to each bound. Unequal heads stop here.
      obtain ⟨eq, left, right⟩ := ih ys
      by_cases h : x = y <;> simp [scan, h, eq, left, right]

/-- Test lengths before examining contents. The second projection
records actual work, not a refund against the static reservation. -/
def measured (x : View a) (y : View b) : Bool × Nat :=
  if x.len = y.len then scan x.data y.data else (false, 0)

/-- Only the Boolean result is visible to a policy. -/
def equal (x : View a) (y : View b) : Bool := (measured x y).1

/-- Whole-sequence equality is independent of the two contracts. -/
theorem equal_iff (x : View a) (y : View b) :
    equal x y = true ↔ x.data = y.data := by
  -- Equal lengths allow the scan. In the other direction, identical
  -- sequences necessarily give the same length, so the fast rejection
  -- cannot discard a match.
  unfold equal measured
  split
  · exact (scan_spec x.data y.data).1
  · rename_i h
    have ne : x.data ≠ y.data := fun e => h (by simp [View.len, e])
    simp [ne]

/-- The reservation bounds every admitted comparison, independently
of the contents and of where the first difference occurs. -/
theorem measured_le (x : View a) (y : View b) :
    (measured x y).2 ≤ (charge a b).toNat := by
  -- With matching lengths, each scan bound composes with its own
  -- contract. Either maximum may be the smaller one.
  unfold measured
  split
  · obtain ⟨_, left, right⟩ := scan_spec x.data y.data
    rw [charge, UInt64.min_def]
    split
    · exact Nat.le_trans left x.length_le
    · exact Nat.le_trans right y.length_le
  · exact Nat.zero_le _

/-- Failure to prepare an invocation produces no policy decision. -/
inductive Error where
  | budgetExceeded
  | missingInput
  | lengthMismatch
  | recognition
  deriving Repr, BEq, DecidableEq

/-- Model the RFC's two loads and one equality. Check both budgets
before consulting slots, and establish coverage before checking either
length. The return type prevents a Boolean operation from handling an
admission failure as if it were a negative comparison. -/
def preparePair (a b : Contract) (left right : Option (List UInt8))
    (steps : Nat) (pairs : UInt64) : Except Error (View a × View b) :=
  if steps < 3 ∨ pairs < charge a b then .error .budgetExceeded
  else
    match left, right with
    | some xs, some ys =>
      match admit a xs, admit b ys with
      | some x, some y => .ok (x, y)
      | _, _ => .error .lengthMismatch
    | _, _ => .error .missingInput

/-- For this layout, preparation succeeds exactly when the budgets
suffice and both slots are present with acceptable lengths. Projecting
away evidence also checks that neither input was padded or truncated. -/
theorem preparePair_iff (left right : Option (List UInt8))
    (steps : Nat) (pairs : UInt64) (xs ys : List UInt8) :
    (preparePair a b left right steps pairs).map (fun p => (p.1.data, p.2.data)) =
        .ok (xs, ys) ↔
      3 ≤ steps ∧ charge a b ≤ pairs ∧ left = some xs ∧ right = some ys ∧
        a.accepts xs.length ∧ b.accepts ys.length := by
  -- An insufficient budget rules out success even for missing slots.
  -- With enough budget, only the two present slots need a length test.
  unfold preparePair
  split
  · rename_i h
    simp only [Except.map, reduceCtorEq, false_iff]
    rintro ⟨hs, hp, _⟩
    exact h.elim (Nat.not_lt.mpr hs) (UInt64.not_lt.mpr hp)
  · rename_i h
    have enough : 3 ≤ steps ∧ charge a b ≤ pairs :=
      ⟨Nat.not_lt.mp (fun e => h (.inl e)), UInt64.not_lt.mp (fun e => h (.inr e))⟩
    cases left <;> cases right <;> simp [enough.1, enough.2, Except.map]

    -- The successful branch returns the very lists in the slots.
    -- In either failing branch a required length proof is impossible.
    rename_i l r
    by_cases hl : a.accepts l.length <;> by_cases hr : b.accepts r.length <;>
      simp [admit, hl, hr] <;> grind

/-- Slot 0 holds the expected fingerprint. Slot 1 holds a candidate
of at most 64 bytes. Only an admitted pair reaches `equal`. -/
def fingerprint (expected candidate : Option (List UInt8)) (steps : Nat)
    (pairs : UInt64) : Except Error Bool :=
  (preparePair (.exact 32) (.bounded 64) expected candidate steps pairs).map
    (fun p => equal p.2 p.1)

/-- Exactly which calls return a decision? Both true and false require
the same budgets and lengths. Only whole-list equality decides between
them, with no reference to the comparison algorithm in the specification. -/
theorem fingerprint_decision (expected candidate : Option (List UInt8))
    (steps : Nat) (pairs : UInt64) (answer : Bool) :
    fingerprint expected candidate steps pairs = .ok answer ↔
      ∃ xs ys, (3 ≤ steps ∧ 32 ≤ pairs ∧ expected = some xs ∧ candidate = some ys ∧
        xs.length = 32 ∧ ys.length ≤ 64) ∧ answer = decide (ys = xs) := by
  -- Read the preparation theorem backwards. This packages the budget,
  -- coverage, and length obligations into a single result with the
  -- original lists as its payload.
  have ready := preparePair_iff (a := .exact 32) (b := .bounded 64)
    expected candidate steps pairs
  have cost : charge (.exact 32) (.bounded 64) = 32 := rfl
  simp only [cost, Contract.accepts, show (32 : UInt64).toNat = 32 from rfl,
    show (64 : UInt64).toNat = 64 from rfl] at ready
  simp only [← ready, fingerprint]

  -- A failed preparation has no witnesses. Otherwise the projections
  -- fix both lists, and the scan theorem determines the single answer.
  cases preparePair (.exact 32) (.bounded 64) expected candidate steps pairs with
  | error _ => simp [Except.map]
  | ok p =>
    have comparison : equal p.2 p.1 = decide (p.2.data = p.1.data) := by
      rw [Bool.eq_iff_iff, equal_iff, decide_eq_true_eq]
    simp [Except.map, comparison, and_assoc, eq_comm]

/-- No Boolean context, including negation or disjunction with true,
can turn an oversized candidate into a decision. With both slots present
and sufficient budgets, the failure is specifically a length error. -/
theorem oversized (xs ys : List UInt8) (h : 64 < ys.length)
    (f : Bool → Bool) (steps : Nat) (pairs : UInt64)
    (hs : 3 ≤ steps) (hp : 32 ≤ pairs) :
    (fingerprint (some xs) (some ys) steps pairs).map f = .error .lengthMismatch := by
  -- The shorter maximum reserves 32 pairs even for a longer candidate.
  -- Its length precludes a view regardless of the expected fingerprint.
  have cost : charge (.exact 32) (.bounded 64) = 32 := rfl
  have invalid : ¬(Contract.bounded 64).accepts ys.length := Nat.not_le_of_lt h
  simp [fingerprint, preparePair, cost, Nat.not_lt.mpr hs, UInt64.not_lt.mpr hp,
    admit, invalid, Except.map]

end Shikaku.Bytes
