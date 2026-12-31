import BooleanCare
import Dependency

/-!
# When can a suffix still produce the requested answer?

A selector returns the word when the mask is clear. If we start by
clearing those word bits, two original inputs needing different answers
can leave the same registers. No suffix can tell them apart.

The caller supplies three truth tables giving the live register bits
after a fixed prefix. We group the original rows by the registers the
suffix sees. Conflicting answers rule out the prefix. On the remaining
prefixes, every unreachable register triple gives us a free choice.
-/

set_option autoImplicit false
namespace Superoptimize.Boolean

/-- A bit in each column records the value available to the suffix on
one original input. The caller must account for all eight inputs. -/
structure Columns where
  x : UInt8
  y : UInt8
  z : UInt8

/-- The suffix must return the original answer on every input, including
inputs whose register values coincide after the prefix. -/
def ComputesFrom (p : List (Fin 18)) (target : UInt8) (c : Columns) : Prop :=
  ∀ i : Fin 8, (runRow p (c.x.toNat.testBit i) (c.y.toNat.testBit i)
    (c.z.toNat.testBit i)).1 = target.toNat.testBit i

/-- Row i in the original truth table becomes this row for the suffix. -/
def Columns.row (c : Columns) (i : Fin 8) : Nat :=
  index (c.x.toNat.testBit i) (c.y.toNat.testBit i) (c.z.toNat.testBit i)

/-- Set one bit for each live triple on which an original input requires b.
OR retains the request even if several inputs set the same bit. -/
def demands (target : UInt8) (c : Columns) (b : Bool) : UInt8 :=
  (List.finRange 8).foldr (fun (i : Fin 8) mask =>
    if target.toNat.testBit i = b then UInt8.ofNat (2 ^ c.row i) ||| mask else mask) 0

/-- A bit is set precisely when some original row asks for that result.
The induction covers any remaining list of rows in the scan. -/
private theorem demands_iff (target : UInt8) (c : Columns) (b : Bool) (j : Nat) :
    (demands target c b).toNat.testBit j = true ↔
      ∃ i : Fin 8, target.toNat.testBit i = b ∧ c.row i = j := by
  -- The highest register triple is (1,1,1), so the one-bit request
  -- always fits in a byte. Reading it tests equality of row numbers.
  have bit (i : Fin 8) : (UInt8.ofNat (2 ^ c.row i)).toNat.testBit j = decide (c.row i = j) := by
    have bound : ∀ x y z, index x y z < 8 := by decide
    have fits : 2 ^ c.row i < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) (bound _ _ _)
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt fits, Nat.testBit_two_pow]

  -- Adding one row adds exactly one possible witness for the right
  -- side, and only when the requested bit is b.
  unfold demands
  have all (f : Fin 8 → Prop) : (∃ i, f i) ↔ ∃ i ∈ List.finRange 8, f i := by simp
  rw [all]
  generalize List.finRange 8 = rows
  induction rows with
  | nil => simp
  | cons i rows ih =>
    simp only [List.foldr_cons, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    split <;> rename_i h <;> simp [h, UInt8.toNat_or, Nat.testBit_or, bit, ih, -UInt8.toNat_ofNat']

/-- Interpret each demand independently. A suffix satisfying both masks
can answer every original request. Conversely, every demand came from
one of those requests, so no correct suffix can fail this test. -/
theorem computesFrom_iff (p : List (Fin 18)) (target : UInt8) (c : Columns) :
    ComputesFrom p target c ↔
      demands target c true &&& demands target c false = 0 ∧
      ComputesOn p (demands target c true) (demands target c true ||| demands target c false) := by
  -- For each live triple, the two tests exclude conflicting answers
  -- and require the output to match every answer that was requested.
  have bit (out one zero : Bool) :
      ((one && zero) = false ∧ ((out ^^ one) && (one || zero)) = false) ↔
      ((one = true → out = true) ∧ (zero = true → out = false)) := by
    cases out <;> cases one <;> cases zero <;> decide
  have empty (m : UInt8) : m = 0 ↔ ∀ j, m.toNat.testBit j = false := by
    constructor
    · intro h
      simp [h]
    · intro h
      exact UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun i => by simpa using h i)
  rw [computesOn_iff, empty, empty, ← forall_and]
  simp only [UInt8.toNat_and, UInt8.toNat_xor, UInt8.toNat_or, Nat.testBit_and,
    Nat.testBit_xor, Nat.testBit_or, bit, demands_iff]

  -- Read the suffix result at the row the prefix actually supplies.
  -- In the reverse direction, each original row witnesses its own demand.
  simp only [ComputesFrom, ← run_row]
  constructor
  · intro h j
    constructor <;> rintro ⟨i, hi, rfl⟩ <;> exact (h i).trans hi
  · intro h i
    cases hi : target.toNat.testBit i with
    | false => exact (h (c.row i)).2 ⟨i, hi, rfl⟩
    | true => exact (h (c.row i)).1 ⟨i, hi, rfl⟩

/-- Reject incompatible demands before searching. All other live rows
need exactly the indicated answer, with no restriction on unused rows. -/
def lookupFrom (target : UInt8) (c : Columns) : Option (List (Fin 18)) :=
  let ones := demands target c true
  let zeros := demands target c false
  if ones &&& zeros = 0 then lookupCare ones (ones ||| zeros) else none

/-- A successful lookup gives a shortest suffix for these register
contents. The prefix itself stays fixed and contributes no steps to the
comparison. Failure rules out every suffix in the same grammar. -/
theorem optimalFrom (target : UInt8) (c : Columns) :
    match lookupFrom target c with
    | none => ∀ q, ¬ComputesFrom q target c
    | some p => ComputesFrom p target c ∧ ∀ q, ComputesFrom q target c → p.length ≤ q.length := by
  -- The previous equivalence applies to every competitor, so testing
  -- demands preserves the entire set of lengths the caller can achieve.
  unfold lookupFrom
  dsimp only
  by_cases ok : demands target c true &&& demands target c false = 0
  · rw [ite_eq_left ok]
    have h := optimalCare (demands target c true) (demands target c true ||| demands target c false)
    cases found : lookupCare (demands target c true) (demands target c true ||| demands target c false) <;>
      rw [found] at h <;>
      simpa only [computesFrom_iff, ok, true_and] using h
  · rw [ite_eq_right ok]
    intro q h
    exact ok ((computesFrom_iff q target c).mp h).1

/-- info: 'Superoptimize.Boolean.optimalFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms optimalFrom

/-! ## When does the information test suffice? -/

/-- For a tight budget, compare it with the length of the shortest
suffix. Any competitor that fits is an upper bound on that length. -/
theorem budget_iff (target : UInt8) (c : Columns) (budget : Nat) :
    (∃ p, lookupFrom target c = some p ∧ p.length ≤ budget) ↔
      ∃ q, ComputesFrom q target c ∧ q.length ≤ budget := by
  have spec := optimalFrom target c
  cases found : lookupFrom target c with
  | none =>
    rw [found] at spec
    simp [spec]
  | some p =>
    rw [found] at spec
    simp only [Option.some.injEq]
    constructor
    · rintro ⟨_, rfl, fits⟩
      exact ⟨_, spec.1, fits⟩
    · rintro ⟨q, ok, fits⟩
      exact ⟨p, rfl, Nat.le_trans (spec.2 q ok) fits⟩

/-- Two obstacles can prevent completion. Equal live states must
require equal answers. Also the live all-zero state cannot yield one,
even if exactly one original row reaches it. Together these conditions
guarantee a suffix within five steps, the bound for the complete table. -/
theorem finish_iff (target : UInt8) (c : Columns) :
    (∃ p, lookupFrom target c = some p ∧ p.length ≤ 5) ↔
      Determines c.row (fun i => target.toNat.testBit i) ∧
      ∀ i, c.row i = 0 → target.toNat.testBit i = false := by
  rw [budget_iff]
  constructor
  · rintro ⟨p, correct, _⟩
    -- The output on an original input is just a lookup at its live
    -- row in the suffix's complete truth table.
    have atRow (i : Fin 8) :
        (run p).1.toNat.testBit (c.row i) = target.toNat.testBit i := by
      rw [Columns.row, run_row]
      exact correct i
    refine ⟨(determines_iff ..).mpr ⟨(run p).1.toNat.testBit, atRow⟩, ?_⟩
    intro i eq
    rw [← atRow i, eq]
    exact congrArg Prod.fst (zero_row p)
  · rintro ⟨same, zero⟩
    -- Choose zero on every unreachable row. The resulting table has
    -- an even index, so the existing witness theorem applies.
    let m := demands target c true
    have clear : m.toNat.testBit 0 ≠ true := by
      intro h
      obtain ⟨i, one, eq⟩ := (demands_iff target c true 0).mp h
      simp [zero i eq] at one
    have even : m.toNat % 2 = 0 := by
      simp [Nat.testBit_zero] at clear
      omega
    obtain ⟨p, _, value, len⟩ := witness m even

    -- A one in this table may come from a different original input.
    -- The dependency makes every such representative safe to use.
    have correct : ComputesFrom p target c := by
      intro i
      rw [← run_row, value]
      apply Bool.eq_iff_iff.mpr
      rw [demands_iff]
      exact ⟨fun ⟨j, one, eq⟩ => (same j i eq).symm.trans one, fun h => ⟨i, h, rfl⟩⟩
    have bound : p.length ≤ 5 := by
      rw [len, lower]
      repeat' first | decide | split
    exact ⟨p, correct, bound⟩

/-- For registers produced by this grammar, input zero already reaches
state zero. If the target preserves zero, agreement on equal states
therefore enforces the second condition of `finish_iff` automatically. -/
theorem prefix_complete (pre : List (Fin 18)) (target : UInt8)
    (clear : target.toNat.testBit 0 = false) :
    let c : Columns := ⟨(run pre).1, (run pre).2, 0xf0⟩
    (∃ p, lookupFrom target c = some p ∧ p.length ≤ 5) ↔
      Determines c.row (fun i => target.toNat.testBit i) := by
  intro c
  have origin : c.row 0 = 0 := by
    have h := zero_row pre
    simp only [c, Columns.row, Fin.val_zero]
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
    decide
  rw [finish_iff]
  exact ⟨And.left, fun same => ⟨same, fun i eq => (same i 0 (eq.trans origin.symm)).trans clear⟩⟩

/-- info: 'Superoptimize.Boolean.prefix_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_complete

/-- The selector has columns word = 0xaa, limit = 0xcc, and mask = 0xf0.
Clearing the word under the mask leaves 0x0a. The live registers now hold
that column, the mask, and the limit, in that order. The resulting demands
are ones = 0x62 and zeros = 0x15. Their union is the care mask in
`blendOptimal`, and 0x62 agrees with 0xe2 on all of its required rows. -/
theorem blendFrom : lookupFrom 0xca ⟨0x0a, 0xf0, 0xcc⟩ = lookupCare 0xe2 0x77 := by
  decide +kernel

-- Clearing the opposite bits of the word merges original rows 0 and 1.
-- They need different answers when the mask is clear.
example : lookupFrom 0xca ⟨0xaa &&& 0xf0, 0xf0, 0xcc⟩ = none := by decide

end Superoptimize.Boolean
