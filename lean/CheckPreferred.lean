import Shikaku.Core

/-!
# Can two predicates choose a witness?

Alice needs to read an object. Standard roles cost one credit and
allow extra operations. The custom ReadOnly role costs two credits.
Which role should an issuer choose?

Fix the request and trusted facts. The first predicate decides whether
a candidate works. The second compares two candidates. This experiment
uses [typed Shikaku expressions](Shikaku/Core.lean) for both. Lean
scans a finite catalog at most twice and specializes the result. We
separate [soundness from completeness](../docs/WITNESSES.md#can-the-scan-miss-a-winner)
and prove exact agreement with trying every candidate in order when
the comparison is transitive on viable witnesses.
-/

set_option autoImplicit false

namespace Preferred

/-- A failed search for a least witness can mean two different things.
Only the success case carries a witness the caller may use. -/
inductive Answer (W : Type) where
  | chosen (witness : W)
  | infeasible
  | noLeast

variable {W : Type}

/-- Read `le x y` as "x is at least as good as y". Include x itself
among the alternatives. A strict comparison would fail that test. -/
def IsLeast (ok : W → Bool) (le : W → W → Bool) (x : W) : Prop :=
  ok x = true ∧ ∀ y, ok y = true → le x y = true

/-- Two successful selectors can choose different witnesses. Each
must rank at least as well as the other under the same comparison. -/
theorem agree {ok : W → Bool} {le : W → W → Bool} {x y : W}
    (hx : IsLeast ok le x) (hy : IsLeast ok le y) :
    le x y = true ∧ le y x = true :=
  ⟨hx.2 y hy.1, hy.2 x hx.1⟩

/-- These claims range over the entire witness type. The catalog
appears only in the algorithm and the proof of coverage. -/
def Correct (ok : W → Bool) (le : W → W → Bool) : Answer W → Prop
  | .chosen x => IsLeast ok le x
  | .infeasible => ¬ ∃ x, ok x = true
  | .noLeast => (∃ x, ok x = true) ∧ ¬ ∃ x, IsLeast ok le x

/-- For each alternative y, either it is ineligible or x must rank
at least as well. This is the Boolean form of the implication above. -/
def wins (xs : List W) (ok : W → Bool) (le : W → W → Bool) (x : W) : Bool :=
  ok x && xs.all (fun y => !(ok y) || le x y)

/-- Every viable alternative must occur somewhere in the list.
Duplicates are harmless and ineligible alternatives may be omitted. -/
theorem wins_iff (xs : List W) (ok : W → Bool) (le : W → W → Bool)
    (complete : ∀ y, ok y = true → y ∈ xs) (x : W) :
    wins xs ok le x = true ↔ IsLeast ok le x := by
  rw [wins, Bool.and_eq_true_iff, List.all_eq_true]
  constructor
  · -- Coverage turns a check on listed alternatives into a universal one.
    rintro ⟨vx, each⟩
    refine ⟨vx, fun y vy => ?_⟩
    have h : (!(ok y) || le x y) = true := each y (complete y vy)
    rw [vy] at h
    exact h
  · -- An ineligible entry passes immediately. For every other entry
    -- the universal comparison gives exactly the required answer.
    rintro ⟨vx, best⟩
    refine ⟨vx, fun y _ => ?_⟩
    cases vy : ok y with
    | false => rfl
    | true => exact best y vy

/-- Choose the first least witness in catalog order. On a miss, a
single viable entry distinguishes a failed preference from a request
that cannot be satisfied. Never issue that entry as a fallback. -/
def choose (xs : List W) (ok : W → Bool) (le : W → W → Bool) : Answer W :=
  match xs.find? (wins xs ok le) with
  | some x => .chosen x
  | none =>
    match xs.find? ok with
    | some _ => .noLeast
    | none => .infeasible

/-- The proof needs coverage and executable predicates. Interpreting
the comparison as a preorder additionally requires reflexivity and
transitivity. We check those separately for the policies below. -/
theorem choose_correct (xs : List W) (ok : W → Bool) (le : W → W → Bool)
    (complete : ∀ y, ok y = true → y ∈ xs) :
    Correct ok le (choose xs ok le) := by
  unfold choose
  cases hit : xs.find? (wins xs ok le) with
  | some x =>
    -- The successful test accounts for every viable alternative.
    exact (wins_iff xs ok le complete x).mp (List.find?_some hit)
  | none =>
    -- A least witness would have been listed and would have passed.
    have miss : ¬ ∃ x, IsLeast ok le x := by
      rintro ⟨x, best⟩
      exact (List.find?_eq_none.mp hit) x (complete x best.1)
        ((wins_iff xs ok le complete x).mpr best)

    -- Use the second search only to distinguish the two negative cases.
    cases found : xs.find? ok with
    | some x =>
      change (∃ y, ok y = true) ∧ ¬ ∃ y, IsLeast ok le y
      exact ⟨⟨x, List.find?_some found⟩, miss⟩
    | none =>
      change ¬ ∃ x, ok x = true
      rintro ⟨x, vx⟩
      exact (List.find?_eq_none.mp found) x (complete x vx) vx

/-! ## Can we keep just one candidate?

Call an entry a winner if it passes `wins` against the entire catalog.
Scan from left to right. Keep the earlier candidate x when it ranks
at least as well as a viable challenger y, including a tie. If the
two are incomparable, y replaces x. Neither can be a winner, but a
later entry might rank ahead of both. -/

/-- The accumulator is empty until the first viable entry. A later
viable entry requires just one comparison with the current candidate. -/
def step (ok : W → Bool) (le : W → W → Bool) (c : Option W) (y : W) : Option W :=
  if ok y then
    match c with
    | none => some y
    | some x => if le x y then some x else some y
  else c

/-- The survivor can still fail against an earlier entry. Check it
against the original catalog before issuing anything. For m > 0 viable
entries, the fold makes m - 1 calls to le, one per viable entry after
the first. The final wins test makes at most m more calls. -/
def linear (xs : List W) (ok : W → Bool) (le : W → W → Bool) : Answer W :=
  match xs.foldl (step ok le) none with
  | none => .infeasible
  | some x => if wins xs ok le x then .chosen x else .noLeast

/-- Soundness. Every issued witness is viable and ranks at least as
well as every viable alternative. Coverage lets the final check speak
for the entire domain, regardless of how the scan found its candidate. -/
theorem linear_sound (xs : List W) (ok : W → Bool) (le : W → W → Bool)
    (covers : ∀ y, ok y = true → y ∈ xs) {x : W}
    (issued : linear xs ok le = .chosen x) : IsLeast ok le x := by
  -- Only a successful wins test can produce the chosen constructor.
  -- Recover that test on the very same x, then use coverage.
  unfold linear at issued
  split at issued
  · contradiction
  split at issued
  · cases issued
    exact (wins_iff xs ok le covers _).mp (by assumption)
  · contradiction

/-- info: 'Preferred.linear_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms linear_sound

/-- A scan finishes empty exactly when it starts empty and encounters
no viable entry. The comparison can replace a candidate but can never
discard both candidates. -/
private theorem fold_none (xs : List W) (ok : W → Bool) (le : W → W → Bool)
    (c : Option W) :
    xs.foldl (step ok le) c = none ↔ c = none ∧ xs.find? ok = none := by
  -- Allow either starting state for the suffix. An ineligible head
  -- preserves the candidate. A viable head leaves one in either case.
  induction xs generalizing c with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, List.find?_cons]
    cases vy : ok y with
    | false => simp [step, vy]
    | true =>
      cases c with
      | none => simp [step, vy]
      | some x => cases xy : le x y <;> simp [step, vy, xy]

/-- The request is infeasible exactly when no witness is viable.
Coverage suffices even if the comparison can miss a winner. -/
theorem linear_infeasible_iff (xs : List W) (ok : W → Bool) (le : W → W → Bool)
    (covers : ∀ y, ok y = true → y ∈ xs) :
    linear xs ok le = .infeasible ↔ ¬ ∃ x, ok x = true := by
  -- Only an empty scan reports infeasibility. A failed final check
  -- reports noLeast, which still implies someone was viable.
  have empty : linear xs ok le = .infeasible ↔ xs.foldl (step ok le) none = none := by
    unfold linear
    cases xs.foldl (step ok le) none with
    | none => simp
    | some x => cases win : wins xs ok le x <;> simp [win]

  -- Every viable witness would occur in the list. Conversely, a
  -- successful lookup would itself supply such a witness.
  rw [empty, fold_none, List.find?_eq_none]
  exact ⟨fun miss ⟨x, hx⟩ => miss.2 x (covers x hx) hx,
    fun h => ⟨rfl, fun x _ hx => h ⟨x, hx⟩⟩⟩

/-- info: 'Preferred.linear_infeasible_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms linear_infeasible_iff

/-- A request can exclude roles for which the comparison behaves
badly. Only viable entries can take part in a comparison. -/
def TransitiveOn (ok : W → Bool) (le : W → W → Bool) : Prop :=
  ∀ x y z, ok x = true → ok y = true → ok z = true →
    le x y = true → le y z = true → le x z = true

/-- If viable x ranks at least as well as a winner y, x also wins.
This is the only step that needs transitivity. -/
private theorem inherits (xs : List W) (ok : W → Bool) (le : W → W → Bool)
    (trans : TransitiveOn ok le)
    {x y : W} (vx : ok x = true) (xy : le x y = true)
    (hy : wins xs ok le y = true) : wins xs ok le x = true := by
  -- Compare x to each viable z through y. The same catalog appears
  -- on both sides, so this step requires no coverage assumption.
  simp only [wins, Bool.and_eq_true_iff, List.all_eq_true] at hy ⊢
  refine ⟨vx, fun z hz => ?_⟩
  have yz := hy.2 z hz
  cases vz : ok z with
  | false => rfl
  | true =>
    rw [vz] at yz
    exact trans x y z vx hy.1 vz xy yz

/-- Think of the current candidate as standing just before the
remaining entries. Checking the final survivor finds the first winner
in that order. The separate fold_none lemma handles an empty scan.
All comparisons in wins still range over the original catalog xs. -/
private theorem scan (xs : List W) (ok : W → Bool) (le : W → W → Bool)
    (trans : TransitiveOn ok le)
    (rest : List W) (inside : rest ⊆ xs) (c : Option W) (live : ∀ x ∈ c, ok x = true) :
    (rest.foldl (step ok le) c).filter (wins xs ok le) =
      (c.filter (wins xs ok le)).or (rest.find? (wins xs ok le)) := by
  induction rest generalizing c with
  | nil => simp
  | cons y ys ih =>
    -- The next challenger occurs in the original catalog. The
    -- induction hypothesis can use any viable candidate for the tail.
    obtain ⟨hy, tail⟩ := List.cons_subset.mp inside
    rw [List.foldl_cons]
    cases vy : ok y with
    | false =>
      -- An ineligible y can neither replace c nor win the search.
      have miss : wins xs ok le y = false := by simp [wins, vy]
      simpa [step, vy, List.find?_cons, miss] using ih tail c live
    | true =>
      -- With no incumbent, y comes first. Otherwise one comparison
      -- determines which candidate to carry through the suffix.
      have next := ih tail (some y) (by simpa using vy)
      cases c with
      | none =>
        cases wy : wins xs ok le y <;>
          simpa [Option.filter_some, step, vy, List.find?_cons, wy] using next
      | some x =>
        cases xy : le x y with
        | false =>
          -- The viable y refutes x, even if y itself later fails.
          have miss : wins xs ok le x = false := by
            rw [Bool.eq_false_iff]
            intro hx
            have h := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hx).2) y hy
            simp [vy, xy] at h

          -- Start the suffix at y, whether or not y wins.
          cases wy : wins xs ok le y <;>
            simpa [step, vy, xy, Option.filter_some, List.find?_cons, miss, wy]
              using next
        | true =>
          -- If y wins, x already wins and has priority. Otherwise
          -- dropping y cannot change the first successful entry.
          have keep := ih tail (some x) live
          cases wy : wins xs ok le y with
          | false => simpa [step, vy, xy, List.find?_cons, wy] using keep
          | true =>
            have wx := inherits xs ok le trans (live x rfl) xy wy
            simpa [step, vy, xy, Option.filter_some, List.find?_cons, wy, wx]
              using keep

/-- Exact agreement includes the first representative of a tie and
both failures. Coverage is needed only to interpret that answer over
the entire witness type. Neither totality nor reflexivity is needed. -/
theorem linear_eq (xs : List W) (ok : W → Bool) (le : W → W → Bool)
    (trans : TransitiveOn ok le) :
    linear xs ok le = choose xs ok le := by
  -- Only the search for the first winner needs transitivity.
  -- Finding any viable witness uses the independent fold invariant.
  have first := scan xs ok le trans xs (List.Subset.refl xs) none (by simp)
  have empty := fold_none xs ok le none
  simp only [Option.filter_none, Option.none_or] at first
  simp only [true_and] at empty

  -- Replace the reference search with the verified survivor. The
  -- empty case then rules out even a single viable entry.
  unfold linear choose
  rw [← first]
  cases picked : xs.foldl (step ok le) none with
  | none => simp [empty.mp picked]
  | some x =>
    -- Even if x fails verification, the viable set is nonempty.
    have found : xs.find? ok ≠ none := fun h => by simpa [picked] using empty.mpr h
    cases h : xs.find? ok with
    | none => exact absurd h found
    | some _ => cases win : wins xs ok le x <;> simp [Option.filter_some, win]

/-- info: 'Preferred.linear_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms linear_eq

/-- Completeness. If a least witness exists, the scan issues one.
On a tie, catalog order may select a different witness from x. -/
theorem linear_complete (xs : List W) (ok : W → Bool) (le : W → W → Bool)
    (covers : ∀ y, ok y = true → y ∈ xs) (trans : TransitiveOn ok le)
    {x : W} (least : IsLeast ok le x) :
    ∃ y, linear xs ok le = .chosen y ∧ IsLeast ok le y := by
  cases answer : linear xs ok le with
  | chosen y =>
    -- The final check certifies y, even if it differs from x.
    exact ⟨y, rfl, linear_sound xs ok le covers answer⟩
  | infeasible =>
    -- The viability of x alone rules out an empty scan.
    exact absurd ⟨x, least.1⟩ ((linear_infeasible_iff xs ok le covers).mp answer)
  | noLeast =>
    -- Only this case needs transitivity. Agreement with exhaustive
    -- search would rule out every least witness, contradicting x.
    rw [linear_eq xs ok le trans] at answer
    have correct := choose_correct xs ok le covers
    rw [answer] at correct
    exact absurd ⟨x, least⟩ correct.2

/-- info: 'Preferred.linear_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms linear_complete

/-! ## Keep the request fixed and change the comparison

Use the [three roles](../docs/LEAST_AUTHORITY.md#change-one-permission)
before Reader gains history access. In this example there are four
uses with no additional context. Bits 0 through 3 stand for read,
metadata, listing, and history, respectively. -/

open Shikaku

inductive Role where
  | reader | auditor | readOnly
  deriving DecidableEq

inductive Request where
  | read | readMetadata | history | listAndHistory

inductive Criterion where
  | authority | fee

/-- Reader and Auditor share read and metadata. Each adds one use. -/
def rights : Role → Nat
  | .reader => 1 + 2 + 4
  | .auditor => 1 + 2 + 8
  | .readOnly => 1

/-- The issuer sets these illustrative prices in credits. -/
def price : Role → Nat
  | .reader | .auditor => 1
  | .readOnly => 2

def required : Request → Nat
  | .read => 1
  | .readMetadata => 1 + 2
  | .history => 8
  | .listAndHistory => 4 + 8

/-- Slots 0 and 1 describe the candidate and rival permission sets.
Slots 2 and 3 hold their prices. Slot 4 holds the request mask.
The expressions never read the other tables. -/
def facts (x y : Role) (need : Nat) : Facts where
  words
    | 0 => rights x
    | 1 => rights y
    | 2 => price x
    | 3 => price y
    | 4 => need
    | _ => 0
  flags := fun _ => false
  ids := fun _ => ⟨List.replicate 16 0, by simp⟩

/-- The candidate must contain every requested bit. -/
def meetsRequest : Expr .flag := .bits .contains (.word 0) (.word 4)

/-- Which candidate ranks at least as well? For authority, the rival
must contain every permission of the candidate, so the operands of
containment reverse. For price, compare the two fees directly. -/
def ordering : Criterion → Expr .flag
  | .authority => .bits .contains (.word 1) (.word 0)
  | .fee => .le (.word 2) (.word 3)

/-- The request check ignores the rival. The comparisons ignore the
request. Fill those unused slots to give Lean a total fact table. -/
def viable (q : Request) (x : Role) : Bool :=
  meetsRequest.eval (facts x x (required q))

def prefer (c : Criterion) (x y : Role) : Bool :=
  (ordering c).eval (facts x y 0)

/-- Both comparisons are preorders, including the tie on price.
The finite role type lets us check every pair of premises for
transitivity, even for roles that a particular request excludes. -/
theorem preorder (c : Criterion) :
    (∀ x, prefer c x x = true) ∧
    (∀ x y z, prefer c x y = true → prefer c y z = true →
      prefer c x z = true) := by
  constructor
  · intro x
    cases c <;> cases x <;> decide
  · intro x y z
    cases c <;> cases x <;> cases y <;> cases z <;> decide

def catalog : List Role := [.reader, .auditor, .readOnly]

-- Ask Lean to fill in a role only when the search returns `chosen`.
-- Matching that constructor forces reduction of the search. The other
-- two branches must prove the corresponding failure.
set_option trace.compiler.ir.result true in
def build (q : Request) (c : Criterion) :
    {answer : Answer Role // linear catalog (viable q) (prefer c) = answer} := by
  cases q <;> cases c <;>
    first
    | exact ⟨.chosen _, rfl⟩
    | exact ⟨.infeasible, rfl⟩
    | exact ⟨.noLeast, rfl⟩

def issue (q : Request) (c : Criterion) : Answer Role :=
  (build q c).val

/-- The table retains the reference selector's exact tie-break, even
though specialization now reduces only the two-pass selector. -/
theorem issue_eq (q : Request) (c : Criterion) :
    issue q c = choose catalog (viable q) (prefer c) :=
  (build q c).property.symm.trans
    (linear_eq _ _ _ fun x y z _ _ _ => (preorder c).2 x y z)

/-- Transfer the general guarantee to the inferred answers. This is
where the proof must account for every viable role in the domain. -/
theorem issue_correct (q : Request) (c : Criterion) :
    Correct (viable q) (prefer c) (issue q c) := by
  rw [issue_eq]
  apply choose_correct
  intro x _
  cases x <;> decide

#print axioms issue_correct

-- A custom ReadOnly grant minimizes authority. The first standard
-- role minimizes price. The request is identical in both cases.
example : issue .read .authority = .chosen .readOnly := rfl
example : issue .read .fee = .chosen .reader := rfl

-- Metadata rules out ReadOnly. Neither remaining permission set
-- contains the other. Both roles still tie on price.
example : issue .readMetadata .authority = .noLeast := rfl
example : issue .readMetadata .fee = .chosen .reader := rfl

-- Only Auditor has history. No offered role has both extra uses.
example : issue .history .authority = .chosen .auditor := rfl
example : issue .history .fee = .chosen .auditor := rfl
example : issue .listAndHistory .authority = .infeasible := rfl
example : issue .listAndHistory .fee = .infeasible := rfl

-- Reverse the tie-break. It can change a price tie, but cannot make
-- two incomparable roles into a least grant.
example : linear catalog.reverse (viable .readMetadata) (prefer .fee) =
    .chosen .auditor := rfl
example : linear catalog.reverse (viable .readMetadata) (prefer .authority) =
    .noLeast := rfl

-- Omitting ReadOnly changes the answer to an ordinary read. Reader
-- and Auditor alone cannot discharge the coverage premise in this case.
example : linear [Role.reader, .auditor] (viable .read) (prefer .authority) =
    .noLeast := rfl

-- Omit Auditor as well. Reader wins the one-entry catalog, but
-- ReadOnly refutes its claim to least authority for the same request.
example : linear [Role.reader] (viable .read) (prefer .authority) =
    .chosen .reader := rfl
example : ¬ IsLeast (viable .read) (prefer .authority) .reader := by
  intro least
  exact absurd (least.2 .readOnly rfl) (by decide)

-- Skip the ineligible first entry. Duplicating Reader at the end
-- cannot displace Auditor on a tie. An empty catalog has no survivor.
example : linear [.readOnly, .auditor, .reader, .reader] (viable .readMetadata)
    (prefer .fee) = .chosen .auditor := rfl
example : linear [] (viable .read) (prefer .fee) = .infeasible := rfl

/-- Break transitivity while keeping reflexivity. Reader ranks at
least as well as Auditor, and Auditor as well as everyone, but Reader
fails against ReadOnly. The fold skips the only winner, Auditor. -/
private def broken : Role → Role → Bool
  | .auditor, _ | .reader, .auditor => true
  | x, y => decide (x = y)

-- The catalog covers every role. Auditor really is least, yet the
-- nontransitive comparison can eliminate it before the final check.
example : ¬ TransitiveOn (viable .read) broken := by
  intro trans
  exact absurd (trans .reader .auditor .readOnly rfl rfl rfl rfl rfl) (by decide)

example : IsLeast (viable .read) broken .auditor := ⟨rfl, fun _ _ => rfl⟩
example : choose catalog (viable .read) broken = .chosen .auditor := rfl

-- Check the two traces in the guide. scanl includes the initial
-- empty state and then the candidate after each step of the fold.
example : catalog.scanl (step (viable .read) broken) none =
    [none, some .reader, some .reader, some .readOnly] := rfl
example : linear catalog (viable .read) broken = .noLeast := rfl

example : catalog.reverse.scanl (step (viable .read) broken) none =
    [none, some .readOnly, some .auditor, some .auditor] := rfl
example : linear catalog.reverse (viable .read) broken = .chosen .auditor := rfl

-- A metadata request excludes ReadOnly. On the two remaining roles
-- the same comparison is transitive, so every catalog is safe to scan.
example (xs : List Role) :
    linear xs (viable .readMetadata) broken = choose xs (viable .readMetadata) broken := by
  apply linear_eq
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

end Preferred
