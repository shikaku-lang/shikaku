import Shikaku.Core

/-!
# Can two predicates choose a witness?

Alice needs to read an object. Standard roles cost one credit and
allow extra operations. The custom ReadOnly role costs two credits.
Which role should an issuer choose?

Fix the request and trusted facts. The first predicate decides whether
a candidate works. The second compares two candidates. This experiment
uses [typed Shikaku expressions](Shikaku/Core.lean) for both. Lean
scans a finite catalog at most twice and specializes the result. We prove
exact agreement with trying every candidate in order. See the
[witness guide](../docs/WITNESSES.md#can-the-ordering-be-a-predicate).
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
in that order. Getting no survivor means there was no viable entry.
All comparisons in wins still range over the original catalog xs. -/
private theorem scan (xs : List W) (ok : W → Bool) (le : W → W → Bool)
    (trans : TransitiveOn ok le)
    (rest : List W) (inside : rest ⊆ xs) (c : Option W) (live : ∀ x ∈ c, ok x = true) :
    let picked := rest.foldl (step ok le) c
    picked.filter (wins xs ok le) =
      (c.filter (wins xs ok le)).or (rest.find? (wins xs ok le)) ∧
    (picked = none ↔ c = none ∧ rest.find? ok = none) := by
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
  -- Start without a candidate. The two parts of the invariant now
  -- describe exactly the two searches made by choose.
  have ⟨first, empty⟩ := scan xs ok le trans xs (List.Subset.refl xs) none (by simp)
  simp only [Option.filter_none, Option.none_or, true_and] at first empty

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

example : choose catalog (viable .read) broken = .chosen .auditor := rfl
example : linear catalog (viable .read) broken = .noLeast := rfl

-- A metadata request excludes ReadOnly. On the two remaining roles
-- the same comparison is transitive, so every catalog is safe to scan.
example (xs : List Role) :
    linear xs (viable .readMetadata) broken = choose xs (viable .readMetadata) broken := by
  apply linear_eq
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

end Preferred
