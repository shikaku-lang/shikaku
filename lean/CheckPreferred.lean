import Shikaku.Core

/-!
# Can two predicates choose a witness?

Alice needs to read an object. Standard roles cost one credit and
allow extra operations. The custom ReadOnly role costs two credits.
Which role should an issuer choose?

Fix the request and trusted facts. The first predicate decides whether
a candidate works. The second compares two candidates. This experiment
uses [typed Shikaku expressions](Shikaku/Core.lean) for both. Lean
enumerates a finite catalog and specializes the result. See the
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
    {answer : Answer Role // choose catalog (viable q) (prefer c) = answer} := by
  cases q <;> cases c <;>
    first
    | exact ⟨.chosen _, rfl⟩
    | exact ⟨.infeasible, rfl⟩
    | exact ⟨.noLeast, rfl⟩

def issue (q : Request) (c : Criterion) : Answer Role :=
  (build q c).val

/-- Transfer the general guarantee to the inferred answers. This is
where the proof must account for every viable role in the domain. -/
theorem issue_correct (q : Request) (c : Criterion) :
    Correct (viable q) (prefer c) (issue q c) := by
  unfold issue
  rw [← (build q c).property]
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
example : choose catalog.reverse (viable .readMetadata) (prefer .fee) =
    .chosen .auditor := rfl
example : choose catalog.reverse (viable .readMetadata) (prefer .authority) =
    .noLeast := rfl

-- Omitting ReadOnly changes the answer to an ordinary read. Reader
-- and Auditor alone cannot discharge the coverage premise in this case.
example : choose [Role.reader, .auditor] (viable .read) (prefer .authority) =
    .noLeast := rfl

end Preferred
