import Shikaku.Preparation

/-!
# Does the cheapest candidate meet the request?

Suppose a 20-byte implementation can reveal a secret and a 22-byte
implementation has a fixed trace. A size search may prefer the first.
A constant-time request with a secret input must reject the first
candidate even when it fits the budget.

The host supplies costs and classifications. Prove the decision for
all five flags and three 64-bit words, then use it in a model of the
[host search](../../rust/superoptimize-core/src/search.rs). The policy
cannot tell whether the host measured the right program.
-/

set_option autoImplicit false

namespace Superoptimize.Policy
open Shikaku

/-- These flags stay fixed throughout a search. The limit changes
when the host finds a cheaper implementation. -/
structure Request where
  speed : Bool
  constantTime : Bool
  publicInput : Bool

/-- Keep the two trace flags independent. Even if the host claims
there is no observation, an unknown trace cannot qualify for a
constant-time request. -/
structure Cost where
  bytes : UInt64
  instructions : UInt64
  known : Bool
  observesInput : Bool

/-- Speed here counts static instructions. Neither objective measures
cycles or establishes that the instructions have fixed latency. -/
def score (r : Request) (c : Cost) : UInt64 :=
  if r.speed then c.instructions else c.bytes

/-- A constant-time request needs a known trace. If that trace can
depend on the input, the request must also permit disclosure. -/
def permitted (r : Request) (c : Cost) : Bool :=
  if r.constantTime then c.known && (if c.observesInput then r.publicInput else true)
  else true

/-- The four requirements of [the named predicate](../../superoptimize/policy.shk).
The score comparisons share word slot 2. The last disjunction is
right-associated in the source. -/
def rule : Expr .flag :=
  .and (.or (.flag 0) (.le (.word 0) (.word 2)))
  (.and (.or (.not (.flag 0)) (.le (.word 1) (.word 2)))
  (.and (.or (.not (.flag 1)) (.flag 3))
        (.or (.not (.flag 1)) (.or (.flag 2) (.not (.flag 4))))))

/-- Use the same finite tables as the Rust adapter. A swapped flag
or an out-of-bounds read would change the theorem below. -/
def facts (r : Request) (c : Cost) (limit : UInt64) : FiniteFacts where
  words := [c.bytes, c.instructions, limit]
  flags := [r.speed, r.constantTime, r.publicInput, c.known, c.observesInput]

/-- [Check.lean](Check.lean) compares these bytes with compilation
of the named entry. The four requirements cost 25 VM instructions
regardless of which objective or trace policy the caller chooses. -/
def program := serialize (compile rule)

def run (r : Request) (c : Cost) (limit : UInt64) : Option Bool :=
  executeFinite (facts r c limit) program 25

/-- For every input the finite VM returns a decision. It accepts
exactly the permitted candidates at or below the inclusive limit. -/
theorem decision (r : Request) (c : Cost) (limit : UInt64) :
    run r c limit = some (permitted r c && decide ((score r c).toNat ≤ limit.toNat)) := by
  -- The decoded program needs exactly the five flags and three words
  -- above. Once those loads are justified we can use the total model.
  have covered : (facts r c limit).covers (requiredInputs (compile rule)) = true := by rfl
  rw [run, program, executeFinite_eq _ _ _ _ (roundtrip (compile rule)), ite_eq_left covered,
    bytecode_correct _ rule _ _ rfl (by decide)]

  -- Read the declared slots. The two implications select a single
  -- comparison, and the two disclosure checks reduce to permission.
  change some ((r.speed || decide (c.bytes.toNat ≤ limit.toNat)) &&
    ((!r.speed || decide (c.instructions.toNat ≤ limit.toNat)) &&
    ((!r.constantTime || c.known) &&
     (!r.constantTime || (r.publicInput || !c.observesInput))))) = _
  cases hs : r.speed <;> cases ht : r.constantTime <;> cases ho : c.observesInput <;>
    simp [score, permitted, hs, ht, ho, Bool.and_comm, Bool.and_assoc]

/-- Model the host's checked subtraction. Start with every 64-bit
score in range. After a win at n, ask for at most n - 1. Zero has
no predecessor, so a zero-cost winner needs no further VM calls. -/
def improves (r : Request) (old : Option Cost) (c : Cost) : Bool :=
  match old with
  | none => run r c 0xffff_ffff_ffff_ffff == some true
  | some b =>
    let n := score r b
    n != 0 && run r c (n - 1) == some true

/-- Only a strict improvement can displace an incumbent. In
particular, a tie preserves the earlier candidate, even at zero. -/
theorem improves_iff (r : Request) (old : Option Cost) (c : Cost) :
    improves r old c = true ↔ permitted r c = true ∧
      ∀ b ∈ old, (score r c).toNat < (score r b).toNat := by
  cases old with
  | none =>
    have top : (score r c).toNat ≤ 2^64 - 1 := by
      have bound := UInt64.toNat_lt (score r c)
      omega
    simp [improves, decision]
    exact fun _ => top
  | some b =>
    -- Subtraction in UInt64 can wrap. Prove the zero case separately
    -- before interpreting the predecessor as subtraction in Nat.
    by_cases h : score r b = 0
    · simp [improves, h]
    have hn : (score r b).toNat ≠ 0 := fun z => h (UInt64.toNat_inj.mp z)
    have pos : 1 ≤ score r b := UInt64.le_iff_toNat_le.mpr (Nat.pos_of_ne_zero hn)
    simp [improves, decision, h, UInt64.toNat_sub_of_le _ _ pos]
    omega

variable {α : Type}

/-- A candidate can carry arbitrary data, such as the expression
the macro will emit. The comparison sees only its cost record. -/
def consider (r : Request) (cost : α → Cost) (old : Option α) (x : α) : Option α :=
  if improves r (old.map cost) (cost x) then some x else old

/-- The answer must come from the supplied list, be permitted, and
cost no more than any permitted alternative. No answer means that
every member is inadmissible, including the case of an empty list. -/
def Best (r : Request) (cost : α → Cost) (xs : List α) : Option α → Prop
  | none => ∀ x ∈ xs, permitted r (cost x) ≠ true
  | some w => w ∈ xs ∧ permitted r (cost w) = true ∧
      ∀ x ∈ xs, permitted r (cost x) = true →
        (score r (cost w)).toNat ≤ (score r (cost x)).toNat

/-- One step extends the prefix for which the incumbent is optimal.
The winning candidate need not be unique. -/
private theorem extend (r : Request) (cost : α → Cost) (xs : List α) (old : Option α)
    (x : α) (best : Best r cost xs old) :
    Best r cost (xs ++ [x]) (consider r cost old x) := by
  -- With no winner yet, none of the old entries are eligible. Only
  -- the new element can turn the empty answer into a successful one.
  cases old with
  | none =>
    simp only [Best] at best
    unfold consider
    split
    next wins =>
      have allowed := ((improves_iff ..).mp wins).1
      refine ⟨by simp, allowed, ?_⟩
      intro y member ok
      rcases List.mem_append.mp member with before | last
      · exact (best y before ok).elim
      · cases List.mem_singleton.mp last
        exact Nat.le_refl _
    next fails =>
      simp [improves_iff] at fails
      intro y member ok
      rcases List.mem_append.mp member with before | last
      · exact best y before ok
      · cases List.mem_singleton.mp last
        simp [fails] at ok
  | some w =>
    -- A cheaper admissible proposal beats the entire prefix by
    -- transitivity. Otherwise the incumbent still bounds the price
    -- of every admissible proposal, including the new one.
    obtain ⟨member, allowed, bound⟩ := best
    unfold consider
    split
    next wins =>
      have h := (improves_iff ..).mp wins
      have lt := h.2 (cost w) (by simp)
      refine ⟨by simp, h.1, ?_⟩
      intro y mem ok
      rcases List.mem_append.mp mem with before | last
      · exact Nat.le_trans (Nat.le_of_lt lt) (bound y before ok)
      · cases List.mem_singleton.mp last
        exact Nat.le_refl _
    next fails =>
      refine ⟨List.mem_append_left _ member, allowed, ?_⟩
      intro y mem ok
      rcases List.mem_append.mp mem with before | last
      · exact bound y before ok
      · cases List.mem_singleton.mp last
        apply Nat.le_of_not_lt
        intro lt
        exact fails ((improves_iff ..).mpr ⟨ok, by simpa using lt⟩)

/-- The specification covers arbitrary candidate lists, either
objective, all trace classifications, and every 64-bit cost. It
makes no claim about alternatives omitted from the list. -/
theorem optimal (r : Request) (cost : α → Cost) (xs : List α) :
    Best r cost xs (xs.foldl (consider r cost) none) := by
  -- The accumulator represents the already visited prefix. Extending
  -- it by one entry maintains the invariant until the suffix is empty.
  suffices scan : ∀ (rest prefixList : List α) (old : Option α),
      Best r cost prefixList old →
      Best r cost (prefixList ++ rest) (rest.foldl (consider r cost) old) by
    simpa using scan xs [] none (by simp [Best])
  intro rest
  induction rest with
  | nil => simp
  | cons x tail ih =>
    intro prefixList old best
    simpa using ih (prefixList ++ [x]) _ (extend r cost prefixList old x best)

/-- Model the constant check in `Request::minimum`. Use the proposed
winner's score as one fixed inclusive limit. Every earlier candidate
must fail at that limit, since an earlier tie would win. Later ties
are harmless. These checks recover the exact result of the host's
search even when several candidates have the same minimum cost. -/
theorem certificate_sound (r : Request) (cost : α → Cost) (pre post : List α) (w : α)
    (admit : run r (cost w) (score r (cost w)) = some true)
    (earlier : ∀ x ∈ pre, run r (cost x) (score r (cost w)) ≠ some true)
    (later : ∀ x ∈ post, run r (cost x) (score r (cost w)) = some true →
      ¬ (score r (cost x)).toNat < (score r (cost w)).toNat) :
    (pre ++ [w] ++ post).foldl (consider r cost) none = some w := by
  -- The prefix incumbent, if any, is permitted and belongs to the
  -- prefix. It must therefore cost strictly more than the proposal.
  have pick : consider r cost (pre.foldl (consider r cost) none) w = some w := by
    have best := optimal r cost pre
    generalize pre.foldl (consider r cost) none = old at best ⊢
    unfold consider
    apply ite_eq_left
    apply (improves_iff ..).mpr
    refine ⟨by simpa [decision] using admit, ?_⟩
    cases old with
    | none => simp
    | some x =>
      obtain ⟨mem, ok, _⟩ := best
      simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
      apply Nat.lt_of_not_ge
      intro le
      exact earlier x mem (by simp [decision, ok, le])
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, pick]

  -- A later strict improvement would also pass the fixed inclusive
  -- bound, contradicting the check for that particular candidate.
  induction post with
  | nil => rfl
  | cons x tail ih =>
    have keep : consider r cost (some w) x = some w := by
      unfold consider
      apply ite_eq_right
      intro wins
      obtain ⟨ok, cheaper⟩ := (improves_iff ..).mp wins
      have lt := cheaper (cost w) (by simp)
      exact later x (by simp) (by simp [decision, ok, Nat.le_of_lt lt]) lt
    rw [List.foldl_cons, keep]
    exact ih fun y mem => later y (List.mem_cons_of_mem _ mem)

end Superoptimize.Policy
