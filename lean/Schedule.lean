import Init

/-!
# How many live values does this graph need?

Compute p from a and b, q from c and d, r from p and q, then s from
p and r. Evaluating all four inputs first needs four slots. Can a
different topological order use three? Could any order use just two?

A witness is a list of node numbers. We check it once, then use a
separate exhaustive search to prove the minimum for this graph. The
search needs neither a SAT encoding nor a certificate. We count values
after each step, allowing a result to reuse a slot at its last read.
There are no spills or repeated evaluations.
-/

set_option autoImplicit false

namespace Schedule

/-- In source order these are a, b, c, d, p, q, r, and s. -/
def nodes : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The edges come from the input list of each operation. In particular
p has two users, so evaluating r leaves p live for s. -/
def inputs : Nat → List Nat
  | 4 => [0, 1]
  | 5 => [2, 3]
  | 6 => [4, 5]
  | 7 => [4, 6]
  | _ => []

/-- The caller consumes s after the last step. -/
def output : Nat := 7

/-- A set of nodes uses bit j for node j. The empty set is zero. -/
def insert (bits j : Nat) : Nat := bits ||| 2^j

def has (bits j : Nat) : Bool := bits &&& 2^j != 0

def allDone : Nat := nodes.foldl insert 0

/-- A step is legal if its result is new and all its inputs exist. -/
def ready (done j : Nat) : Bool :=
  !has done j && (inputs j).all (has done)

/-- Count each computed value once if a future operation or the caller
still needs it. This accounts for sharing even when users are far apart. -/
def count (done : Nat) : Nat :=
  (nodes.filter fun j =>
    has done j && (j == output ||
      nodes.any fun u => !has done u && (inputs u).contains j)).length

/-- Starting with the nodes in done, check a proposed suffix. Its peak
is the larger of the live count just after its first step and the peak
of all later steps. An empty suffix is valid only after all nodes ran.
A bad index, a duplicate, or a premature use fails the whole check. -/
def measure (done : Nat) : List Nat → Option Nat
  | [] => if done = allDone then some 0 else none
  | j :: tail =>
    if j ∈ nodes ∧ ready done j = true then
      let next := insert done j
      (measure next tail).map (max (count next))
    else none

/-- A legal suffix fits when its peak is at most k values. -/
def Fits (k done : Nat) (order : List Nat) : Prop :=
  ∃ peak, measure done order = some peak ∧ peak ≤ k

/-- A maximum fits precisely when both terms do. This gives the search
a reason to prune a prefix as soon as one live count exceeds k. -/
theorem fits_cons {k done j : Nat} {tail : List Nat} :
    Fits k done (j :: tail) ↔
      j ∈ nodes ∧ ready done j = true ∧
      count (insert done j) ≤ k ∧ Fits k (insert done j) tail := by
  simp only [Fits, measure]
  split
  · rename_i ok
    cases measure (insert done j) tail <;> simp [ok.1, ok.2, Nat.max_le]
  · rename_i bad
    rw [← and_assoc]
    simp [bad]

/-- Try every possible next node until a witness fits or the candidates
run out. The remaining length decreases even for a graph with a cycle. -/
def search (k : Nat) : Nat → Nat → Bool
  | 0, done => done == allDone
  | n + 1, done => nodes.any fun j =>
    ready done j && (decide (count (insert done j) ≤ k) && search k n (insert done j))

/-- From any completed set, the search succeeds exactly when some legal
suffix of the requested length fits. Induct on length, keeping the set
arbitrary so we can add a node before invoking the induction hypothesis. -/
theorem search_iff (k n done : Nat) :
    search k n done = true ↔ ∃ order : List Nat, order.length = n ∧ Fits k done order := by
  induction n generalizing done with
  | zero =>
    by_cases finished : done = allDone <;> simp [search, Fits, measure, finished]
  | succ n ih =>
    simp only [search, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · -- Prefix the smaller witness with the node selected by the search.
      rintro ⟨j, hj, readyJ, bound, tail, len, fits⟩
      exact ⟨j :: tail, by simp [len], fits_cons.mpr ⟨hj, readyJ, bound, fits⟩⟩
    · -- A legal first step is among the choices, and its tail still fits.
      rintro ⟨order, len, fits⟩
      cases order with
      | nil => simp at len
      | cons j tail =>
        obtain ⟨hj, readyJ, bound, rest⟩ := fits_cons.mp fits
        exact ⟨j, hj, readyJ, bound, tail, Nat.succ.inj len, rest⟩

/-- Computing q early releases c and d before a and b are both live. -/
def candidate : List Nat := [3, 2, 5, 1, 0, 4, 6, 7]

theorem source_peak : measure 0 nodes = some 4 := by decide +kernel
theorem candidate_peak : measure 0 candidate = some 3 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem two : search 2 8 0 = false := by decide +kernel

/-- Three is the least sufficient capacity. Any smaller bound would
also give a witness at two. Conversely the same three-slot schedule
works for every larger bound. -/
theorem minimum_iff (k : Nat) :
    (∃ order : List Nat, order.length = 8 ∧ Fits k 0 order) ↔ 3 ≤ k := by
  constructor
  · rintro ⟨order, len, peak, valid, bound⟩
    apply Nat.le_of_not_lt
    intro small
    have found := (search_iff 2 8 0).mpr ⟨order, len, peak, valid, Nat.le_trans bound (Nat.le_of_lt_succ small)⟩
    simp [two] at found
  · exact fun bound => ⟨candidate, rfl, 3, candidate_peak, bound⟩

end Schedule
