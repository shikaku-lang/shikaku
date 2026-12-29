import Shikaku.ByteCompile
import Shikaku.ByteVM

/-!
# Does resolving bytes commute with compilation?

Consider `offset + count <= len(payload)`. The [source evaluator](Surface/Plan.lean)
specializes the length to a literal, then evaluates a scalar expression.
The [compiler](ByteCompile.lean) emits a load and a length instruction
before any bytes arrive. After the [VM](ByteVM.lean) groups and resolves
those instructions, we get exactly the scalar compiler's code.

Prove this with an arbitrary continuation `k`. Each proof consumes one
fragment of a successfully grouped program and recovers the grouping of
the suffix. This also shows that every byte lookup the source evaluator
will make succeeds, even in a Boolean arm whose value cannot matter.
-/

set_option autoImplicit false

namespace Shikaku.Bytes

open Surface

/-- Both evaluators see the same data at every declared slot. The VM
has a positional table and the reference evaluator has admitted views.
For binary patterns the declarations include the captured views. -/
def SameViews (rows : List (UInt8 × Contract)) (xs : Table) (table : Views) : Prop :=
  ∀ i, i ∈ rows.map Prod.fst → ∃ v : Admitted, table.lookup i = some v ∧
    v.view.data = (xs[i.toNat]?.getD [])

variable {rows : List (UInt8 × Contract)} {xs : Table} {table : Views}
  {k : List Instr} {ops : List Leaf}

-- Each emission rule threads its continuation through unchanged.
-- Appending a suffix to both ends gives another derivation.
private theorem append_emits {t : Ty} {e : Expr t} {before out : List Op}
    (h : ScalarWitness.Emits e before out) (after : List Op) :
    ScalarWitness.Emits e (before ++ after) (out ++ after) := by
  induction h <;> constructor <;> assumption

private theorem peel (xs : Table) {op : Op}
    (h : group rows (.scalar op :: k) = some ops) :
    ∃ tail, group rows k = some tail ∧
      ops.map (Leaf.resolve xs) = op :: tail.map (Leaf.resolve xs) := by
  rw [group] at h
  obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨tail, ht, rfl⟩

-- The byte compiler embeds a list of scalar instructions by a right
-- fold. Peeling them in order recovers the list before the suffix.
private theorem peel_many (xs : Table) (code : List Op)
    (h : group rows (code.foldr (fun op rest => .scalar op :: rest) k) = some ops) :
    ∃ tail, group rows k = some tail ∧
      ops.map (Leaf.resolve xs) = code ++ tail.map (Leaf.resolve xs) := by
  induction code generalizing ops with
  | nil => exact ⟨_, h, rfl⟩
  | cons op rest ih =>
    rw [List.foldr_cons] at h
    obtain ⟨_, ht, head⟩ := peel xs h
    obtain ⟨tail, hk, more⟩ := ih ht
    exact ⟨tail, hk, by rw [head, more]; rfl⟩

private theorem scalar_correct (xs : Table) {t : Ty} {e : Expr t}
    (h : group rows (scalar e k) = some ops) :
    ∃ tail, group rows k = some tail ∧
      ops.map (Leaf.resolve xs) = emit e (tail.map (Leaf.resolve xs)) := by
  obtain ⟨tail, ht, code⟩ := peel_many xs (emit e []) h
  refine ⟨tail, ht, ?_⟩
  rw [code]
  exact (ScalarWitness.emits_iff _ _ _).mp
    (append_emits (ScalarWitness.build e []).property _)

-- Grouping checked the slot against the contract table. The matching
-- view supplies both the reference lookup and its actual contents.
private theorem fetch_of_lookup (same : SameViews rows xs table) {i : UInt8}
    (found : (rows.lookup i).isSome) :
    ∃ v, fetch table i = .ok v ∧ v.view.data = (xs[i.toNat]?.getD []) := by
  obtain ⟨row, mem, eq⟩ := List.lookup_isSome_iff.mp found
  obtain ⟨v, look, data⟩ := same i (List.mem_map.mpr ⟨row, mem, (eq_of_beq eq).symm⟩)
  exact ⟨v, by simp [fetch, look], data⟩

private theorem word_correct (same : SameViews rows xs table) {w : WordTerm}
    (h : group rows (word w k) = some ops) :
    ∃ e tail, resolveWord table w = .ok e ∧ group rows k = some tail ∧
      ops.map (Leaf.resolve xs) = emit e (tail.map (Leaf.resolve xs)) := by
  cases w with
  | scalar e =>
    rw [word] at h
    obtain ⟨tail, ht, code⟩ := scalar_correct xs h
    exact ⟨e, tail, rfl, ht, code⟩
  | len i =>
    -- The bound determines admission. Both instructions use the
    -- actual length of the view, which can be smaller than the bound.
    cases hi : rows.lookup i
    · rw [word, group, hi] at h; contradiction
    simp [word, group, hi, guard, Option.bind_eq_some_iff] at h
    obtain ⟨tail, ht, rfl⟩ := h
    obtain ⟨v, get, data⟩ := fetch_of_lookup same (i := i) (by simp [hi])
    refine ⟨.lit v.view.len, tail, ?_, ht, ?_⟩
    · rw [resolveWord, get]; rfl
    · rw [View.len, data]; rfl

-- A comparison can have two different contracts. Whole-view equality
-- still has the same meaning as the VM's length test followed by data
-- equality. The comparison charge has already been recorded by group.
private theorem same_correct (same : SameViews rows xs table) {i j : UInt8}
    (h : group rows (.load i :: .load j :: .equal :: k) = some ops) :
    ∃ e tail, resolvePlan table (.bytesEqual i j) = .ok e ∧ group rows k = some tail ∧
      ops.map (Leaf.resolve xs) = emit e (tail.map (Leaf.resolve xs)) := by
  simp only [group, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, hi, _, hj, tail, ht, rfl⟩ := h
  obtain ⟨a, left, da⟩ := fetch_of_lookup same (i := i) (by simp [hi])
  obtain ⟨b, right, db⟩ := fetch_of_lookup same (i := j) (by simp [hj])
  have eq : equal a.view b.view =
      (a.view.data.length == b.view.data.length && a.view.data == b.view.data) := by
    rw [Bool.eq_iff_iff, equal_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => ⟨congrArg List.length h, h⟩, And.right⟩
  refine ⟨.bool (equal a.view b.view), tail, ?_, ht, ?_⟩
  · simp only [resolvePlan, left, right, Bind.bind, Except.bind]; rfl
  · rw [eq, da, db]; rfl

mutual
/-- Resolving the emitted code for a checked plan produces exactly
the scalar instructions for its specialization, in the same order,
with the same remaining code. The continuation can already contain
byte operations belonging to a surrounding expression. -/
theorem emitPlan_correct (same : SameViews rows xs table) (p : Plan)
    {k : List Instr} {ops : List Leaf} (h : group rows (emitPlan p k) = some ops) :
    ∃ e tail, resolvePlan table p = .ok e ∧ group rows k = some tail ∧
      ops.map (Leaf.resolve xs) = emit e (tail.map (Leaf.resolve xs)) := by
  cases p <;> rw [emitPlan.eq_def] at h
  case scalar e =>
    obtain ⟨tail, ht, code⟩ := scalar_correct xs h
    exact ⟨e, tail, rfl, ht, code⟩
  case bytesEqual => exact same_correct same h
  case compare op a b =>
    -- The operator determines the last instruction. Both operands
    -- can independently be scalar expressions or lengths.
    obtain ⟨x, _, hx, ha, ca⟩ := word_correct same h
    obtain ⟨y, _, hy, hb, cb⟩ := word_correct same ha
    obtain ⟨tail, ht, cmp⟩ := peel xs hb
    refine ⟨match (generalizing := false) op with
      | .eq => .eqWord x y
      | .lt => .lt x y
      | .le => .le x y, tail, ?_, ht, ?_⟩
    · cases op <;> simp only [resolvePlan, hx, hy, Bind.bind, Except.bind] <;> rfl
    · rw [ca, cb, cmp]; cases op <;> rfl
  case sum op a b c =>
    obtain ⟨x, _, hx, ha, ca⟩ := word_correct same h
    obtain ⟨y, _, hy, hb, cb⟩ := word_correct same ha
    obtain ⟨z, _, hz, hc, cc⟩ := word_correct same hb
    obtain ⟨tail, ht, cmp⟩ := peel xs hc
    refine ⟨.sumCmp op x y z, tail, ?_, ht, ?_⟩
    · simp only [resolvePlan, hx, hy, hz, Bind.bind, Except.bind]; rfl
    · rw [ca, cb, cc, cmp]; rfl
  case neg a =>
    obtain ⟨x, _, hx, ha, ca⟩ := emitPlan_correct same a h
    obtain ⟨tail, ht, last⟩ := peel xs ha
    refine ⟨.not x, tail, ?_, ht, ?_⟩
    · rw [resolvePlan, hx]; rfl
    · rw [ca, last]; rfl
  case either a b =>
    obtain ⟨x, _, hx, ha, ca⟩ := emitPlan_correct same a h
    obtain ⟨y, _, hy, hb, cb⟩ := emitPlan_correct same b ha
    obtain ⟨tail, ht, last⟩ := peel xs hb
    refine ⟨.or x y, tail, ?_, ht, ?_⟩
    · simp only [resolvePlan, hx, hy, Bind.bind, Except.bind]; rfl
    · rw [ca, cb, last]; rfl
  case block a rest =>
    obtain ⟨x, _, hx, ha, ca⟩ := emitPlan_correct same a h
    obtain ⟨es, tail, hs, ht, cs⟩ := conjuncts_correct same rest ha
    refine ⟨conjoin x es, tail, ?_, ht, ?_⟩
    · simp only [resolvePlan, hx, hs, Bind.bind, Except.bind]; rfl
    · rw [ca, cs]
  case casesOf s a rest =>
    -- The first guarded body supplies the initial accumulator. Later
    -- arms combine their results with it even when their test fails.
    obtain ⟨_, test, ct⟩ := scalar_correct xs h
    obtain ⟨x, _, hx, ha, ca⟩ := emitPlan_correct same a test
    obtain ⟨_, join, cj⟩ := peel xs ha
    obtain ⟨es, tail, hs, ht, cs⟩ := arms_correct same s 1 rest join
    refine ⟨select s x es, tail, ?_, ht, ?_⟩
    · simp only [resolvePlan, hx, hs, Bind.bind, Except.bind]; rfl
    · rw [ct, ca, cj]
      exact cs (.and (testAt s 0) x)
termination_by structural p

-- Conjunctions associate to the right. Keep the previous conjunct
-- live while compiling the rest, then consume its deferred AND.
private theorem conjuncts_correct (same : SameViews rows xs table) (ps : List Plan)
    {k : List Instr} {ops : List Leaf} (h : group rows (emitConjuncts ps k) = some ops) :
    ∃ es tail, resolveAll table ps = .ok es ∧ group rows k = some tail ∧
      ∀ first, emit first (ops.map (Leaf.resolve xs)) =
        emit (conjoin first es) (tail.map (Leaf.resolve xs)) := by
  cases ps with
  | nil => exact ⟨[], ops, rfl, h, fun _ => rfl⟩
  | cons p rest =>
    rw [emitConjuncts] at h
    obtain ⟨x, _, hx, ha, ca⟩ := emitPlan_correct same p h
    obtain ⟨es, _, hs, more, cs⟩ := conjuncts_correct same rest ha
    obtain ⟨tail, ht, last⟩ := peel xs more
    refine ⟨x :: es, tail, ?_, ht, fun first => ?_⟩
    · simp only [resolveAll, hx, hs, Bind.bind, Except.bind]; rfl
    · rw [ca, cs, last]; rfl
termination_by structural ps

-- A selector folds from the left. After each arm the current result
-- is ready for the next position, so the induction varies both the
-- starting index and the expression accumulated so far.
private theorem arms_correct (same : SameViews rows xs table) (s : Selector)
    (i : Nat) (ps : List Plan) {k : List Instr} {ops : List Leaf}
    (h : group rows (emitArms s i ps k) = some ops) :
    ∃ es tail, resolveAll table ps = .ok es ∧ group rows k = some tail ∧
      ∀ acc, emit acc (ops.map (Leaf.resolve xs)) =
        emit ((numberArms s i es).foldl (fun a arm => .or a (.and arm.1 arm.2)) acc)
          (tail.map (Leaf.resolve xs)) := by
  cases ps with
  | nil => exact ⟨[], ops, rfl, h, fun _ => rfl⟩
  | cons p rest =>
    rw [emitArms] at h
    obtain ⟨_, test, ct⟩ := scalar_correct xs h
    obtain ⟨x, _, hx, ha, ca⟩ := emitPlan_correct same p test
    obtain ⟨_, active, cand⟩ := peel xs ha
    obtain ⟨_, join, cor⟩ := peel xs active
    obtain ⟨es, tail, hs, ht, cs⟩ := arms_correct same s (i + 1) rest join
    refine ⟨x :: es, tail, ?_, ht, fun acc => ?_⟩
    · simp only [resolveAll, hx, hs, Bind.bind, Except.bind]; rfl
    · rw [ct, ca, cand, cor]
      exact cs (.or acc (.and (testAt s i) x))
termination_by structural ps
end

-- Width checks follow the decision. Each test consumes the current
-- flag with AND, just as Widths.protect extends the accumulated tree.
private theorem widths_correct (xs : Table) (checks : List (UInt8 × Nat))
    (h : group rows (checks.foldr (fun (i, n) rest =>
      scalar (Widths.guard i n) (.scalar .and :: rest)) []) = some ops) :
    ∀ e, emit e (ops.map (Leaf.resolve xs)) = emit (Widths.protect checks e) [] := by
  induction checks generalizing ops with
  | nil =>
    simp [group] at h
    subst ops
    exact fun _ => rfl
  | cons slot rest ih =>
    rw [List.foldr_cons] at h
    obtain ⟨_, test, code⟩ := scalar_correct xs h
    obtain ⟨_, join, last⟩ := peel xs test
    intro e
    rw [code, last]
    exact ih join (.and e (Widths.guard slot.1 slot.2))

-- Selector checks precede the decision. Adding a guard puts its test
-- before the current code, but its AND belongs just after the result.
-- Reserve one AND per test and leave the width checks beyond them.
private theorem guards_correct (xs : Table) (guards : List (Expr .flag))
    (h : group rows (guards.foldl (fun code test => scalar test code) k) = some ops) :
    ∃ mid, group rows k = some mid ∧ ∀ (e : Expr .flag) (suffix : List Op),
      mid.map (Leaf.resolve xs) = emit e (List.replicate guards.length .and ++ suffix) →
      ops.map (Leaf.resolve xs) = emit (guardPolicy guards e) suffix := by
  induction guards generalizing k with
  | nil => exact ⟨_, h, fun _ _ eq => eq⟩
  | cons test rest ih =>
    rw [List.foldl_cons] at h
    obtain ⟨_, start, finish⟩ := ih h
    obtain ⟨mid, body, code⟩ := scalar_correct xs start
    refine ⟨mid, body, fun e suffix eq => ?_⟩
    apply finish (.and test e) suffix
    rw [code, eq, List.length_cons, List.replicate_succ]
    rfl

/-- After resolving the byte leaves of a validated decision, the
instructions agree exactly with the scalar compilation of the guarded
reference expression. The rows can include views introduced by splits. -/
theorem lower_correct (entry : Checked) (same : SameViews rows xs table)
    (h : group rows (lower entry).code = some ops) :
    ∃ e, resolvePlan table entry.body = .ok e ∧
      ops.map (Leaf.resolve xs) =
        emit (Widths.protect entry.widths (guardPolicy entry.guards e)) [] := by
  unfold lower at h
  obtain ⟨_, body, guards⟩ := guards_correct xs entry.guards h
  obtain ⟨e, _, resolved, suffix, code⟩ := emitPlan_correct same entry.body body
  -- The repeated joins are themselves an embedded scalar fragment.
  have joins (n : Nat) (rest : List Instr) :
      List.replicate n (Instr.scalar .and) ++ rest =
      (List.replicate n Op.and).foldr (fun op k => .scalar op :: k) rest := by
    induction n <;> simp_all only [List.replicate_zero, List.nil_append, List.foldr_nil,
      List.replicate_succ, List.cons_append, List.foldr_cons]
  rw [joins] at suffix
  obtain ⟨_, endCode, joinCode⟩ := peel_many xs _ suffix
  refine ⟨e, resolved, ?_⟩
  rw [joinCode] at code
  exact (guards e _ code).trans (widths_correct xs _ endCode _)

end Shikaku.Bytes
