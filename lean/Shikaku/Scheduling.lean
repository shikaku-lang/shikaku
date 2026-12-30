import Shikaku.Preparation

/-!
# Can a scheduler change the answer?

To test `a < b`, we may load `b` first. We must still compare `a`
with `b` in that order. The [scheduling experiment](../../docs/EXTENSIONS.md#can-a-scheduler-change-the-answer)
has a second complication. Two users share the result of one comparison.

Fix a graph whose nodes implement the [scalar tree](Core.lean).
Let an external scheduler choose only a list of node IDs. We check the
order without any facts. For every accepted list, prove that running
the [VM operations](Compiler.lean) on the named operands gives
the source value. Then compare with the finite-table bytecode model.
-/

set_option autoImplicit false

namespace Shikaku.Scheduling

/-- A node can be a word, an identifier, or a flag. The labels describe
what the graph implements. The evaluator never consults them. -/
abbrev Term := (t : Ty) × Expr t

/-- A result has its VM tag, even when it is only an intermediate value. -/
def value (f : Facts) (x : Term) : Value := pack x.1 (x.2.eval f)

/-- Expose just the root instruction and the children in source order.
Two edges may name the same child. A schedule may never exchange them. -/
def view : {t : Ty} → Expr t → Op × List Term
  | _, .bool b => (.bool b, [])
  | _, .flag i => (.flag i, [])
  | _, .word i => (.word i, [])
  | _, .ident i => (.ident i, [])
  | _, .lit n => (.lit n, [])
  | _, .not a => (.not, [⟨_, a⟩])
  | _, .and a b => (.and, [⟨_, a⟩, ⟨_, b⟩])
  | _, .or a b => (.or, [⟨_, a⟩, ⟨_, b⟩])
  | _, .eqWord a b => (.eqWord, [⟨_, a⟩, ⟨_, b⟩])
  | _, .eqId a b => (.eqId, [⟨_, a⟩, ⟨_, b⟩])
  | _, .lt a b => (.lt, [⟨_, a⟩, ⟨_, b⟩])
  | _, .le a b => (.le, [⟨_, a⟩, ⟨_, b⟩])
  | _, .bits op a b => (.bits op, [⟨_, a⟩, ⟨_, b⟩])
  | _, .within a b c => (.within, [⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩])
  | _, .sumCmp op a b c => (.sumCmp op, [⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩])

/-- Stack order reverses source order regardless of which value arrived
first. For `within`, use the equivalence of the VM's age test and the
source's mathematical endpoint. -/
private theorem one_step (f : Facts) (x : Term) :
    step f (view x.2).1 ((view x.2).2.map (value f)).reverse = some [value f x] := by
  obtain ⟨t, e⟩ := x
  cases e <;> simp [view, value, pack, Expr.eval, step]
  rw [Bool.eq_iff_iff, validAt_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

/-- The graph fixes the instructions, operand positions, and output.
The functions are tables indexed by the IDs in `nodes`. -/
structure Graph where
  nodes : List Nat
  deps : Nat → List Nat
  op : Nat → Op
  output : Nat

/-- Check the graph against the tree one node at a time. Sharing is
permitted whenever both users expect the same subexpression. -/
structure Represents (g : Graph) {t : Ty} (e : Expr t) (label : Nat → Term) : Prop where
  root : label g.output = ⟨t, e⟩
  node : ∀ j ∈ g.nodes, (g.op j, (g.deps j).map label) = view (label j).2

/-- Read a proposed order from left to right. Only fresh, known nodes
with all inputs available can run. At the end require every node,
including the output. The list representation favors a short proof. -/
def Graph.check (g : Graph) (done : List Nat) : List Nat → Bool
  | [] => done.contains g.output && g.nodes.all done.contains
  | j :: js =>
    decide (j ∈ g.nodes ∧ j ∉ done) && (g.deps j).all done.contains &&
      g.check (j :: done) js

/-- A slot in this reference evaluator is indexed by node ID. Keeping
the whole history makes no claim about a physical slot assignment. -/
abbrev Store := Nat → Option Value

/-- Fetch the operands by ID in source order, then put the last one
on top. A missing operand or an ill-shaped result fails the step. -/
def Graph.compute (g : Graph) (f : Facts) (s : Store) (j : Nat) : Option Value := do
  let args ← (g.deps j).mapM s
  let [result] ← step f (g.op j) args.reverse | none
  return result

/-- Run one operation per list element. Only its own slot changes. -/
def evalScheduled (g : Graph) (f : Facts) (s : Store) : List Nat → Option Value
  | [] => s g.output
  | j :: js =>
    let r := g.compute f s j
    evalScheduled g f (fun i => if i = j then r else s i) js

/-- Fetching completed operands produces all their values, including
repeated uses of a single shared result. -/
private theorem fetch (s : Store) (v : Nat → Value) (ids : List Nat)
    (h : ∀ i ∈ ids, s i = some (v i)) :
    ids.mapM s = some (ids.map v) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp [List.mapM_cons, h i (by simp), ih (fun k hk => h k (by simp [hk]))]

/-- Every completed entry agrees with its label. A legal step needs
only those entries, so the invariant survives any choice of ready node. -/
private theorem suffix {g : Graph} {t : Ty} {e : Expr t} {label : Nat → Term}
    (rep : Represents g e label) (f : Facts) (js done : List Nat) (s : Store)
    (legal : g.check done js = true)
    (agree : ∀ i ∈ done, s i = some (value f (label i))) :
    evalScheduled g f s js = some (pack t (e.eval f)) := by
  induction js generalizing done s with
  | nil =>
    -- The output is complete. Its label recovers the original tree.
    simp only [Graph.check, Bool.and_eq_true, List.contains_iff_mem] at legal
    rw [evalScheduled, agree _ legal.1, rep.root]
    rfl
  | cons j js ih =>
    simp only [Graph.check, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.contains_iff_mem] at legal
    obtain ⟨⟨⟨member, _⟩, ready⟩, rest⟩ := legal
    -- Each read agrees by the invariant. The graph certificate fixes
    -- their positions and the instruction consuming them.
    have args := fetch s (value f ∘ label) (g.deps j)
      (fun i hi => agree i (ready i hi))
    rw [← List.map_map] at args
    have same := one_step f (label j)
    rw [← rep.node j member] at same
    have result : g.compute f s j = some (value f (label j)) := by
      simp [Graph.compute, args, same, -List.map_map]

    -- Only the just-computed node needs the new equality.
    rw [evalScheduled]
    apply ih _ _ rest
    intro i hi
    by_cases eq : i = j
    · simpa [eq] using result
    · simp [eq, agree i ((List.mem_cons.mp hi).resolve_left eq)]

/-- Any admitted order computes the source value on every assignment.
The proof quantifies over schedulers by accepting an arbitrary list. -/
theorem schedule_correct {g : Graph} {t : Ty} {e : Expr t} {label : Nat → Term}
    (rep : Represents g e label) (order : List Nat) (valid : g.check [] order = true)
    (f : Facts) :
    evalScheduled g f (fun _ => none) order = some (pack t (e.eval f)) :=
  suffix rep f order [] _ valid (by simp)

/-- The compiler supplies a known order. The optional producer may
return a better one, a malformed one, or nothing at all. Only a
successful check can replace the default. Cost is a separate question. -/
def Graph.choose (g : Graph) (fallback : List Nat) (proposal : Option (List Nat)) :
    List Nat :=
  match proposal with
  | none => fallback
  | some order => if g.check [] order then order else fallback

/-- Correctness needs no hypothesis about the optional producer. -/
theorem Graph.choose_valid (g : Graph) (fallback : List Nat)
    (valid : g.check [] fallback = true) (proposal : Option (List Nat)) :
    g.check [] (g.choose fallback proposal) = true := by
  cases proposal with
  | none => exact valid
  | some order => by_cases ok : g.check [] order = true <;> simp [choose, ok, valid]

/-- Compute the input contract from the graph itself. Even an unused
load would raise the required length if it reached a new slot. -/
def Graph.layout (g : Graph) : InputShape := requiredInputs (g.nodes.map g.op)

/-- Check the order and every required table before consulting the total model.
A missing input gives `none` even if the other conjunct is false. -/
def Graph.decision (g : Graph) (order : List Nat) (f : FiniteFacts) : Option Bool := do
  guard (g.check [] order && f.covers g.layout)
  let .flag answer ← evalScheduled g f.total (fun _ => none) order | none
  return answer

/-- Compare a scheduled graph with the ordinary scalar bytecode on
every finite input and at every instruction budget. Check the two
layouts separately from the graph labels. A spare load outside the
source tree could change the input contract without changing its value.

The instruction budget belongs to the original bytecode. Counting
live values in a graph does not measure its execution cost. -/
theorem schedule_finite {g : Graph} {p : Expr .flag} {label : Nat → Term}
    (rep : Represents g p label) (layout : g.layout = Shikaku.inputs p)
    (order : List Nat) (valid : g.check [] order = true)
    (f : FiniteFacts) (bytes : List UInt8) (built : assemble p = some bytes)
    (budget : Nat) :
    executeFinite f bytes budget =
      if (compile p).length ≤ budget then g.decision order f else none := by
  -- Successful assembly identifies the original instructions and
  -- establishes their static limits. Decode once for both cases.
  simp only [assemble] at built
  split at built
  · rename_i fitsCode
    cases built
    rw [executeFinite_eq _ _ _ _ (roundtrip (compile p))]
    -- When both preconditions hold, the two execution theorems give
    -- the same flag. If either fails, there is no decision.
    simp only [Graph.decision, valid, Bool.true_and, layout, Shikaku.inputs,
      schedule_correct rep order valid, pack]
    cases f.covers (requiredInputs (compile p)) <;>
      by_cases enough : (compile p).length ≤ budget <;>
      simp [execute, roundtrip, fitsCode, compile_correct, guard, enough] <;> rfl
  · contradiction

end Shikaku.Scheduling
