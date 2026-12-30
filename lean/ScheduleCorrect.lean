import Schedule
import Shikaku.Scheduling

/-!
# Can we leave the optimizer out?

Give the eight nodes from [the peak proof](Schedule.lean) actual
operations. Load four words. Compare each pair with `<`. With `p` and
`q` the two comparisons, compute `r = p || q`, then `s = p && r`.
The source repeats `p`. The graph computes it once.

The [schedule proof](Shikaku/Scheduling.lean) works for every checked
order. Here we connect it to the actual SAT witness and the original
bytecode. See [the walkthrough](../docs/EXTENSIONS.md#can-a-scheduler-change-the-answer).
-/

set_option autoImplicit false

namespace Schedule.Example

open Shikaku Shikaku.Scheduling

def p : Expr .flag := .lt (.word 0) (.word 1)
def q : Expr .flag := .lt (.word 2) (.word 3)
def r : Expr .flag := .or p q
def policy : Expr .flag := .and p r

/-- Keep exactly the edges and the output used to prove the minimum.
The instruction table is fixed before the scheduler gets to choose. -/
def graph : Graph where
  nodes := nodes
  deps := Schedule.inputs
  output := output
  op
    | 0 => .word 0
    | 1 => .word 1
    | 2 => .word 2
    | 3 => .word 3
    | 4 | 5 => .lt
    | 6 => .or
    | _ => .and

/-- Only labels for the eight listed IDs matter. In particular, the
edges from both `r` and `s` to node 4 recover the same subtree `p`. -/
def label : Nat → Term
  | 0 => ⟨_, .word 0⟩
  | 1 => ⟨_, .word 1⟩
  | 2 => ⟨_, .word 2⟩
  | 3 => ⟨_, .word 3⟩
  | 4 => ⟨_, p⟩
  | 5 => ⟨_, q⟩
  | 6 => ⟨_, r⟩
  | _ => ⟨_, policy⟩

theorem represents : Represents graph policy label where
  root := rfl
  node := by
    intro j hj
    simp only [graph, nodes, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h | h | h | h | h | h | h | h <;> subst j <;> rfl

#guard (compile policy).length == 11

/-- The graph and the eleven-instruction tree each require four words.
No fact is needed to check this equality. -/
theorem layout : graph.layout = Shikaku.inputs policy := rfl

/-- The actual SAT order loads both pairs backwards. Combine the
existing peak measurement with a new check of every operand. -/
theorem candidate_correct (f : Facts) :
    measure 0 candidate = some 3 ∧
    evalScheduled graph f (fun _ => none) candidate = some (.flag (policy.eval f)) :=
  ⟨candidate_peak, schedule_correct represents candidate rfl f⟩

/-- No solver, a broken solver, and a successful solver all preserve
the bytecode decision. The fallback needs four slots, so this statement
makes no three-slot promise about arbitrary proposals. -/
theorem optional_correct (proposal : Option (List Nat)) (f : FiniteFacts) (budget : Nat) :
    executeFinite f (serialize (compile policy)) budget =
      if (compile policy).length ≤ budget then
        graph.decision (graph.choose nodes proposal) f
      else none :=
  schedule_finite represents layout _ (graph.choose_valid nodes rfl proposal) f _ rfl budget

/-- If the host promises a peak limit, check the selected order even
when it came from the compiler. Failure declines to supply a schedule.
It says nothing about whether another order could fit. -/
def admit (slots : Nat) (proposal : Option (List Nat)) : Option (List Nat) :=
  let order := graph.choose nodes proposal
  match measure 0 order with
  | some peak => if peak ≤ slots then some order else none
  | none => none

/-- Acceptance now establishes both promises. The bound follows from
measuring this order. Correctness follows from the graph and its labels. -/
theorem admit_sound (slots : Nat) (proposal : Option (List Nat)) (order : List Nat)
    (accepted : admit slots proposal = some order) (f : Facts) :
    Fits slots 0 order ∧
    evalScheduled graph f (fun _ => none) order = some (.flag (policy.eval f)) := by
  simp only [admit] at accepted
  split at accepted
  · rename_i peak measured
    split at accepted
    · rename_i fits
      cases accepted
      exact ⟨⟨peak, measured, fits⟩,
        schedule_correct represents _ (graph.choose_valid nodes rfl proposal) f⟩
    · contradiction
  · contradiction

-- At three slots, neither a missing suggestion nor an explicit
-- request for source order can justify falling back to four slots.
#guard admit 4 none == some nodes
#guard admit 3 none == none
#guard admit 3 (some nodes) == none
#guard admit 3 (some candidate) == some candidate
#guard admit 2 (some candidate) == none

-- No producer, a premature read, an omitted node, a repeated node,
-- and an unknown ID all keep the original order.
#guard graph.choose nodes none == nodes
#guard graph.choose nodes (some [4, 0, 1, 2, 3, 5, 6, 7]) == nodes
#guard graph.choose nodes (some [0, 1, 2, 3, 4, 5, 6]) == nodes
#guard graph.choose nodes (some (nodes ++ [0])) == nodes
#guard graph.choose nodes (some (nodes ++ [8])) == nodes
#guard graph.choose nodes (some candidate) == candidate

-- Operand positions survive reordering. Algebraically `p && (p || q)`
-- reduces to `p`, but dropping `q` would hide the two missing inputs.
#guard graph.decision candidate { words := [12, 20, 7, 3] } == some true
#guard graph.decision candidate { words := [20, 12, 7, 3] } == some false
#guard graph.decision candidate { words := [20, 12] } == none

/-- Why check the layout separately? Add one disconnected load of
word 8. Every node still implements its label and the output has
exactly the same meaning on total facts. -/
private def extra : Graph :=
  { graph with
    nodes := 8 :: nodes
    op := fun j => if j = 8 then .word 8 else graph.op j }

private def extraLabel (j : Nat) : Term :=
  if j = 8 then ⟨_, .word 8⟩ else label j

theorem extra_represents : Represents extra policy extraLabel where
  root := rfl
  node := by
    intro j hj
    simp only [extra, nodes, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h | h | h | h | h | h | h | h | h <;> subst j <;> rfl

-- A legal order on this graph demands nine words. The four-word
-- request that passed above would fail before reaching the comparison.
#guard extra.check [] (8 :: candidate)
#guard extra.layout.words == 9
#guard extra.decision (8 :: candidate) { words := [12, 20, 7, 3] } == none

end Schedule.Example
