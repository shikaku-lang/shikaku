import Shikaku.Preparation

/-!
# Can equivalent revisions authorize a new effect during rollout?

A job needs two immutable facts. Let flag 0 mean a verified submitter
and flag 1 mean permission to use the destination. Both facts refer
to one exact job. An old worker checks the destination on release.
A new worker expects the submitter to have checked it on admission.

Each stage below is a real one-instruction Shikaku scalar program.
The queue and rollout are a proposed host model. This file checks
the Lean finite VM and a condition on the two stages. It makes no
claim about the Rust interpreter or concurrent queue implementation.
-/

set_option autoImplicit false
namespace RevisionBridge
open Shikaku

abbrev Policy := List UInt8

structure Revision where
  admit : Policy
  release : Policy

/-- Both stages get one step. The same argument works with different
fixed budgets by making the budget part of the stage. Only a successful
positive decision can authorize an effect. -/
def yes (p : Policy) (f : FiniteFacts) : Prop :=
  executeFinite f p 1 = some true

/-- The admission and release facts can differ. A host is responsible
for relating both to the same operation and sourcing their values. -/
def effect (a b : Revision) (before now : FiniteFacts) : Prop :=
  yes a.admit before ∧ yes b.release now

/-- A pending job crosses a revision boundary safely under the specified
history relation if every effect would also pass the new revision alone.
The relation may fix a request, impose freshness, or restrict the queue. -/
def safe (a b : Revision) (history : FiniteFacts → FiniteFacts → Prop) : Prop :=
  ∀ f g, history f g → effect a b f g → effect b b f g

/-- Only the admission obligation can be lost when a pending job crosses.
It suffices to recover it for jobs the new release rule would let through.
Necessity follows by projecting that same obligation from a full decision. -/
theorem bridge_iff (a b : Revision) (history : FiniteFacts → FiniteFacts → Prop) :
    safe a b history ↔
      ∀ f g, history f g → yes a.admit f → yes b.release g → yes b.admit f := by
  constructor
  · intro h f g related old final
    exact (h f g related ⟨old, final⟩).1
  · intro h f g related mixed
    exact ⟨h f g related mixed.1 mixed.2, mixed.2⟩

/-- Header SHK 01 followed by load-flag and the operand byte. -/
def flag (i : UInt8) : Policy := [83, 72, 75, 1, 1, i]

def old : Revision := ⟨flag 0, flag 1⟩
def next : Revision := ⟨flag 1, flag 0⟩
def facts (verified permitted : Bool) : FiniteFacts := { flags := [verified, permitted] }

/-- Even comparing every possible fixed snapshot cannot detect this
handoff error. Under either revision the same two tests must pass. -/
theorem same_decision (f : FiniteFacts) : effect old old f f ↔ effect next next f f :=
  and_comm

theorem allowed_control : effect old old (facts true true) (facts true true) :=
  ⟨rfl, rfl⟩

/-- Hold all inputs fixed. Across the update both stages check flag 0.
Neither revision in isolation would release this job. -/
theorem lost_check :
    let f := facts true false
    effect old next f f ∧ ¬effect old old f f ∧ ¬effect next next f f := by
  dsimp only
  have denied : ¬yes (flag 1) (facts true false) := by
    change ¬(some false : Option Bool) = some true
    simp
  exact ⟨⟨rfl, rfl⟩, fun h => denied h.2, fun h => denied h.1⟩

/-- Equality of the two snapshots is already too weak to save the rollout. -/
theorem unsafe_rollout : ¬safe old next Eq := by
  intro h
  exact lost_check.2.2 (h _ _ rfl lost_check.1)

/-- info: 'RevisionBridge.same_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_decision
/-- info: 'RevisionBridge.bridge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bridge_iff
/-- info: 'RevisionBridge.unsafe_rollout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unsafe_rollout
end RevisionBridge
