import Vm
import Shikaku.Preparation

/-!
# What can the Rust VM return from a completed stack?

Translate the production finalizer and its callees. A successful
execution of the finalizer can still return a Rust error. In particular,
denying a request is a normal Boolean answer, distinct from an error.
-/

set_option autoImplicit false

namespace VmProof

open Aeneas Aeneas.Std

/-- Finalization inspects the flag tag and, for a flag, its value.
The payloads of all other variants are immaterial. -/
def observe : vm.Value → Option Bool
  | .Flag b => some b
  | _ => none

/-- The live prefix has its newest value on the right. Lean stacks
have their newest value at the head. -/
def live (s : vm.Stack) : List (Option Bool) :=
  (s.slots.val.take s.len.val).reverse.map observe

/-- Keep the two Rust errors separate until comparison with the
finite semantics, which uses `none` for both. -/
def expected : List (Option Bool) → core.result.Result Bool vm.Error
  | [some b] => .Ok b
  | [none] => .Err .TypeMismatch
  | _ => .Err .InvalidResult

private theorem decrement : Usize.checked_sub 1#usize 1#usize = some 0#usize := by
  -- A successful subtraction gives a word whose natural value is zero.
  -- The underflow branch would require 1 < 1.
  have spec := Usize.checked_sub_bv_spec 1#usize 1#usize
  cases h : Usize.checked_sub 1#usize 1#usize with
  | none => simp [h] at spec
  | some i =>
    rw [h] at spec
    exact congrArg some ((UScalar.eq_equiv _ _).mpr (by simpa using spec.2.1))

/-- Every translated stack returns normally with the specified answer,
even if its length exceeds the available slots. -/
theorem finish (s : vm.Stack) :
    vm.finish s = Result.ok (expected (live s)) := by
  by_cases single : s.len = 1#usize
  · -- The one live slot must be slot zero. Every other slot can hold
    -- an arbitrary value, even another flag.
    have size : s.slots.val.length = 32 := by simp
    cases slots : s.slots.val with
    | nil => simp [slots] at size
    | cons v rest =>
      cases v <;>
        simp [vm.finish, single, vm.Stack.flag, vm.Stack.pop, decrement, lift,
          core.result.Result.Insts.CoreOpsTry.branch, core.slice.Slice.get,
          vm.core.option.OptionShared0T.copied, slots, live, observe, expected]
  · -- Taking too many slots still leaves 32 elements, never a singleton.
    have depth : s.len.val ≠ 1 := by simpa [UScalar.eq_equiv] using single
    have count : (live s).length ≠ 1 := by
      simp only [live, List.length_map, List.length_reverse, List.length_take]
      have size : s.slots.val.length = 32 := by simp
      omega
    have bad : expected (live s) = .Err .InvalidResult := by
      cases h : live s with
      | nil => rfl
      | cons v rest =>
        cases rest with
        | nil => simp [h] at count
        | cons => cases v <;> rfl
    simp [vm.finish, bad, single]

/-- info: 'VmProof.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VmProof.finish

/-- Agreement of the final stacks only needs the same observations.
This relation does not justify arithmetic or comparison on non-flags. -/
def observations (stack : Shikaku.Stack) : List (Option Bool) :=
  stack.map fun v => match v with
    | .flag b => some b
    | _ => none

def decision : core.result.Result Bool vm.Error → Option Bool
  | .Ok b => some b
  | .Err _ => none

/-- Given a completed Lean run and a corresponding Rust stack, the
translated Rust finalizer returns the decision of `executeFinite`.
No premise asserts that the Rust instruction loop produces this stack. -/
theorem agrees (f : Shikaku.FiniteFacts) (bytes : List UInt8) (budget : Nat)
    (ops : List Shikaku.Op) (stack : Shikaku.Stack) (s : vm.Stack)
    (decoded : Shikaku.deserialize bytes = some ops)
    (fits : Shikaku.fits ops = true) (enough : ops.length ≤ budget)
    (covered : f.covers (Shikaku.requiredInputs ops) = true)
    (ran : Shikaku.run f.total ops [] = some stack)
    (same : live s = observations stack) :
    ∃ r, vm.finish s = Result.ok r ∧
      decision r = Shikaku.executeFinite f bytes budget := by
  -- Reduce execution on sufficient finite inputs to the total run.
  refine ⟨_, finish s, ?_⟩
  rw [same, Shikaku.executeFinite_eq f bytes budget ops decoded, ite_eq_left covered]
  -- Compare the final pattern match, including malformed result stacks.
  cases stack with
  | nil => simp [Shikaku.execute, decoded, fits, enough, ran, guard, observations, decision, expected]
  | cons v rest =>
    cases rest <;> cases v <;>
      simp [Shikaku.execute, decoded, fits, enough, ran, guard, observations, decision, expected]

/-- info: 'VmProof.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VmProof.agrees

end VmProof
