import Shikaku.Wire

/-!
# The first proof as an executable policy

Follow [grant.shk](../../examples/grant.shk) from a typed expression to a
12-byte program. If the three words are 10, 30, and 39, the VM pushes
them in that order. With 39 on top it computes an age of 29 ticks and
accepts. Change just the last word to 40 and the age reaches the lifetime.

[Time.lean](Time.lean) proves the age test. Here we check the loads, their
order, the encoding, and the result for all inputs. This proof starts at
the typed tree. See [the evidence for each layer](../../docs/DESIGN.md#which-parts-are-checked)
for the separate text and Rust checks.

Now leave the lifetime blank. Given a cap of 32 ticks, what is the
shortest grant that covers tick 39? See the [search experiment](../../docs/WITNESSES.md#can-sat-find-a-program)
that suggested the formula checked below.
-/

set_option autoImplicit false

namespace Shikaku.Grant

/-- `word:0` is the claim tick, `word:1` the lifetime in ticks, and
`word:2` the current tick. The host supplies all three in the same unit. -/
def policy : Expr .flag := .within (.word 0) (.word 1) (.word 2)

/-- Handwritten [v0.2 bytecode](../../docs/GRAMMAR.md#bytecode). After
the four header bytes come three pairs of opcode 2 and a slot number,
then opcode 12 (`within`) with its required zero operand. -/
def program : List UInt8 := [0x53, 0x48, 0x4b, 1, 2, 0, 2, 1, 2, 2, 12, 0]

/-- `rfl` works because reducing `assemble policy` gives precisely
`some program`. The literal above fixes the expected bytes independently. -/
theorem assembled : assemble policy = some program := by rfl

/-- The program uses only slots 0 through 2. These can have any values,
including a zero lifetime or a time before the claim. -/
theorem decision_iff (f : Facts) :
    execute f program 4 = some true ↔
      f.words 0 ≤ f.words 2 ∧ f.words 2 < f.words 0 + f.words 1 := by
  -- With assembly established and four instructions available (by decide),
  -- replace execution by source evaluation and remove the two some tags.
  rw [bytecode_correct f policy program 4 assembled (by decide), Option.some.injEq]

  -- The Boolean returned by within is true exactly when the proposition
  -- it decides holds. Unfolding the three loads gives the interval above.
  exact decide_eq_true_iff

/-- Choose the least lifetime in ticks that covers `now` without exceeding
the issuer's `cap`. This Lean function runs outside the VM. -/
def shortest (start now cap : Nat) : Option Nat :=
  -- Nothing covers a tick before the start. Otherwise the lifetime
  -- must strictly exceed the age because the endpoint is exclusive.
  -- Check the cap first so that even the increment fits under it.
  if start ≤ now ∧ now - start < cap then some (now - start + 1) else none

/-- Characterize every choice using the original grant predicate. If the
builder succeeds, intersect the lower bound it returns with the cap.
The interval includes its lower endpoint, so that choice is minimal. -/
theorem shortest_spec (start now cap : Nat) :
    match shortest start now cap with
    | none => ¬ ∃ w, validAt start w now = true ∧ w ≤ cap
    | some lo => lo ≤ cap ∧ ∀ w, validAt start w now = true ↔ lo ≤ w := by
  by_cases fits : start ≤ now ∧ now - start < cap
  · -- The age is strictly below the cap. Adding one gives a feasible
    -- lower bound, and moving the start to the other side recovers it.
    simp only [shortest, ite_eq_left fits]
    refine ⟨by omega, ?_⟩
    intro w
    rw [validAt_iff]
    omega
  · -- Any feasible witness would put the current tick at or after the
    -- start and force the age below the cap, contradicting the guard.
    simp only [shortest, ite_eq_right fits]
    rintro ⟨w, h, le⟩
    rw [validAt_iff] at h
    omega

#guard shortest 10 39 32 == some 30
#guard shortest 10 42 32 == none
#guard shortest 10 9 32 == none
#guard shortest 0 (2^64 - 1) (2^64 - 1) == none

end Shikaku.Grant
