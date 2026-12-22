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
-/

set_option autoImplicit false

namespace Shikaku.Grant

/-- `word:0` is the claim tick, `word:1` the lifetime in ticks, and
`word:2` the current tick. The host supplies all three in the same unit. -/
def policy : Expr .flag := .within (.word 0) (.word 1) (.word 2)

/-- Handwritten [v0.1 bytecode](../../docs/GRAMMAR.md#bytecode). After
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

end Shikaku.Grant
