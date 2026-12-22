import Shikaku.Wire

/-!
# The first proof as an executable policy

Three loads and one test are enough to implement `validAt`. Specify the
bytes independently, so both the compiler and the interpreter have a
concrete target. This example needs neither the parser nor ShellGuard.
-/

set_option autoImplicit false

namespace Shikaku.Grant

def policy : Expr .flag := .within (.word 0) (.word 1) (.word 2)

def program : List UInt8 := [0x53, 0x48, 0x4b, 1, 2, 0, 2, 1, 2, 2, 12, 0]

theorem assembled : assemble policy = some program := by rfl

/-- The program uses only slots 0 through 2. These can have any values,
including a zero lifetime or a time before the claim. -/
theorem decision_iff (f : Facts) :
    execute f program 4 = some true ↔
      f.words 0 ≤ f.words 2 ∧ f.words 2 < f.words 0 + f.words 1 := by
  rw [bytecode_correct f policy program 4 assembled (by decide), Option.some.injEq]
  exact decide_eq_true_iff

end Shikaku.Grant
