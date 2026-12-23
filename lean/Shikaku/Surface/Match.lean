import Shikaku.Wire

/-!
# Why evaluating unselected arms does not change a decision

In the [caveat example](../../../docs/ENUMS.md), `ReadOnly` needs only a
read flag, but the VM also loads two timestamps for `ExpiresAt`. Which
timestamps should the host supply for a read restriction?

The frontend passes `lowerMatch` one pair of Boolean expressions per
arm: the test for its variant and the arm's answer. We prove that when
exactly one test holds, only its answer matters. This assumes complete
fact tables. An absent timestamp in the Rust VM still causes an error.
-/

set_option autoImplicit false

namespace Shikaku.Surface

/-- Pair a compiler-generated selector test with a checked arm body. -/
abbrev Guarded := Expr .flag × Expr .flag

/-- Each selector masks its own body with AND. Use the first masked
answer as the initial result, saving a literal and an OR. Folding left
emits an OR immediately after each subsequent arm. This leaves just one
accumulated answer on the stack, even for more than 32 arms. -/
def lowerMatch (first : Guarded) (rest : List Guarded) : Expr .flag :=
  rest.foldl (fun acc arm => .or acc (.and arm.1 arm.2)) (.and first.1 first.2)

/-- Starting from any accumulated answer, the fold grants if that
answer is true or some remaining active arm grants. -/
private theorem fold_eval (f : Facts) (acc : Expr .flag) (rest : List Guarded) :
    (rest.foldl (fun acc arm => Expr.or acc (.and arm.1 arm.2)) acc).eval f =
      (acc.eval f || (rest.filter (fun arm => arm.1.eval f)).any (fun arm => arm.2.eval f)) := by
  -- After one step the accumulated expression includes the head arm.
  -- Generalizing acc lets us use the same claim for the shorter suffix.
  induction rest generalizing acc with
  | nil => simp
  | cons arm rest ih =>
    -- A false test contributes nothing. A true test contributes the
    -- body, so reassociate OR to group it with the remaining answers.
    cases h : arm.1.eval f <;> simp [ih, Expr.eval, h, Bool.or_assoc]

/-- Filtering gives the list of active arms without examining their
bodies. Even when the tests overlap, the lowered result is true exactly
when some active arm answers true. -/
private theorem lowerMatch_eval (f : Facts) (first : Guarded) (rest : List Guarded) :
    (lowerMatch first rest).eval f =
      ((first :: rest).filter (fun arm => arm.1.eval f)).any (fun arm => arm.2.eval f) := by
  -- The initial answer is the first body if its test holds, or false
  -- if filtered out. In both cases the fold accounts for the suffix.
  cases h : first.1.eval f <;> simp [lowerMatch, fold_eval, Expr.eval, h]

/-- A recognized value selects exactly one arm. Filtering to a singleton
rules out both a missing case and two occurrences of an active arm. -/
theorem lowerMatch_selected (f : Facts) (first : Guarded) (rest : List Guarded)
    (chosen : Guarded)
    (active : (first :: rest).filter (fun arm => arm.1.eval f) = [chosen]) :
    (lowerMatch first rest).eval f = chosen.2.eval f := by
  -- Searching for a true answer in a singleton tests just its body.
  rw [lowerMatch_eval, active]
  simp

end Shikaku.Surface
