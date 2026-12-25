import Shikaku.Wire

/-!
# Specializing the VM at a fixed instruction stream

Suppose we know the [status policy](../../examples/status.shk) today but
will see a different request on each call tomorrow. How much of the VM
can we run now? We can decode the instructions, check the budget, and
perform every push and pop. Only the calculation on the facts remains.
This is called *partial evaluation*. The tree we keep is the *residual*
expression.

Take the upper bound in `request.valid_from <= facts.unix < request.valid_until`.
The `entry` block puts the clock in word 4 and the expiry in word 5.
The first load leaves an expression for `words[4]` on the stack. The next
puts `words[5]` on top. When `lt` pops both, we can write `words[4] < words[5]`
even though we cannot yet say whether it is true.

Compare `residualStep` with [the ordinary VM step](Compiler.lean), then
follow that comparison to `v11` in the [generated Rust](../../rust/tests/fixtures/status.rs).
The [design guide](../../docs/DESIGN.md#specializing-a-fixed-program)
shows how to reproduce the file.
-/

set_option autoImplicit false

namespace Shikaku

/-- Like a Rust enum, a slot lets different kinds of operands share one
stack. Matching the `word` variant gives us an `Expr .word`, exactly the
type required to build a comparison. -/
private inductive Slot where
  | flag (e : Expr .flag)
  | word (e : Expr .word)
  | ident (e : Expr .ident)

/-- Supply the missing facts to one pending calculation. Applying this
to each slot lets us compare the two machines after any instruction. -/
private def Slot.eval (f : Facts) : Slot → Value
  | .flag e => .flag (e.eval f)
  | .word e => .word (e.eval f)
  | .ident e => .ident (e.eval f)

/-- Keep facts as variables. Pop the rightmost operand first, just like
`step`, but build a node instead of executing its operation. -/
private def residualStep : Op → List Slot → Option (List Slot)
  -- In `.word (.word i)` the outer tag tells the stack what kind of
  -- value to expect. The inner node records how to fetch it later.
  | .bool b, s => some (.flag (.bool b) :: s)
  | .flag i, s => some (.flag (.flag i) :: s)
  | .word i, s => some (.word (.word i) :: s)
  | .ident i, s => some (.ident (.ident i) :: s)
  | .lit n, s => some (.word (.lit n) :: s)

  -- The head of the list is the top of the stack. For `lt`, matching
  -- `b` before `a` and building `.lt a b` restores the source order.
  | .not, .flag a :: s => some (.flag (.not a) :: s)
  | .and, .flag b :: .flag a :: s => some (.flag (.and a b) :: s)
  | .or, .flag b :: .flag a :: s => some (.flag (.or a b) :: s)
  | .eqWord, .word b :: .word a :: s => some (.flag (.eqWord a b) :: s)
  | .eqId, .ident b :: .ident a :: s => some (.flag (.eqId a b) :: s)
  | .lt, .word b :: .word a :: s => some (.flag (.lt a b) :: s)
  | .le, .word b :: .word a :: s => some (.flag (.le a b) :: s)
  | .bits op, .word b :: .word a :: s => some (.flag (.bits op a b) :: s)
  | .within, .word c :: .word b :: .word a :: s => some (.flag (.within a b c) :: s)
  | .sumCmp op, .word c :: .word b :: .word a :: s => some (.flag (.sumCmp op a b c) :: s)

  -- Too few operands and wrong operand types both fail before we ever
  -- ask for facts. No choice of input could repair either error.
  | _, _ => none

/-- Does it matter when we supply the facts? On the left, step first
and evaluate every resulting slot. On the right, evaluate the current
slots and take a concrete step. The outer `Option.map` leaves failure
alone, so the equality also says that both paths fail together. -/
private theorem step_correct (f : Facts) (op : Op) (s : List Slot) :
    (residualStep op s).map (List.map (Slot.eval f)) = step f op (s.map (Slot.eval f)) := by
  -- The VM checks age in ticks. The tree compares against an exact
  -- endpoint. For start a, lifetime b, and current tick c, [Time.lean](Time.lean)
  -- proves the two tests agree. Express that fact as equality of Booleans.
  have age (a b c : Nat) : validAt a b c = decide (a ≤ c ∧ c < a + b) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, validAt_iff]

  -- Split by opcode. `try rfl` closes cases where both sides already
  -- compute the same answer, such as pushing a fresh word.
  cases op <;> try rfl

  -- Each pair of lines exposes one more operand and its tag. A missing
  -- or mismatched operand reduces both sides to `none`. Windows and
  -- sums reach the third word. Only windows need the age lemma.
  all_goals cases s <;> try rfl
  all_goals rename_i a s; cases a <;> try rfl
  all_goals cases s <;> try rfl
  all_goals rename_i b s; cases b <;> try rfl
  all_goals cases s <;> try rfl
  all_goals rename_i c s; cases c <;> simp [residualStep, step, Slot.eval, Expr.eval, age]

/-- Process the remaining instructions with the symbolic stack so far.
`bind` works like Rust's `Option::and_then`. Continue only on a successful
step, and accept a single flag expression at the end. -/
private def residual : List Op → List Slot → Option (Expr .flag)
  | [], [.flag p] => some p
  | [], _ => none
  | op :: ops, s => (residualStep op s).bind (residual ops)

/-- The VM accepts exactly one Boolean. Preserve this condition even
on bytecode that did not come from the Shikaku compiler. -/
private def result : Stack → Option Bool
  | [.flag b] => some b
  | _ => none

/-- Lift the one-step result to an entire remaining program. We need the
claim for every starting stack, since the first step changes that stack. -/
private theorem residual_correct (f : Facts) (ops : List Op) (s : List Slot) :
    (residual ops s).map (fun p => p.eval f) =
      (run f ops (s.map (Slot.eval f))).bind result := by
  induction ops generalizing s with
  | nil =>
    -- With no code left, inspect enough of the stack to distinguish
    -- a single flag from an empty stack, wrong tag, or extra operands.
    cases s with
    | nil => rfl
    | cons a s => cases a <;> cases s <;> rfl
  | cons op ops ih =>
    -- Rewrite the first concrete step as a symbolic step followed by
    -- evaluation. Failure ends both runs. On success `ih` applies to
    -- the shorter program with the new symbolic stack `next`.
    rw [residual, run, ← step_correct]
    cases residualStep op s with
    | none => rfl
    | some next => exact ih next

/-- Fix the bytecode and budget now, leaving the input tables unknown. -/
def specialize (bytes : List UInt8) (budget : Nat) : Option (Expr .flag) := do
  let ops ← deserialize bytes
  guard (fits ops && decide (ops.length ≤ budget))
  residual ops []

/-- For every byte string, budget, and total input, specialization
preserves the decision, including rejection as distinct from false.
The result concerns the typed tree. [Printing Rust](Rust.lean) is a
separate step with its own [checks](../../docs/AUDIT.md#check-the-generated-rust). -/
theorem specialize_correct (bytes : List UInt8) (budget : Nat) (f : Facts) :
    (specialize bytes budget).map (fun p => p.eval f) = execute f bytes budget := by
  -- Both paths start with the same decoder, even for bytes that never
  -- passed through our compiler. A decoding error settles the first case.
  cases h : deserialize bytes with
  | none => simp [specialize, execute, h]
  | some ops =>
    -- Start both machines with an empty stack. If the limits pass,
    -- `eq` leaves just the two spellings of the final stack check,
    -- `result` here and a pattern match in `execute`.
    have eq := residual_correct f ops []
    simp only [List.map_nil] at eq
    by_cases ok : fits ops = true ∧ ops.length ≤ budget
    · simp [specialize, execute, h, guard, ok.1, ok.2, eq]
      cases run f ops [] with
      | none => rfl
      | some s =>
        cases s with
        | nil => rfl
        | cons a s => cases a <;> cases s <;> rfl

    -- Otherwise both guards stop before the first instruction.
    · simp [specialize, execute, h, guard, ok]
      rfl

end Shikaku
