import Shikaku.Wire

/-!
# Validating arbitrary bytecode

Why can a single run with made-up inputs validate a program for every
complete input? Take `(eq.id id:0 id:1)` in
[status.core.shk](../../examples/status.core.shk).
If both IDs are all zeros, equality yields `true`. If the IDs differ, it
yields `false`. Either way the [machine](Compiler.lean) consumes two
identifiers and leaves a flag. Substituting a word for the second load
would fail on both sets of facts.

We call the sequence of types on the stack its *shape*. `step_erase`
checks the example's reasoning for every opcode. `run_erase` extends
it to an instruction stream. `validation_iff` then accounts for decoding,
resource limits, and the final result. No typed source is assumed.

This works because every [v0.2 instruction](../../docs/GRAMMAR.md#bytecode)
is total on operands of its declared types and the instruction sequence
is fixed. A branch on a flag or an operation that could fail on zero
would require a new argument. The [Rust interpreter](../../rust/src/lib.rs)
also checks for missing inputs at evaluation time. Lean's `Facts` supplies
every index, so missing slots lie outside this proof.
-/

set_option autoImplicit false

namespace Shikaku

/-- Arbitrary values of the correct types. These do not stand in for
missing inputs during evaluation. -/
def representatives : Facts where
  flags _ := false
  words _ := 0
  ids _ := ⟨List.replicate 16 0, by simp⟩

/-- Preserve each type and position while replacing the value. A stack
containing one flag always becomes `[.flag false]`, even if the original
decision was `true`. Using a `Stack` again lets us run `step` unchanged. -/
private def erase : Stack → Stack
  | [] => []
  | .flag _ :: s => .flag false :: erase s
  | .word _ :: s => .word 0 :: erase s
  | .ident _ :: s => .ident (representatives.ids 0) :: erase s

/-- Erasing a second time changes nothing. This lets a proof erase the
new result of a step without worrying about the already erased tail. -/
private theorem erase_twice (s : Stack) : erase (erase s) = erase s := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp [erase, ih]

/-- Run one instruction in two worlds. On the left it sees facts `f`
and the original stack. On the right it sees arbitrary facts `g` and
only the stack shape. Like Rust's `Option::map`, `map erase` preserves
`none`. Equality thus says that both fail or both produce the same shape. -/
private theorem step_erase (f g : Facts) (op : Op) (s : Stack) :
    (step f op s).map erase = (step g op (erase s)).map erase := by
  -- Split by opcode. Loads and literals succeed without inspecting s,
  -- and erasing their results forgets any difference between f and g.
  cases op <;> try simp only [step, Option.map_some, erase, erase_twice] <;> done

  -- For remaining goals, expose the top slot. An empty stack or a
  -- mismatched type can already force failure on both sides. Negation
  -- needs only this one operand, so its successful case also ends here.
  all_goals
    cases s <;> try rfl
    rename_i a s
    cases a <;> try rfl
    all_goals try simp only [step, Option.map_some, erase, erase_twice] <;> done

  -- Two operands settle the comparisons and binary Boolean operations.
  all_goals
    cases s <;> try rfl
    rename_i b s
    cases b <;> try rfl
    all_goals try simp only [step, Option.map_some, erase, erase_twice] <;> done

  -- Windows and sum comparisons need a third word. No opcode looks deeper.
  all_goals
    cases s <;> try rfl
    rename_i c s
    cases c <;> simp [step, erase, erase_twice]

/-- Once the first step agrees on the stack shape, the induction
hypothesis applies to both remaining computations from that same shape. -/
private theorem run_erase (f g : Facts) (ops : List Op) (s : Stack) :
    (run f ops s).map erase = (run g ops (erase s)).map erase := by
  -- The next instruction starts from a new stack. Quantify the induction
  -- hypothesis over that stack and both fact tables so we can change
  -- either side independently when reasoning about the suffix.
  induction ops generalizing f g s with
  | nil => simp [run, erase_twice]
  | cons op ops ih =>
    -- The first step rules out both mixed cases (success on just one
    -- side). If both fail, neither run can reach the suffix.
    have first := step_erase f g op s
    cases hf : step f op s <;> cases hg : step g op (erase s) <;>
      simp [hf, hg] at first
    · simp [run, hf, hg]

    -- Otherwise the new stacks a and b satisfy erase a = erase b.
    -- Reduce the run from a to one on g and erase a. Rewrite that
    -- shape with first, then use the hypothesis backward to recover
    -- the run from b on g. The actual payloads never need to agree.
    · simp only [run, hf, hg, Option.bind_some]
      rename_i a b
      rw [ih f g a, first]
      exact (ih g g b).symm

/-- Run with the full 1,024-instruction allowance. [`execute`](Wire.lean)
checks the encoding, limits, and final stack. Both `some false` and
`some true` pass. Validation alone gives no authorization decision. -/
def validate (bytes : List UInt8) : Bool :=
  (execute representatives bytes 1024).isSome

/-- Erasure forgets the decision but still distinguishes a single flag
from an empty stack, extra values, and a result of the wrong type. -/
private theorem final_shape (s : Stack) :
    (erase s = [.flag false]) ↔ ∃ b, s = [.flag b] := by
  cases s with
  | nil => simp [erase]
  | cons a s =>
    cases a <;> cases s <;> simp [erase]
    rename_i b rest
    cases b <;> simp [erase]

/-- Separate all structural conditions from the value of the result,
so the last condition can be transported between any two fact tables. -/
private theorem succeeds_iff (f : Facts) (bytes : List UInt8) (n : Nat) :
    (execute f bytes n).isSome = true ↔
    ∃ ops, deserialize bytes = some ops ∧ fits ops = true ∧ ops.length ≤ n ∧
      (run f ops []).map erase = some [.flag false] := by
  -- Isolate the only expression that mentions f. Decoding, limits, and
  -- the caller's budget all depend only on the program and n. The run
  -- must end with exactly one flag, captured by final_shape after erasure.
  cases decode : deserialize bytes with
  | none => simp [execute, decode]
  | some ops =>
    cases r : run f ops [] with
    | none => simp [execute, decode, r, guard]
    | some s =>
      simp [execute, decode, guard, r, final_shape]
      split
      · rename_i h
        cases s with
        | nil => simp
        | cons a s => cases a <;> cases s <;> simp [h]
      · rename_i h
        simp [failure]
        exact fun bounded enough => False.elim (h ⟨bounded, enough⟩)

/-- One step removes either two or ten bytes for one instruction.
A missing operand, short payload, or invalid selector cannot contribute
to a successful decode. -/
private theorem body_size (bytes : List UInt8) (ops : List Op)
    (h : decodeBody bytes = some ops) :
    2 * ops.length ≤ bytes.length ∧ bytes.length ≤ 10 * ops.length := by
  match bytes with
  | [] => simp [decodeBody] at h; simp [h]
  | [_] => simp [decodeBody] at h
  | op :: arg :: rest =>
    -- With an unknown suffix, expose the defining equation directly.
    -- The generated rewrite rules specialize on the suffix shape.
    unfold decodeBody at h
    split at h
    · -- The literal and its payload together cost one instruction.
      split at h
      · rename_i a b c d e f g i tail
        dsimp only at h
        split at h
        · cases eq : decodeBody tail <;> simp [eq] at h
          rename_i remainder
          have ih := body_size tail remainder eq
          simp only [← h, List.length_cons]
          omega
        · contradiction
      · contradiction
    · -- Every other instruction uses only the initial pair.
      cases first : Op.decode op arg <;> cases tail : decodeBody rest <;>
        simp [first, tail] at h
      rename_i _ remainder
      have ih := body_size rest remainder tail
      simp only [← h, List.length_cons]
      omega

/-- Byte length bounds storage but no longer determines the budget. -/
theorem decoded_size (bytes : List UInt8) (ops : List Op)
    (h : deserialize bytes = some ops) :
    4 + 2 * ops.length ≤ bytes.length ∧ bytes.length ≤ 4 + 10 * ops.length := by
  unfold deserialize at h
  split at h
  · rename_i body
    have bounds := body_size body ops h
    simp only [List.length_cons]
    omega
  · contradiction

/-- Count whole instructions. A malformed stream still fails validation,
independently of the default count used here. -/
def instructionCount (bytes : List UInt8) : Nat :=
  ((deserialize bytes).map List.length).getD 0

/-- Execution on total facts returns a decision exactly when the program
validates and the budget pays for every decoded instruction. For example,
a load, a wide constant, and a comparison need three instructions even
though the file occupies 18 bytes. See the
[budget rules](../../docs/GRAMMAR.md#validation-and-budget). -/
theorem validation_iff (f : Facts) (bytes : List UInt8) (budget : Nat) :
    (execute f bytes budget).isSome = true ↔
      validate bytes = true ∧ instructionCount bytes ≤ budget := by
  unfold validate
  rw [succeeds_iff, succeeds_iff]

  -- Success transfers to representative inputs. The static limit
  -- supplies their full budget even if this call had more than 1024.
  constructor
  · rintro ⟨ops, decoded, bounded, enough, ok⟩
    have limit := (Bool.and_eq_true_iff.mp bounded).1
    refine ⟨⟨ops, decoded, bounded, of_decide_eq_true limit, ?_⟩, ?_⟩
    · rw [run_erase f representatives ops []] at ok
      exact ok
    · simpa [instructionCount, decoded] using enough

  -- Conversely, the count bound pays for each instruction. Restore
  -- the real values using the same shape invariant in reverse.
  · rintro ⟨⟨ops, decoded, bounded, _, ok⟩, enough⟩
    refine ⟨ops, decoded, bounded, ?_, ?_⟩
    · simpa [instructionCount, decoded] using enough
    · rw [run_erase f representatives ops []]
      exact ok

end Shikaku
