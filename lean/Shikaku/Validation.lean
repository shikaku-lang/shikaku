import Shikaku.Wire

/-!
# Validating arbitrary bytecode

A program received as bytes need not have come from the compiler. The
validator executes it with representative inputs. This is sound only if
changing the input values can change a decision but cannot change whether
execution succeeds. We prove that property without assuming a typed source.
-/

set_option autoImplicit false

namespace Shikaku

/-- Arbitrary values of the correct types. These do not stand in for
missing inputs during evaluation. -/
def representatives : Facts where
  flags _ := false
  words _ := 0
  ids _ := ⟨List.replicate 16 0, by simp⟩

/-- Keep the type and position of every slot, discarding its contents. -/
private def erase : Stack → Stack
  | [] => []
  | .flag _ :: s => .flag false :: erase s
  | .word _ :: s => .word 0 :: erase s
  | .ident _ :: s => .ident (representatives.ids 0) :: erase s

private theorem erase_twice (s : Stack) : erase (erase s) = erase s := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp [erase, ih]

/-- An instruction inspects at most three operands. Expose the next slot
only while matching the instruction still depends on it. This covers
underflow and ill-typed stacks as well as every successful transition. -/
private theorem step_erase (f g : Facts) (op : Op) (s : Stack) :
    (step f op s).map erase = (step g op (erase s)).map erase := by
  cases op <;> try simp only [step, Option.map_some, erase, erase_twice] <;> done
  all_goals
    cases s <;> try rfl
    rename_i a s
    cases a <;> try rfl
    all_goals try simp only [step, Option.map_some, erase, erase_twice] <;> done
  all_goals
    cases s <;> try rfl
    rename_i b s
    cases b <;> try rfl
    all_goals try simp only [step, Option.map_some, erase, erase_twice] <;> done
  all_goals
    cases s <;> try rfl
    rename_i c s
    cases c <;> simp [step, erase, erase_twice]

/-- Once the first step agrees on the stack shape, the induction
hypothesis applies to both remaining computations from that same shape. -/
private theorem run_erase (f g : Facts) (ops : List Op) (s : Stack) :
    (run f ops s).map erase = (run g ops (erase s)).map erase := by
  induction ops generalizing f g s with
  | nil => simp [run, erase_twice]
  | cons op ops ih =>
    have first := step_erase f g op s
    cases hf : step f op s <;> cases hg : step g op (erase s) <;>
      simp [hf, hg] at first
    · simp [run, hf, hg]
    · simp only [run, hf, hg, Option.bind_some]
      rename_i a b
      rw [ih f g a, first]
      exact (ih g g b).symm

/-- Validation includes a complete decode, the execution limits, and the
final single-Boolean check. Only the presence of the result matters. -/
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

/-- Each successful recursive decode removes two bytes and produces one
instruction. A trailing single byte cannot occur in a successful decode. -/
private theorem body_size (bytes : List UInt8) (ops : List Op)
    (h : decodeBody bytes = some ops) : bytes.length = 2 * ops.length := by
  match bytes with
  | [] => simp [decodeBody] at h; simp [h]
  | [_] => simp [decodeBody] at h
  | op :: arg :: rest =>
    cases first : Op.decode op arg <;> cases tail : decodeBody rest <;>
      simp [decodeBody, first, tail] at h
    rename_i _ remainder
    have ih := body_size rest remainder tail
    simp only [← h, List.length_cons]
    omega

/-- A decoded program occupies four header bytes and two bytes per
instruction. This converts the host's byte count into an exact budget. -/
theorem decoded_size (bytes : List UInt8) (ops : List Op)
    (h : deserialize bytes = some ops) : bytes.length = 4 + 2 * ops.length := by
  unfold deserialize at h
  split at h
  · rename_i body
    simp only [List.length_cons, body_size body ops h]
    omega
  · contradiction

/-- For every byte string, validation is necessary and sufficient for
successful execution on total inputs, given the exact instruction budget.
No well-formedness premise, source tree, or compiler is required. -/
theorem validation_iff (f : Facts) (bytes : List UInt8) (budget : Nat) :
    (execute f bytes budget).isSome = true ↔
      validate bytes = true ∧ bytes.length ≤ 4 + 2 * budget := by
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
    · rw [decoded_size bytes ops decoded]
      omega
  -- Conversely, the length bound pays for each instruction. Restore
  -- the real values using the same shape invariant in reverse.
  · rintro ⟨⟨ops, decoded, bounded, _, ok⟩, enough⟩
    refine ⟨ops, decoded, bounded, ?_, ?_⟩
    · rw [decoded_size bytes ops decoded] at enough
      omega
    · rw [run_erase f representatives ops []]
      exact ok

end Shikaku
