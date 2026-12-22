import Shikaku.Parser
import Shikaku.Validation

set_option autoImplicit false

namespace Shikaku

/-- The parser returns a typed expression. Assembly also enforces the
machine limits, so the command line and tests share a single entry point. -/
def compileSource (text : String) : Except String (List UInt8) := do
  let policy ← parse text
  let some bytes := assemble policy
    | throw "program exceeds 32 stack slots or 1024 instructions"
  return bytes

/-- Successful compilation fixes a typed meaning and an exact budget.
This connects the public compiler entry point to the machine. It does
not prove that the parser implements the intended concrete grammar. -/
theorem compileSource_correct (text : String) (bytes : List UInt8)
    (built : compileSource text = .ok bytes) :
    ∃ p, parse text = .ok p ∧ validate bytes = true ∧
      ∀ (f : Facts) (budget : Nat), bytes.length ≤ 4 + 2 * budget →
        execute f bytes budget = some (p.eval f) := by
  unfold compileSource at built
  cases parsed : parse text with
  | error msg => simp [parsed, Bind.bind, Except.bind] at built
  | ok p =>
    cases assembled : assemble p with
    | none => simp [parsed, assembled, Bind.bind, Except.bind] at built
    | some code =>
      simp [parsed, assembled, Bind.bind, Except.bind, Pure.pure, Except.pure] at built
      subst bytes
      -- Recover the checked limits and the exact serialized bytes from
      -- assembly. No malformed source or rejected program reaches this case.
      have info : fits (compile p) = true ∧ code = serialize (compile p) := by
        simp only [assemble] at assembled
        split at assembled
        · exact ⟨by assumption, (Option.some.inj assembled).symm⟩
        · contradiction

      -- A representative run at the static limit witnesses validation.
      have enough : (compile p).length ≤ 1024 :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp info.1).1
      refine ⟨p, rfl, ?_, ?_⟩
      · unfold validate
        rw [bytecode_correct _ p code _ assembled enough]
        rfl
      -- Recover the minimum budget directly from the decoded byte count.
      · intro f budget size
        apply bytecode_correct f p code budget assembled
        have decoded : deserialize code = some (compile p) := by rw [info.2, roundtrip]
        rw [decoded_size code _ decoded] at size
        omega

end Shikaku
