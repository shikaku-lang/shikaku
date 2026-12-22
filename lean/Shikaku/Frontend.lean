import Shikaku.Parser
import Shikaku.Validation

/-!
# What does successful compilation guarantee?

Follow `require q.job == g.job;` from [status.shk](../../examples/status.shk).
[`Surface.parse`](Surface.lean) produces a subtree for two identifier loads
and equality. The [compiler](Compiler.lean) emits the loads before the
comparison. [Assembly](Wire.lean) writes `03 00 03 01 09 00` in hex for
those three instructions. The names `q`, `g`, and `JobId` are gone.

`compileSource_correct` ties the resulting bytes back to the tree returned
by [`parse`](Parser.lean). The
[evidence table](../../docs/DESIGN.md#which-parts-are-checked) separates
that guarantee from tests of the two source files, proofs about the
intended status policy, and checks of the Rust interpreter.
-/

set_option autoImplicit false

namespace Shikaku

/-- Compile either syntax to v0.1 bytecode. Read `Except String (List UInt8)`
like Rust's `Result<Vec<u8>, String>` with a linked list for the bytes.
`←` propagates a parser error. If a typed tree exceeds the machine
limits, translate the assembler's `none` into a diagnostic here. -/
def compileSource (text : String) : Except String (List UInt8) := do
  let policy ← parse text
  let some bytes := assemble policy
    | throw "program exceeds 32 stack slots or 1024 instructions"
  return bytes

/-- Suppose compilation returns `bytes`. The parser must have returned
a typed tree `p` and the bytes must pass [validation](Validation.lean).
For **every** total fact table `f` and sufficient instruction budget,
the Lean VM returns the value of that same tree.

For example, the 72 bytes of the status program consist of a 4-byte
header and 34 pairs. A budget of 34 meets the bound exactly. This
theorem takes the parser's output as its specification. Whether `q.job`
should have meant `id:0` is a separate question about the source and
the host's [slot assignments](../../docs/DESIGN.md#shellguard-bindings). -/
theorem compileSource_correct (text : String) (bytes : List UInt8)
    (built : compileSource text = .ok bytes) :
    ∃ p, parse text = .ok p ∧ validate bytes = true ∧
      ∀ (f : Facts) (budget : Nat), bytes.length ≤ 4 + 2 * budget →
        execute f bytes budget = some (p.eval f) := by
  -- Work backward from the successful result. Keep equations named
  -- parsed and assembled as we split the two possible failure points.
  -- An error or none contradicts built, leaving one tree p and its code.
  unfold compileSource at built
  cases parsed : parse text with
  | error msg => simp [parsed, Bind.bind, Except.bind] at built
  | ok p =>
    cases assembled : assemble p with
    | none => simp [parsed, assembled, Bind.bind, Except.bind] at built
    | some code =>
      simp [parsed, assembled, Bind.bind, Except.bind, Pure.pure, Except.pure] at built
      subst bytes

      -- Invert the assembler's conditional. Its successful branch gives
      -- the resource check (info.1) and a precise description of the
      -- returned bytes (info.2). We will use these separately below.
      have info : fits (compile p) = true ∧ code = serialize (compile p) := by
        simp only [assemble] at assembled
        split at assembled
        · exact ⟨by assumption, (Option.some.inj assembled).symm⟩
        · contradiction

      -- Choose p as the witness for the whole theorem. The first part
      -- follows from the parse branch itself. For validation, fits gives
      -- a cost at most 1,024. A run on representative facts at that budget
      -- therefore yields some Boolean, which is all validate asks for.
      have enough : (compile p).length ≤ 1024 :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp info.1).1
      refine ⟨p, rfl, ?_, ?_⟩
      · unfold validate
        rw [bytecode_correct _ p code _ assembled enough]
        rfl

      -- For the caller's facts, bytecode_correct needs the instruction
      -- count N to fit budget B. Decoding recovers compile p, so
      -- decoded_size rewrites the size hypothesis to 4 + 2*N ≤ 4 + 2*B.
      -- The arithmetic tactic omega cancels the header and factor of two.
      · intro f budget size
        apply bytecode_correct f p code budget assembled
        have decoded : deserialize code = some (compile p) := by rw [info.2, roundtrip]
        rw [decoded_size code _ decoded] at size
        omega

end Shikaku
