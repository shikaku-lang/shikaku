import Shikaku.ByteFrontend
import Shikaku.ScalarReference

/-!
# Comparing the rule-derived compiler with its predecessor

Compile the [grant](../../examples/grant.shk) using the [previous
emitter](ScalarReference.lean). The file must agree byte for byte with
the output of the [compiler](Compiler.lean). For a source that fails,
the diagnostics must also agree. Both paths share the parser, resource
checks, and encoder. Only the audit and tests import this comparison.
-/

set_option autoImplicit false

namespace Shikaku.ScalarWitness

/-- The two paths share the v0.2 size limits and wire encoder. -/
def referenceAssembly (p : Expr .flag) : Option (List UInt8) :=
  let ops := referenceEmit p []
  if fits ops then some (serialize ops) else none

/-- Substitution preserves both rejection and the exact accepted bytes. -/
theorem assemble_eq (p : Expr .flag) : referenceAssembly p = assemble p := by
  unfold referenceAssembly assemble compile
  rw [build_eq]

/-- Pass the result of the existing scalar parser to the old emitter.
Using the original error text also lets us compare failed compilations. -/
def referenceSource (text : String) : Except String (List UInt8) := do
  let p ← parse text
  let some bytes := referenceAssembly p
    | throw "program exceeds 32 stack slots or 1024 instructions"
  return bytes

/-- The same parser may fail, and the resource check may reject a tree.
Agreement holds for every input string, including both failure paths. -/
theorem source_eq (text : String) : referenceSource text = compileSource text := by
  simp only [referenceSource, compileSource, assemble_eq]
  rfl

/-- The command line compiler emits the same bytes on every scalar success.
It also accepts marker 02 and 03 policies outside the domain of this builder. -/
theorem driver_agrees (text : String) (bytes : List UInt8)
    (h : referenceSource text = .ok bytes) : compileProgram text = .ok bytes :=
  compileProgram_scalar text bytes ((source_eq text).symm.trans h)

-- Exercise code generation with a nonempty continuation. The word loads
-- select slots 0, 1, and 2. Opcode 12 checks the interval. The final
-- negation (opcode 5) belongs to the caller and must survive unchanged.
#guard serialize (build (.within (.word 0) (.word 1) (.word 2)) [.not]).val ==
  [0x53, 0x48, 0x4b, 1, 2, 0, 2, 1, 2, 2, 12, 0, 5, 0]

end Shikaku.ScalarWitness
