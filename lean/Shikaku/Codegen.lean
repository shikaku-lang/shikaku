import Shikaku.Specialize

/-!
# What inputs must a caller provide?

The [Rust](Rust.lean) and [WebAssembly](Wasm.lean) backends share the
typed expression returned by [specialization](Specialize.lean). Both
need the same three table lengths before choosing how to pass arguments.
For example, a policy reading only `word:4` still expects five words.
See [the calling convention](../../docs/WASM.md#calling-convention).
-/

set_option autoImplicit false

namespace Shikaku

/-- Minimum table lengths, in slots, including any gaps before the last load. -/
structure InputShape where
  flags : Nat := 0
  words : Nat := 0
  ids : Nat := 0

/-- Take the maximum of the lengths required so far and by this load.
Widen before adding one so that index 255 requires 256 slots. -/
def InputShape.record (s : InputShape) : Op → InputShape
  | .flag i => { s with flags := max s.flags (i.toNat + 1) }
  | .word i => { s with words := max s.words (i.toNat + 1) }
  | .ident i => { s with ids := max s.ids (i.toNat + 1) }
  | _ => s

/-- Start with empty tables. [Preparation](Preparation.lean) proves the
result accounts for every load, even in code with no typed source. -/
def requiredInputs (ops : List Op) : InputShape :=
  ops.foldl InputShape.record {}

/-- Reuse the compiler's traversal: every load in the tree appears once
in the instruction list. No operation other than a load reads a table. -/
def inputs (p : Expr .flag) : InputShape := requiredInputs (compile p)

end Shikaku
