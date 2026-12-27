import Shikaku.Compiler

/-!
# Did switching emitters change the instructions?

For a comparison of two words, reversing the loads can change the answer.
For AND, reversing the operands preserves the answer but can change the
peak stack depth. Keep the [pre-migration emitter](https://github.com/shikaku-lang/shikaku/blob/f5c64bc24f78fb2908b2c819310cbcf54fd0f4d6b103b706f82d3ad54d0771f7/lean/Shikaku/Compiler.lean#L92)
here to detect either change. Import only the [compiler](Compiler.lean)
so we can check instruction selection independently of the frontend,
resource proofs, and fixed bytecode examples.

[ScalarWitness](ScalarWitness.lean) carries this comparison through
assembly and parsing. Neither comparison is an input to the compiler.
-/

set_option autoImplicit false

namespace Shikaku.ScalarWitness

/-- `k` is the continuation, the instructions that must come next.
`referenceEmit e k` builds the code for `e` directly onto that tail. Each node
prepends one instruction without copying either child's list. -/
def referenceEmit : {t : Ty} → Expr t → List Op → List Op
  | _, .bool b, k => .bool b :: k
  | _, .flag i, k => .flag i :: k
  | _, .word i, k => .word i :: k
  | _, .ident i, k => .ident i :: k
  | _, .lit n, k => .lit n :: k

  -- A unary operation needs only one child before its instruction.
  | _, .not a, k => referenceEmit a (.not :: k)

  -- The code for a runs first. Next comes b, then the comparison,
  -- then k. Building inside out lets us prepend in constant time.
  | _, .and a b, k => referenceEmit a (referenceEmit b (.and :: k))
  | _, .or a b, k => referenceEmit a (referenceEmit b (.or :: k))
  | _, .eqWord a b, k => referenceEmit a (referenceEmit b (.eqWord :: k))
  | _, .eqId a b, k => referenceEmit a (referenceEmit b (.eqId :: k))
  | _, .lt a b, k => referenceEmit a (referenceEmit b (.lt :: k))
  | _, .le a b, k => referenceEmit a (referenceEmit b (.le :: k))
  | _, .bits op a b, k => referenceEmit a (referenceEmit b (.bits op :: k))

  -- The same rule for three operands leaves c on top of b on top of a,
  -- exactly the now, width, start order expected by step.
  | _, .within a b c, k => referenceEmit a (referenceEmit b (referenceEmit c (.within :: k)))
  | _, .sumCmp op a b c, k => referenceEmit a (referenceEmit b (referenceEmit c (.sumCmp op :: k)))

/-- Every derivation agrees with the reference, including the order of
all operands, literal values, slot indices, and the tail. -/
theorem Emits.agrees {t : Ty} {e : Expr t} {k out : List Op}
    (h : Emits e k out) : out = referenceEmit e k := by
  induction h <;> simp only [referenceEmit, *]

/-- Compare every scalar emission with the previous compiler, including
scalar fragments that the byte compiler embeds in marker 02 programs. -/
theorem build_eq {t : Ty} (e : Expr t) (k : List Op) :
    emit e k = referenceEmit e k := (build e k).property.agrees

end Shikaku.ScalarWitness
