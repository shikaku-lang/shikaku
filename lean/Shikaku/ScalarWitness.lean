import Shikaku.ByteFrontend

/-!
# Deriving a scalar compiler from instruction rules

Take the [grant](../../examples/grant.shk) with a start, a lifetime, and a
current tick. The VM needs the three loads in this order, followed by a
window test. Can we leave the list of instructions blank and let the rules
fill it in?

The relation below gives one rule for each scalar expression. Lean constructs
a list and a proof together. First check every derivation against the Lean
VM. Then compare the list with the [reference emitter](Compiler.lean).
The parser, resource checks, and encoder are shared. See the
[witness guide](../../docs/WITNESSES.md#can-a-checker-produce-a-compiler)
for the difference between this construction and searching for an optimizer.
-/

set_option autoImplicit false

namespace Shikaku.ScalarWitness

/-- `Emits e k out` means that `out` contains the instructions for expression
`e` followed by continuation `k`. Construct the rightmost child first so that
each child knows its continuation. The VM executes the list left to right. -/
inductive Emits : {t : Ty} → Expr t → List Op → List Op → Prop where
  -- A leaf pushes a value without inspecting the old stack. Its one
  -- instruction goes directly in front of the known continuation.
  | bool (b : Bool) (k : List Op) : Emits (.bool b) k (.bool b :: k)
  | flag (i : UInt8) (k : List Op) : Emits (.flag i) k (.flag i :: k)
  | word (i : UInt8) (k : List Op) : Emits (.word i) k (.word i :: k)
  | ident (i : UInt8) (k : List Op) : Emits (.ident i) k (.ident i :: k)
  | lit (n : UInt64) (k : List Op) : Emits (.lit n) k (.lit n :: k)

  -- The operand of a negation must run just before the negation itself.
  | not {a : Expr .flag} {k out : List Op} :
      Emits a (.not :: k) out → Emits (.not a) k out

  -- For each binary operation, the right operand supplies the middle
  -- list m. The left operand prepends its code to m. Both operands
  -- always run, even when one would determine the Boolean result.
  | and {a b : Expr .flag} {k m out : List Op} :
      Emits b (.and :: k) m → Emits a m out → Emits (.and a b) k out
  | or {a b : Expr .flag} {k m out : List Op} :
      Emits b (.or :: k) m → Emits a m out → Emits (.or a b) k out
  | eqWord {a b : Expr .word} {k m out : List Op} :
      Emits b (.eqWord :: k) m → Emits a m out → Emits (.eqWord a b) k out
  | eqId {a b : Expr .ident} {k m out : List Op} :
      Emits b (.eqId :: k) m → Emits a m out → Emits (.eqId a b) k out
  | lt {a b : Expr .word} {k m out : List Op} :
      Emits b (.lt :: k) m → Emits a m out → Emits (.lt a b) k out
  | le {a b : Expr .word} {k m out : List Op} :
      Emits b (.le :: k) m → Emits a m out → Emits (.le a b) k out
  | bits {op : BitTest} {a b : Expr .word} {k m out : List Op} :
      Emits b (.bits op :: k) m → Emits a m out → Emits (.bits op a b) k out

  -- With three operands the final child determines the tail for the
  -- middle child, whose code in turn determines the tail for the first.
  | within {start width now : Expr .word} {k r m out : List Op} :
      Emits now (.within :: k) r → Emits width r m → Emits start m out →
      Emits (.within start width now) k out
  | sumCmp {op : SumCmp} {a b c : Expr .word} {k r m out : List Op} :
      Emits c (.sumCmp op :: k) r → Emits b r m → Emits a m out →
      Emits (.sumCmp op a b c) k out

/-- Leave the instruction list open and apply the rule for the root.
Each premise specifies both a strict subtree and its continuation.
The recursive result's proof fills the premise. Unification determines
the code in the first underscore because exactly one rule matches. -/
def build {t : Ty} (e : Expr t) (k : List Op) : {out // Emits e k out} := by
  cases e <;> exact ⟨_, by constructor <;> exact (build _ _).property⟩
termination_by structural e

/-- The VM's age test and the expression's mathematical endpoint agree.
Here `decide` turns the interval proposition into the Boolean on the stack. -/
private theorem window (start width now : Nat) :
    validAt start width now = decide (start ≤ now ∧ now < start + width) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, validAt_iff]

/-- Prove correctness of every derivation directly against the Lean VM.
The incoming stack may already hold results of earlier siblings. The
continuation may even fail after consuming the value we supply. -/
theorem Emits.sound {t : Ty} {e : Expr t} {k out : List Op}
    (h : Emits e k out) (f : Facts) (s : Stack) :
    run f out s = run f k (pack t (e.eval f) :: s) := by
  -- Each child hypothesis removes its code from the front of the
  -- remaining program and pushes its value. Generalizing the stack
  -- lets the next hypothesis apply with the previous result still live.
  induction h generalizing s <;>
    simp [*, Expr.eval, pack, run, step, window]

/-- Every derivation agrees with the reference, including the order of
all operands, literal values, slot indices, and the tail. -/
theorem Emits.agrees {t : Ty} {e : Expr t} {k out : List Op}
    (h : Emits e k out) : out = emit e k := by
  induction h <;> simp only [emit, *]

/-- Project out just the instructions, as an executable caller would. -/
theorem build_eq {t : Ty} (e : Expr t) (k : List Op) :
    (build e k).val = emit e k := (build e k).property.agrees

/-- Conversely, the reference code always has a derivation. Combining
the two directions characterizes the unique permitted instruction list. -/
theorem emits_iff {t : Ty} (e : Expr t) (k out : List Op) :
    Emits e k out ↔ out = emit e k := by
  constructor
  · exact Emits.agrees
  · intro h
    rw [h, ← build_eq]
    exact (build e k).property

/-- A policy needs one flag on an initially empty stack. Its tail is empty. -/
def instructions (p : Expr .flag) : List Op := (build p []).val

/-- Compare complete instruction lists before any encoding or size check. -/
theorem instructions_eq (p : Expr .flag) : instructions p = compile p :=
  build_eq p []

/-- The two paths share the v0.2 size limits and wire encoder. -/
def assembleViaRules (p : Expr .flag) : Option (List UInt8) :=
  let ops := instructions p
  if fits ops then some (serialize ops) else none

/-- Substitution preserves both rejection and the exact accepted bytes. -/
theorem assemble_eq (p : Expr .flag) : assembleViaRules p = assemble p := by
  unfold assembleViaRules assemble
  rw [instructions_eq]

/-- Pass the result of the existing scalar parser to the new builder.
Using the original error text also lets us compare failed compilations. -/
def sourceViaRules (text : String) : Except String (List UInt8) := do
  let p ← parse text
  let some bytes := assembleViaRules p
    | throw "program exceeds 32 stack slots or 1024 instructions"
  return bytes

/-- The same parser may fail, and the resource check may reject a tree.
Agreement holds for every input string, including both failure paths. -/
theorem source_eq (text : String) : sourceViaRules text = compileSource text := by
  simp only [sourceViaRules, compileSource, assemble_eq]
  rfl

/-- The command line compiler emits the same bytes on every scalar success.
It also accepts marker 02 policies outside the domain of this builder. -/
theorem driver_agrees (text : String) (bytes : List UInt8)
    (h : sourceViaRules text = .ok bytes) : compileProgram text = .ok bytes :=
  compileProgram_scalar text bytes ((source_eq text).symm.trans h)

-- Exercise code generation with a nonempty continuation. The word loads
-- select slots 0, 1, and 2. Opcode 12 checks the interval. The final
-- negation (opcode 5) belongs to the caller and must survive unchanged.
#guard serialize (build (.within (.word 0) (.word 1) (.word 2)) [.not]).val ==
  [0x53, 0x48, 0x4b, 1, 2, 0, 2, 1, 2, 2, 12, 0, 5, 0]

end Shikaku.ScalarWitness
