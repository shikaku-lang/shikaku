import Shikaku.Bytes
import Shikaku.Surface.Selector
import Shikaku.Widths

/-!
# What survives type checking before bytecode exists?

The [fingerprint example](../../../examples/fingerprint.shk) compares
two fields bound to byte slots 1 and 0. A checked entry keeps those
loads in the decision tree and both length contracts in a separate
list. Even if a helper ignores a field, admission still checks it.

For the Lean reference evaluator, specialize the byte operations on
a single snapshot, then use the scalar core on total scalar facts.
This is a frontend model, without VM budgets or an encoding for bytes.
-/

set_option autoImplicit false

namespace Shikaku.Surface

/-- A block has at least one requirement. Use the last one directly so
we need no constant `true` at the end. In `status` the three calls give
`eligible AND (matches AND valid)`. Each helper remains one subtree.
This grouping fixes where the compiler will emit each AND. -/
def conjoin (first : Expr .flag) : List (Expr .flag) → Expr .flag
  | [] => first
  | c :: rest => .and first (conjoin c rest)

/-- On one fixed set of facts, the whole block is true exactly when
each member is true. The quantifier ranges over the typed requirements
in this Lean theorem. The policy itself executes a finite tree of ANDs. -/
theorem conjoin_iff (f : Facts) (first : Expr .flag) (rest : List (Expr .flag)) :
    (conjoin first rest).eval f = true ↔
      ∀ c ∈ first :: rest, c.eval f = true := by
  -- With no tail, both sides ask only about first. With a tail c :: rest,
  -- the recursive call uses c as its new first. Generalize first so the
  -- induction hypothesis applies there. Both sides then split into the
  -- test of the old head and the condition on the remaining members.
  induction rest generalizing first <;> simp [conjoin, Expr.eval, *]

/-- A slot carries its own length evidence after admission. Different
slots may have different contracts and actual lengths. -/
structure Admitted where
  contract : Bytes.Contract
  view : Bytes.View contract

abbrev Views := List (UInt8 × Admitted)

/-- Scalar expressions and byte lengths both produce plain words. -/
inductive WordTerm where
  | scalar (value : Expr .word)
  | len (slot : UInt8)

/-- Retain byte operations as typed nodes. Match bodies are in the
host's selector order, and a conjunction always has a first clause. -/
inductive Plan where
  | scalar (value : Expr .flag)
  | bytesEqual (left right : UInt8)
  | compare (op : SumCmp) (a b : WordTerm)
  | sum (op : SumCmp) (a b c : WordTerm)
  | neg (body : Plan)
  | either (left right : Plan)
  | block (first : Plan) (rest : List Plan)
  | casesOf (selector : Selector) (first : Plan) (rest : List Plan)

/-- All bound byte fields are mandatory. The remaining checks are
ordinary Boolean guards: an out-of-range word still denies. -/
structure Checked where
  contracts : List (UInt8 × Bytes.Contract)
  widths : List (UInt8 × Nat)
  guards : List (Expr .flag)
  body : Plan

private abbrev ByteResult := Except Bytes.Error

/-- A missing byte slot cannot be replaced with an empty sequence. -/
private def fetch (table : Views) (index : UInt8) : ByteResult Admitted :=
  match table.lookup index with
  | some x => .ok x
  | none => .error .missingInput

private def resolveWord (table : Views) : WordTerm → ByteResult (Expr .word)
  | .scalar w => .ok w
  | .len i => do
    let x ← fetch table i
    return .lit x.view.len

mutual
/-- Specialize byte operations, propagating every lookup error outside
the Boolean tree. Reuse the scalar selector and conjunction builders
so that grouping and selector order agree with ordinary compilation. -/
private def resolvePlan (table : Views) : Plan → ByteResult (Expr .flag)
  | .scalar e => .ok e
  | .bytesEqual i j => do
    let a ← fetch table i
    let b ← fetch table j
    return .bool (Bytes.equal a.view b.view)
  | .compare op a b => do
    let x ← resolveWord table a
    let y ← resolveWord table b
    match op with
    | .eq => return .eqWord x y
    | .lt => return .lt x y
    | .le => return .le x y
  | .sum op a b c => do
    return .sumCmp op (← resolveWord table a) (← resolveWord table b) (← resolveWord table c)
  | .neg e => do return .not (← resolvePlan table e)
  | .either a b => do return .or (← resolvePlan table a) (← resolvePlan table b)
  | .block first rest => do
    return conjoin (← resolvePlan table first) (← resolveAll table rest)
  | .casesOf s first rest => do
    return select s (← resolvePlan table first) (← resolveAll table rest)

-- Descend through the list of subtrees without adding a second
-- expansion budget. Each recursive call visits a strict subterm.
private def resolveAll (table : Views) : List Plan → ByteResult (List (Expr .flag))
  | [] => .ok []
  | e :: rest => do return (← resolvePlan table e) :: (← resolveAll table rest)
end

/-- Check coverage of every declared slot before checking any lengths.
A gap needs no contract. Preserve each successful view, even if the
policy reads it from several helpers or never mentions it again. -/
private def admitViews (entry : Checked) (inputs : List (List UInt8)) : ByteResult Views := do
  let n := inputs.length
  if entry.contracts.any (fun slot => decide (n ≤ slot.1.toNat)) then
    throw .missingInput
  let mut table : Views := []
  for (i, c) in entry.contracts do
    let some xs := inputs[i.toNat]? | throw .missingInput
    let some v := Bytes.admit c xs | throw .lengthMismatch
    table := (i, ⟨c, v⟩) :: table
  return table

/-- Resolve every byte operation against one admitted snapshot. Keep
the selector and width checks outside all user Boolean operations. -/
def Checked.specializeBytes (entry : Checked) (inputs : List (List UInt8)) :
    Except Bytes.Error (Expr .flag) := do
  let table ← admitViews entry inputs
  let policy ← resolvePlan table entry.body
  return Widths.protect entry.widths (guardPolicy entry.guards policy)

/-- Reference evaluation takes total scalar facts. The result is an
error before evaluation or one Boolean decision on the supplied facts. -/
def Checked.eval (entry : Checked) (facts : Facts) (inputs : List (List UInt8)) :
    Except Bytes.Error Bool :=
  (entry.specializeBytes inputs).map (fun e => e.eval facts)

end Shikaku.Surface
