import Shikaku.PatternEval
import Shikaku.Bytes
import Shikaku.Surface.Parser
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
The [compiler](../ByteCompile.lean) instead preserves each byte operation
until the VM receives an admitted snapshot.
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

/-- Keep both answers to "what kind of value is this?" For `request.job`,
`ty` is `JobId` and `storage` is `id`. The fields `table` and `index`
tell the VM to read `id:0`. -/
structure Field where
  ty : TypeExpr
  storage : TypeExpr
  table : String
  index : UInt8

/-- The order in an entry binding determines VM selector values. This
is independent of declaration order, arm order, and any wire format. -/
structure Choice where
  owner : String
  selector : Selector
  order : List String

/-- What a host needs to supply to the named entry. Keep all declared
paths, even if specialization needs only a shorter table prefix. The
root type retains its concrete arguments, e.g. `Lease<JobId>`. A
selector's path has an empty suffix and its order lives in `choices`.
The compiler retains this information separately from VM code. -/
structure Interface where
  name : String
  params : List Named
  fields : List (Path × Field)
  choices : List (String × Choice)

/-- Reverse lookup for a host packer. Widen the index, never the
other way around: the length of a full table is 256, not zero. -/
def Interface.slot (host : Interface) (table : String) (index : Nat) : Option (Path × Field) :=
  host.fields.find? fun (_, f) => f.table == table && f.index.toNat == index

/-- A missing slot is legal padding only if no instruction loads it. -/
def Interface.coversLoad (host : Interface) : Op → Bool
  | .flag i => (host.slot "flag" i.toNat).isSome
  | .word i => (host.slot "word" i.toNat).isSome
  | .ident i => (host.slot "id" i.toNat).isSome
  | _ => true

/-- The caller fixes the value at each bound slot. Unbound positions
may differ: compare any two choices of padding in the total model. -/
structure Interface.Agrees (host : Interface) (a b : Facts) : Prop where
  flags : ∀ i, host.coversLoad (.flag i) = true → a.flags i = b.flags i
  words : ∀ i, host.coversLoad (.word i) = true → a.words i = b.words i
  ids : ∀ i, host.coversLoad (.ident i) = true → a.ids i = b.ids i

/-- If every load names a binding, changing only padding preserves
the entire run, including errors. This covers gaps inside an input
table as well as unused positions beyond the last load. -/
theorem Interface.run_eq (host : Interface) (a b : Facts) (agree : host.Agrees a b)
    (ops : List Op) (covered : ops.all host.coversLoad = true) (s : Stack) :
    run a ops s = run b ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    -- Only a load can observe the snapshot. Its slot is bound, so
    -- agreement makes the next stack identical on both sides.
    rw [List.all_cons, Bool.and_eq_true] at covered
    obtain ⟨head, tail⟩ := covered
    have same : step a op s = step b op s := by
      unfold step
      split <;> try rfl
      · rw [agree.flags _ head]
      · rw [agree.words _ head]
      · rw [agree.ids _ head]

    -- Either both steps failed, or the suffix runs on the same stack.
    simp only [run, same]
    cases step b op s with
    | none => rfl
    | some next => exact ih tail next

/-- All bound byte fields are mandatory. The remaining checks are
ordinary Boolean guards: an out-of-range word still denies. -/
structure Checked where
  inputs : Interface
  contracts : List (UInt8 × Bytes.Contract)
  widths : List (UInt8 × Nat)
  guards : List (Expr .flag)
  body : Plan
  patterns : List Pattern.Split := []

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

/-- Recover the scalar expression for a core program without contracts.
Resolving against the empty table ensures that a byte load cannot slip
through this path and turn into a literal. -/
def Plan.scalarPolicy (body : Plan) : Except String (Expr .flag) :=
  (resolvePlan [] body).mapError fun _ => "undeclared byte input"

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

/-- The reference evaluator substitutes the recognized integer values
directly in the tree. Unrelated host word loads remain symbolic. -/
def substitute (words : List (UInt8 × UInt64)) : {t : Ty} → Expr t → Expr t
  | _, .word i => match words.lookup i with
    | some n => .lit n
    | none => .word i
  | _, .not a => .not (substitute words a)
  | _, .and a b => .and (substitute words a) (substitute words b)
  | _, .or a b => .or (substitute words a) (substitute words b)
  | _, .lt a b => .lt (substitute words a) (substitute words b)
  | _, .le a b => .le (substitute words a) (substitute words b)
  | _, .eqWord a b => .eqWord (substitute words a) (substitute words b)
  | _, .bits op a b => .bits op (substitute words a) (substitute words b)
  | _, .sumCmp op a b c => .sumCmp op (substitute words a) (substitute words b) (substitute words c)
  | _, .within a b c => .within (substitute words a) (substitute words b) (substitute words c)
  | _, e => e

/-- Resolve every byte operation against one admitted snapshot. Keep
the selector and width checks outside all user Boolean operations. -/
def Checked.specializeBytes (entry : Checked) (inputs : List (List UInt8)) :
    Except Bytes.Error (Expr .flag) := do
  let mut table ← admitViews entry inputs
  let some locals := Pattern.recognize entry.patterns inputs | throw .recognition
  for (i, bytes) in locals.views do
    let c := Bytes.Contract.exact bytes.length.toUInt64
    let some v := Bytes.admit c bytes | throw .recognition
    table := (i, ⟨c, v⟩) :: table
  let policy ← resolvePlan table entry.body
  let body := Widths.protect entry.widths (guardPolicy entry.guards policy)
  return if locals.words.isEmpty then body else substitute locals.words body

/-- Reference evaluation takes total scalar facts. The result is an
error before evaluation or one Boolean decision on the supplied facts. -/
def Checked.eval (entry : Checked) (facts : Facts) (inputs : List (List UInt8)) :
    Except Bytes.Error Bool :=
  (entry.specializeBytes inputs).map (fun e => e.eval facts)

end Shikaku.Surface
