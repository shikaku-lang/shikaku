import Shikaku.Core
import Shikaku.Surface.Parser

/-!
# Lowering a named policy to the typed core

An entry binds the fields of its formal parameters to the host's three
tables. Calling a predicate only renames those parameters. All records,
names, and calls disappear before assembly.
-/

set_option autoImplicit false

namespace Shikaku.Surface

/-- Join the requirements without an extra literal or a runtime call.
A helper remains one subtree, preserving both order and grouping. -/
def conjoin (first : Expr .flag) : List (Expr .flag) → Expr .flag
  | [] => first
  | c :: rest => .and first (conjoin c rest)

theorem conjoin_iff (f : Facts) (first : Expr .flag) (rest : List (Expr .flag)) :
    (conjoin first rest).eval f = true ↔
      ∀ c ∈ first :: rest, c.eval f = true := by
  induction rest generalizing first <;> simp [conjoin, Expr.eval, *]

private abbrev Result := Except String

private def lookup {α : Type} (xs : List (String × α)) (key kind : String) : Result α :=
  match xs.lookup key with
  | some v => .ok v
  | none => .error s!"unknown {kind} '{key}'"

/-- A scalar wrapper retains its name for type checking. Only the
representation determines which input table the host must supply. -/
private def tableFor (m : Module) (ty : String) : Result String := do
  let base := (m.scalars.lookup ty).getD ty
  match base with
  | "bool" => return "flag"
  | "u64" => return "word"
  | "id" => return "id"
  | _ => throw s!"unknown scalar type '{ty}'"

private structure Field where
  ty : String
  table : String
  index : UInt8

private abbrev Layout := List (Path × Field)

/-- Build a bijection between declared entry fields and the supplied
slots. Equal indices in *different* tables are independent. Never
renumber a field because a caller reordered two requirements. -/
private def layout (m : Module) (entry : Predicate) : Result Layout := do
  for (_, fields) in m.records do
    for (_, ty) in fields do discard <| tableFor m ty
  let mut slots : Layout := []
  for ((root, field), (table, index)) in m.bindings do
    let record ← lookup entry.params root "entry parameter"
    let fields ← lookup m.records record "record"
    let ty ← lookup fields field "field"
    let expected ← tableFor m ty
    unless table == expected do throw s!"{root}.{field}: expected a {expected} slot"
    if (slots.lookup (root, field)).isSome then throw s!"duplicate binding for {root}.{field}"
    if slots.any (fun (_, s) => s.table == table && s.index == index) then
      throw s!"duplicate slot {table}:{index}"
    slots := ((root, field), ⟨ty, table, index⟩) :: slots
  for (root, record) in entry.params do
    for (field, _) in ← lookup m.records record "record" do
      if (slots.lookup (root, field)).isNone then throw s!"unbound field {root}.{field}"
  return slots

/-- Each formal parameter points directly at an entry parameter. Build
a fresh scope from actual arguments, never from the caller's other names. -/
private abbrev Scope := List (String × (String × String))

private def bind (caller : Scope) (params : List Named) (args : List String) : Result Scope := do
  unless args.length == params.length do throw "wrong number of predicate arguments"
  let mut scope := []
  for (formal, expected) in params, arg in args do
    let (root, actual) ← lookup caller arg "argument"
    unless actual == expected do throw s!"expected {expected}, got {actual}"
    scope := (formal, root, actual) :: scope
  return scope

private def resolve (slots : Layout) (scope : Scope) (p : Path) : Result Field := do
  let (root, _) ← lookup scope p.1 "parameter"
  let some field := slots.lookup (root, p.2) | throw s!"unknown field {p.1}.{p.2}"
  return field

private def word (f : Field) : Result (Expr .word) := do
  unless f.table == "word" do throw "expected a word"
  return .word f.index

private def sameType (x y : Field) : Result Unit := do
  unless x.ty == y.ty do throw s!"cannot compare {x.ty} and {y.ty}"

/-- Check nominal types before erasing them to v1 loads. The chained
comparison loads the same immutable slot twice; the VM needs no temporary. -/
private def lowerTest (getField : Path → Result Field) (test : Condition) :
    Result (Expr .flag) := do
  match test with
  | .flag p =>
    let a ← getField p
    unless a.table == "flag" do throw "expected a Boolean requirement"
    return .flag a.index
  | .compare op p q =>
    let a ← getField p
    let b ← getField q
    sameType a b
    match op with
    | "<" => return .lt (← word a) (← word b)
    | "<=" => return .le (← word a) (← word b)
    | "==" | "!=" =>
      let eq ← match a.table with
        | "word" => pure <| Expr.eqWord (.word a.index) (.word b.index)
        | "id" => pure <| Expr.eqId (.ident a.index) (.ident b.index)
        | _ => throw "equality requires words or identifiers"
      return if op == "!=" then .not eq else eq
    | _ => throw "unknown comparison"
  | .chain lo mid hi =>
    let a ← getField lo
    let b ← getField mid
    let c ← getField hi
    sameType a b
    sameType b c
    let now ← word b
    return .and (.le (← word a) now) (.lt now (← word c))
  | .within start width now =>
    let a ← getField start
    let b ← getField width
    let c ← getField now
    sameType a c
    return .within (← word a) (← word b) (← word c)
  | .call .. => throw "unexpanded predicate call"

private structure Expansion where
  remaining : Nat := 1024
  visited : List String := []

private abbrev Build := StateT Expansion Result

/-- Charge a lower bound on emitted instructions *during* expansion.
Each leaf requirement emits at least one load, and each extra clause
adds an AND. Even a single-clause call can emit a NOT. Charging these
before descent bounds branching expansion; assembly checks the exact
count, including comparisons and repeated loads. -/
private def reserve (n : Nat) : Build Unit := do
  let s ← get
  if n > s.remaining then throw "expanded policy exceeds 1024 instructions"
  set { s with remaining := s.remaining - n }

/-- The active path rejects cycles but allows a helper to be used twice.
Passing a smaller depth to every call also makes termination explicit to
Lean. A simple path visits at most the number of declared predicates. -/
private def expand (m : Module) (slots : Layout) (active : List String)
    (key : String) (scope : Scope) : Nat → Build (Expr .flag)
  | 0 => throw s!"recursive predicate '{key}'"
  | depth + 1 => do
    if active.contains key then throw s!"recursive predicate '{key}'"
    let pred ← lookup m.predicates key "predicate"
    unless (← get).visited.contains key do
      modify fun s => { s with visited := key :: s.visited }
    reserve (pred.body.length - 1)
    let mut clauses := []
    for clause in pred.body do
      try
        if clause.negated then reserve 1
        let term ← match clause.test with
          | .call callee args => do
            let target ← lookup m.predicates callee "predicate"
            let nested ← bind scope target.params args
            expand m slots (key :: active) callee nested depth
          | test => do
            reserve 1
            liftM (lowerTest (resolve slots scope) test)
        clauses := (if clause.negated then Expr.not term else term) :: clauses
      catch msg =>
        throw s!"byte {clause.offset} in '{key}': {msg}"
    let first :: rest := clauses.reverse | throw "empty predicate"
    return conjoin first rest

/-- All predicates must be reachable, so even a mistyped or recursive
helper cannot hide in a successfully compiled file. -/
def parse (source : String) : Except String (Expr .flag) := do
  let m ← readModule source
  let entry ← lookup m.predicates m.entry "entry predicate"
  let slots ← layout m entry
  let scope := entry.params.map fun (root, ty) => (root, root, ty)
  let (policy, state) ← (expand m slots [] m.entry scope m.predicates.length).run {}
  for (key, _) in m.predicates do
    unless state.visited.contains key do throw s!"unreachable predicate '{key}'"
  return policy

end Shikaku.Surface
