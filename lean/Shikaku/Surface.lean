import Shikaku.Core
import Shikaku.Surface.Parser

/-!
# Lowering a named policy to the typed core

Where does `require q.job == g.job;` in [status.shk](../../examples/status.shk)
get its operands? Start with the declarations from [`readModule`](Surface/Parser.lean).

1. `layout` records that `request.job` reads `id:0` and `grant.job` reads `id:1`.
2. For `matches(grant, request, facts)`, `bind` makes `q` stand for `request`
   and `g` for `grant`. `resolve` can now find both fields in that layout.
3. `lowerTest` checks that the field types agree (both are `JobId`).
   It builds the same tree as `(eq.id id:0 id:1)` in
   [status.core.shk](../../examples/status.core.shk).

This translation is called *lowering*. The [typed core](Core.lean) needs
only two identifier loads and equality. The
[type guide](../../docs/TYPES.md#two-identifiers-two-jobs-for-the-type-checker)
shows why replacing one job with a window must be caught before this point.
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

/-- Keep both answers to "what kind of value is this?" For `request.job`,
`ty` is `JobId`, while `table` and `index` tell the VM to read `id:0`. -/
private structure Field where
  ty : String
  table : String
  index : UInt8

private abbrev Layout := List (Path × Field)

/-- Build a bijection between declared entry fields and the supplied
slots. Equal indices in *different* tables are independent. Never
renumber a field because a caller reordered two requirements. -/
private def layout (m : Module) (entry : Predicate) : Result Layout := do
  -- Check even records absent from the entry. Every field must have a
  -- scalar representation, so a record nested in another record fails.
  for (_, fields) in m.records do
    for (_, ty) in fields do discard <| tableFor m ty

  -- Work from each binding back to its declaration. For example,
  -- request.job passes through Request and JobId to get the table id.
  let mut slots : Layout := []
  for ((root, field), (table, index)) in m.bindings do
    let record ← lookup entry.params root "entry parameter"
    let fields ← lookup m.records record "record"
    let ty ← lookup fields field "field"
    let expected ← tableFor m ty
    unless table == expected do throw s!"{root}.{field}: expected a {expected} slot"

    -- Reject both ways to lose the one-to-one correspondence. A path
    -- cannot have two bindings, and two paths cannot share one address.
    if (slots.lookup (root, field)).isSome then throw s!"duplicate binding for {root}.{field}"
    if slots.any (fun (_, s) => s.table == table && s.index == index) then
      throw s!"duplicate slot {table}:{index}"
    slots := ((root, field), ⟨ty, table, index⟩) :: slots

  -- Reverse the search to catch omissions. Even unused entry fields
  -- need bindings. Only fields read by a test will generate loads.
  for (root, record) in entry.params do
    for (field, _) in ← lookup m.records record "record" do
      if (slots.lookup (root, field)).isNone then throw s!"unbound field {root}.{field}"
  return slots

/-- Map each local parameter name to its entry name and record type.
Inside `matches` the row for `q` is `("q", "request", "Request")`.
Even a deeply nested call needs just one lookup to find the entry name. -/
private abbrev Scope := List (String × (String × String))

private def bind (caller : Scope) (params : List Named) (args : List String) : Result Scope := do
  -- Parallel iteration stops at the shorter list, like Rust's zip.
  -- Check lengths first so no missing or extra argument can disappear.
  unless args.length == params.length do throw "wrong number of predicate arguments"

  -- Look up arguments only in the caller and build a fresh local scope.
  -- A helper can see exactly the records passed by position, even when
  -- its parameter names happen to coincide with other caller names.
  let mut scope := []
  for (formal, expected) in params, arg in args do
    let (root, actual) ← lookup caller arg "argument"
    unless actual == expected do throw s!"expected {expected}, got {actual}"
    scope := (formal, root, actual) :: scope
  return scope

/-- Translate the root of a path through the current call, then look up
the unchanged field name in the layout shared by every call. -/
private def resolve (slots : Layout) (scope : Scope) (p : Path) : Result Field := do
  let (root, _) ← lookup scope p.1 "parameter"
  let some field := slots.lookup (root, p.2) | throw s!"unknown field {p.1}.{p.2}"
  return field

private def word (f : Field) : Result (Expr .word) := do
  unless f.table == "word" do throw "expected a word"
  return .word f.index

private def sameType (x y : Field) : Result Unit := do
  unless x.ty == y.ty do throw s!"cannot compare {x.ty} and {y.ty}"

/-- Check nominal types before erasing them to v0.1 loads. `getField` uses
the current scope and entry layout after `expand` handles calls. Every
branch must produce an `Expr .flag`, so a bare word cannot act as a Boolean. -/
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

    -- A shared table alone would allow comparing JobId with WindowId.
    -- Check names first. Equal types have one representation, so either
    -- operand then tells us which equality instruction to use.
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

    -- In status, the certificate is valid at valid_from and expires at
    -- valid_until. Both comparisons read facts.unix (word:4). Facts stay
    -- fixed for one evaluation, so the two loads agree without a temporary.
    let now ← word b
    return .and (.le (← word a) now) (.lt now (← word c))
  | .within start width now =>
    let a ← getField start
    let b ← getField width
    let c ← getField now

    -- In status, both clock readings have type Tick. The lifetime
    -- (Duration) may be any word type. The host still has to supply
    -- the width in ticks. See validAt_iff in Time.lean for the interval
    -- test that avoids adding the width to a machine word.
    sameType a c
    return .within (← word a) (← word b) (← word c)
  | .call .. => throw "unexpanded predicate call"

/-- State shared across sibling calls. `remaining` tracks the early size
check and `visited` records which declarations we reached at least once.
Each invocation of `expand` carries its own call path. -/
private structure Expansion where
  remaining : Nat := 1024
  visited : List String := []

private abbrev Build := StateT Expansion Result

/-- Even with acyclic calls, the expanded tree can double in size at each
level if every helper calls the next twice. Subtract a lower bound
on emitted instructions from 1,024. For instance, the job comparison
costs one unit here for a guaranteed load, but emits three instructions.
[`assemble`](Wire.lean) checks the full cost and peak stack depth. -/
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

    -- A second visit may bind different arguments. Expand the body
    -- again even if this declaration already counts as reachable.
    unless (← get).visited.contains key do
      modify fun s => { s with visited := key :: s.visited }

    -- Joining n nonempty subtrees uses n - 1 ANDs. Charge them before
    -- descending, then charge each leading '!' and each leaf as we go.
    reserve (pred.body.length - 1)
    let mut clauses := []
    for clause in pred.body do
      try
        if clause.negated then reserve 1
        let term ← match clause.test with
          | .call callee args => do
            -- Only a call extends the path. Its whole expansion takes
            -- the place of one condition, with no VM call instruction.
            let target ← lookup m.predicates callee "predicate"
            let nested ← bind scope target.params args
            expand m slots (key :: active) callee nested depth
          | test => do
            reserve 1
            liftM (lowerTest (resolve slots scope) test)
        clauses := (if clause.negated then Expr.not term else term) :: clauses
      catch msg =>
        throw s!"byte {clause.offset} in '{key}': {msg}"

    -- Undo the constant-time prepends before grouping the clauses.
    -- Changing this order could change both bytes and peak stack use.
    let first :: rest := clauses.reverse | throw "empty predicate"
    return conjoin first rest

/-- Check one named module and return the entry's typed tree. Every
predicate must be reachable, so an unchecked helper cannot hide in an
accepted file. `conjoin_iff` proves the meaning of grouping typed clauses.
[Check.lean](../Check.lean) tests the earlier parsing and binding steps
against the independently specified bytes for the status policy. -/
def parse (source : String) : Except String (Expr .flag) := do
  let m ← readModule source
  let entry ← lookup m.predicates m.entry "entry predicate"
  let slots ← layout m entry

  -- At the entry, every name stands for itself. Subsequent scopes
  -- rename only those roots, leaving the slot assignments fixed.
  let scope := entry.params.map fun (root, ty) => (root, root, ty)
  let (policy, state) ← (expand m slots [] m.entry scope m.predicates.length).run {}

  for (key, _) in m.predicates do
    unless state.visited.contains key do throw s!"unreachable predicate '{key}'"
  return policy

end Shikaku.Surface
