import Shikaku.Surface.Coverage
import Shikaku.Surface.Plan
import Shikaku.Surface.Schema
import Shikaku.Pattern

/-!
# Checking a named policy before lowering it to the typed core

Where does `require q.job == g.job;` in [status.shk](../../examples/status.shk)
get its operands? Start with the declarations from [`readModule`](Surface/Parser.lean).

[Schema.check](Surface/Schema.lean) first checks the declaration graph,
infers generic calls, and finds all entry leaves. For a nongeneric
policy such as the one above, the remaining steps are the same:

1. `layout` records that `request.job` reads `id:0` and `grant.job` reads `id:1`.
2. For `matches(grant, request, facts)`, `bind` makes `q` stand for `request`
   and `g` for `grant`. `resolve` can now find both fields in that layout.
3. The schema pass has already established that both fields are `JobId`.
   It builds the same tree as `(eq.id id:0 id:1)` in
   [status.core.shk](../../examples/status.core.shk).

For a [byte policy](../../examples/fingerprint.shk), `checkNamed`
retains a [plan](Surface/Plan.lean) with typed loads and all entry
contracts. [ByteFrontend](ByteFrontend.lean) uses the contracts
to choose the bytecode format before lowering the plan.

This translation is called *lowering*. The [typed core](Core.lean) needs
only two identifier loads and equality. The
[type guide](../../docs/TYPES.md#two-identifiers-two-jobs-for-the-type-checker)
shows why replacing one job with a window must be caught before this point.
-/

set_option autoImplicit false

namespace Shikaku.Surface

private abbrev Result := Except String

private def lookup {α : Type} (xs : List (String × α)) (key kind : String) : Result α :=
  match xs.lookup key with
  | some v => .ok v
  | none => .error s!"unknown {kind} '{key}'"

private structure Layout where
  params : List Named := []
  fields : List (Path × Field) := []
  choices : List (String × Choice) := []
  checks : List (Expr .flag) := []
  widths : List (UInt8 × Nat) := []
  contracts : List (UInt8 × Bytes.Contract) := []

/-- A single address space per table covers record fields, selectors,
and payloads, including those that are mutually exclusive at runtime.
The empty field name is reserved for the selector of a whole parameter. -/
private def insertSlot (slots : Layout) (path : Path) (field : Field) : Result Layout := do
  if (slots.fields.lookup path).isSome then
    throw s!"duplicate binding for {path.1}.{path.2}"
  if slots.fields.any (fun (_, s) => s.table == field.table && s.index == field.index) then
    throw s!"duplicate slot {field.table}:{field.index}"
  return { slots with fields := (path, field) :: slots.fields }

/-- Build a bijection between concrete leaves and supplied slots. For a
two-case flag, true selects the first name. For a word, count from zero
and require the index to be in range outside the entire predicate. -/
private def layout (m : Module) (entry : Predicate) : Result Layout := do
  let leaves ← Schema.check m entry

  -- Check the explicit selector order against the original declaration.
  -- A new variant must be assigned a position before this can succeed.
  let mut slots : Layout := { params := entry.params }
  for (root, table, index, order) in m.selectors do
    let .app ty [] ← lookup entry.params root "entry parameter" | throw s!"expected an enum for '{root}'"
    let variants ← lookup m.enums ty "enum"
    checkCoverage (variants.map Prod.fst) order
    let selector ← match table with
      | "flag" => do
        unless order.length == 2 do throw s!"{root}: a flag selects exactly two variants"
        pure (Selector.bit index)
      | "word" => pure (Selector.ordinal index)
      | _ => throw s!"{root}: expected a flag or word selector"
    let storage := if table == "flag" then TypeExpr.app "bool" [] else .app "uint" [.num 64]
    slots ← insertSlot slots (root, "") ⟨.app ty [], storage, table, index⟩
    slots := { slots with choices := (root, ⟨ty, selector, order⟩) :: slots.choices }

    -- Use <= last so even a 256-way selector uses a compact literal.
    -- Even a negated call or an unused enum must not admit a bad ordinal.
    if table == "word" then
      let valid := ordinalGuard index order.length
      slots := { slots with checks := valid :: slots.checks }

  -- Only a scalar leaf gets a slot. For Lease<Job>, x.resource.id
  -- can be bound, but x.resource is a record and has no VM sort.
  for (path, (table, index)) in m.bindings do
    let some ty := leaves.lookup path | throw s!"unknown field or payload '{path.1}.{path.2}'"
    let expected ← Schema.tableFor m ty
    unless table == expected do throw s!"{path.1}.{path.2}: expected a {expected} slot"
    let storage := Schema.representation m ty
    slots ← insertSlot slots path ⟨ty, storage, table, index⟩

    -- Retain even an unused byte field. A byte contract governs
    -- admission, so it cannot be lowered as a negatable Boolean.
    if table == "bytes" then
      let contract ← match ty with
        | .app "[u8;]" [.num n] => pure (Bytes.Contract.exact n.toUInt64)
        | .app "[u8;0..=]" [.num n] => pure (Bytes.Contract.bounded n.toUInt64)
        | _ => throw s!"unresolved byte length for {path.1}.{path.2}"
      slots := { slots with contracts := (index, contract) :: slots.contracts }

    -- Collect a guard at the binding, not the use. A narrow field
    -- may be unused, read multiple times, or belong to an inactive
    -- arm. Only the closed entry has a concrete width for every slot.
    if table == "word" then
      let .app "uint" [.num n] := storage
        | throw s!"unresolved width for {path.1}.{path.2}"
      if n < 64 then slots := { slots with widths := (index, n) :: slots.widths }

  -- Reverse the search to catch omissions. Require all bindings, even
  -- though only actual loads contribute to the VM's requirements.
  for (root, ty) in entry.params do
    if let .app key [] := ty then
      if (m.enums.lookup key).isSome && (slots.choices.lookup root).isNone then
        throw s!"unbound selector {root}"
  for (path, _) in leaves do
    if (slots.fields.lookup path).isNone then throw s!"unbound field {path.1}.{path.2}"
  return slots

/-- Passing a record renames its root. Passing a view gives the
callee just that one field. Each invocation has private locals and
concrete arguments for the widths in its own patterns. -/
private structure Scope where
  roots : List (String × String) := []
  locals : List (String × Field) := []
  subst : List Named := []

/-- Entry paths like c.ExpiresAt are never valid scalar expressions:
otherwise a rule could read a different variant's padding. -/
private abbrev LocalPayload := Option (String × Field)

private def resolve (slots : Layout) (scope : Scope) (payload : LocalPayload)
    (p : Path) : Result Field := do
  if p.2.isEmpty then
    if let some (key, field) := payload then
      if key == p.1 then return field
    return ← lookup scope.locals p.1 "local"
  let root ← lookup scope.roots p.1 "parameter"
  if (slots.choices.lookup root).isSome then throw s!"match enum parameter '{p.1}' first"
  let some field := slots.fields.lookup (root, p.2) | throw s!"unknown field {p.1}.{p.2}"
  return field

/-- The schema pass already checked each call symbolically. To resolve
a pattern's type arguments, infer them again from the concrete roots
and views. Forwarding an argument never requires reconstructing a
record type from its flattened fields. -/
private def bind (slots : Layout) (caller : Scope) (pred : Predicate) (args : List Path) :
    Result Scope := do
  unless args.length == pred.params.length do throw "wrong number of predicate arguments"
  let mut scope : Scope := {}
  let mut actual := []
  for (formal, ty) in pred.params, arg in args do
    if ty.isByteView then
      let f ← resolve slots caller none arg
      unless f.table == "bytes" do throw "expected a byte view"
      scope := { scope with locals := (formal, f) :: scope.locals }
      actual := f.ty :: actual
    else
      unless arg.2.isEmpty do throw "expected a whole record or enum parameter"
      let root ← lookup caller.roots arg.1 "argument"
      scope := { scope with roots := (formal, root) :: scope.roots }
      actual := (← lookup slots.params root "entry parameter") :: actual
  if pred.generics.keys.isEmpty || pred.bindings.isEmpty then return scope
  let subst ← infer pred.generics.keys (pred.params.map Prod.snd) actual.reverse
  return { scope with subst }

private def word (f : Field) : Result (Expr .word) := do
  unless f.table == "word" do throw "expected a word"
  return .word f.index

/-- Sums and bit tests accept plain words. Inspect the source type
before erasure: a nominal timestamp is also a VM word. -/
private def plainWord (getField : Path → Result Field) : Operand → Result (Expr .word)
  | .lit n => pure (.lit n)
  | .len _ => throw "expected a scalar word"
  | .path p => do
    let f ← getField p
    let .app "uint" [_] := f.ty | throw s!"expected a plain unsigned integer, got {f.ty}"
    return .word f.index

/-- Erase the checked scalar types to v0.2 loads. `getField` uses
the current scope and entry layout after `expand` handles calls. Every
branch must produce an `Expr .flag`, so a bare word cannot act as a Boolean. -/
private def scalarTest (getField : Path → Result Field) (test : Condition) :
    Result (Expr .flag) := do
  match test with
  | .flag p =>
    let a ← getField p
    unless a.table == "flag" do throw "expected a Boolean requirement"
    return .flag a.index
  | .compare op p q =>
    let a ← getField p
    let b ← getField q

    -- The declaration checker already matched nominal types. When
    -- plain widths differ the same word load preserves both values.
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
  | .compareLit op literalFirst field value =>
    -- A literal takes its units from the other operand. Require a word
    -- before erasing its nominal type, and retain the written load order.
    let x ← word (← getField field)
    let y := Expr.lit value
    let (a, b) := if literalFirst then (y, x) else (x, y)
    match op with
    | "<" => return .lt a b
    | "<=" => return .le a b
    | "==" => return .eqWord a b
    | "!=" => return .not (.eqWord a b)
    | _ => throw "unknown comparison"
  | .withinLit start width now =>
    -- A constant width changes neither the endpoint types nor the
    -- half-open interval. Use the same VM instruction as a dynamic width.
    let a ← getField start
    let c ← getField now
    return .within (← word a) (.lit width) (← word c)
  | .sumCmp .. | .compareLen .. | .bytesEqual .. => throw "expected a scalar test"
  | .bits op a b =>
    -- Containment is directional: the second operand is the mask.
    let read := plainWord getField
    return .bits op (← read a) (← read b)
  | .chain lo mid hi =>
    let a ← getField lo
    let b ← getField mid
    let c ← getField hi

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
    return .within (← word a) (← word b) (← word c)
  | .call .. => throw "unexpanded predicate call"

/-- The table check keeps a byte load distinct from an identifier
or a word at the same numeric index. -/
private def byteSlot (getField : Path → Result Field) (p : Path) : Result UInt8 := do
  let f ← getField p
  unless f.table == "bytes" do throw s!"expected a byte field, got {f.ty}"
  return f.index

private def wordTerm (getField : Path → Result Field) (arg : Operand) : Result WordTerm := do
  match arg with
  | .len p => return .len (← byteSlot getField p)
  | _ => return .scalar (← plainWord getField arg)

/-- Keep byte references symbolic through expansion. Plain sums take
the same path as sums with lengths, including a sum on the right. -/
private def lowerTest (getField : Path → Result Field) (test : Condition) :
    Result Plan := do
  let term := wordTerm getField
  match test with
  | .bytesEqual x y => return .bytesEqual (← byteSlot getField x) (← byteSlot getField y)
  | .compareLen op a b =>
    let x ← term a
    let y ← term b
    match op with
    | "<" => return .compare .lt x y
    | "<=" => return .compare .le x y
    | "==" => return .compare .eq x y
    | "!=" => return .neg (.compare .eq x y)
    | _ => throw "unknown comparison"
  | .sumCmp op negated a b c =>
    let sum := Plan.sum op (← term a) (← term b) (← term c)
    return if negated then .neg sum else sum
  | _ => return .scalar (← scalarTest getField test)

/-- State shared across sibling calls. `remaining` tracks the early size
check, `callBudget` bounds repeated generic bindings, and `visited` records
which declarations we reached. Each invocation carries its own path. -/
private structure Expansion where
  remaining : Nat := 1024
  callBudget : Nat := 65536
  visited : List String := []
  words : List UInt8 := []
  views : List UInt8 := []
  patterns : List Pattern.Split := []
  wordNames : List (UInt8 × String) := []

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

/-- The same local name in two calls must have distinct addresses.
The expression compiler can then use ordinary slot loads while the
recognizer supplies their values before any Boolean operation. -/
private def allocate (view : Bool) : Build UInt8 := do
  let s ← get
  let i ← Pattern.fresh (if view then s.views else s.words)
  if view then set { s with views := i :: s.views }
  else set { s with words := i :: s.words }
  return i

/-- Lower a pattern in source order. For a fixed field its type
determines both the storage table and the consumed width. Defer the
middle's type until we know the total size of the fixed suffix. -/
private def splitView (slots : Layout) (scope : Scope) (b : Binding) : Build Scope := do
  let src ← resolve slots scope none b.source
  let .app kind [.num n] := src.ty | throw "unresolved pattern input"
  unless src.table == "bytes" && n < 2^64 do throw "invalid pattern input"
  let contract := if kind == "[u8;]" then Bytes.Contract.exact n.toUInt64
    else Bytes.Contract.bounded n.toUInt64

  let mut locals := scope.locals
  let mut front := []
  let mut side := []
  let mut rest := Pattern.Rest.exact
  let mut middle := none
  reserve 1
  for piece in b.pieces do
    match piece with
    | .rest key =>
      unless rest == .exact do throw "more than one rest"
      front := side.reverse
      side := []
      if key == "_" then rest := .discard
      else
        let i ← allocate true
        rest := .bind i
        middle := some (key, i)
    | .literal _ field | .bind _ field =>
      reserve 1
      let ty := field.subst fun k => (scope.subst.lookup k).getD (.var k)
      match piece, ty with
      | .literal value _, .app "uint" [.num width] =>
        side := Pattern.Field.literal width value :: side
      | .bind key _, .app "uint" [.num width] =>
        if key == "_" then side := .skip width :: side
        else
          -- Keep the name at the point that assigns its address. A
          -- capture like MIDI's note may never appear in the decision
          -- but it still helps explain which message caused a mismatch.
          let i ← allocate false
          modify fun s => { s with wordNames := (i, key) :: s.wordNames }
          side := .bind width i :: side
          locals := (key, ⟨ty, ty, "word", i⟩) :: locals
      | .bind key _, .app "[u8;]" [.num count] =>
        unless count < 2^64 do throw "byte span exceeds u64"
        if key == "_" then side := .discard count.toUInt64 :: side
        else
          let i ← allocate true
          side := .take i count.toUInt64 :: side
          locals := (key, ⟨ty, ty, "bytes", i⟩) :: locals
      | _, _ => throw "unresolved binary field"

  -- With no rest, all fields precede the end of the input. The
  -- independent layout check also covers discarded values and lengths.
  let split : Pattern.Split := if rest == .exact then ⟨src.index, side.reverse, .exact, []⟩
    else ⟨src.index, front, rest, side.reverse⟩
  let layout ← split.check contract
  if let some (key, i) := middle then
    let some c := layout.views.lookup i | throw "missing middle view"
    let ty := TypeExpr.app kind [.num c.limit.toNat]
    locals := (key, ⟨ty, ty, "bytes", i⟩) :: locals
  modify fun s => { s with patterns := split :: s.patterns }
  return { scope with locals }

/-- Bind a payload only after the pattern agrees with the variant.
Resolve the entry root through the current call, so a renamed parameter
still reads the same payload. No binding escapes into sibling arms. -/
private def bindPayload (m : Module) (slots : Layout) (scope : Scope)
    (root : String) (arm : Arm) : Result LocalPayload := do
  let field := slots.fields.lookup (root, arm.variant)
  match field, arm.binder with
  | none, none => return none
  | none, some _ => throw s!"{arm.variant} takes no payload"
  | some _, none => throw s!"{arm.variant} requires a payload binder"
  | some value, some key =>
    if (scope.roots.lookup key).isSome || (scope.locals.lookup key).isSome ||
        (m.predicates.lookup key).isSome ||
        (m.scalars.lookup key).isSome || (m.records.lookup key).isSome ||
        (m.enums.lookup key).isSome || builtin key then
      throw s!"payload binder '{key}' shadows an existing name"
    return some (key, value)

/-- Resolve patterns before expanding any arm. Coverage uses the original
list, not a lookup table where two arms could overwrite one another.
The entry order then fixes both selector values and instruction order. -/
private def lowerCases (m : Module) (slots : Layout) (scope : Scope)
    (param : String) (arms : List Arm)
    (lower : LocalPayload → Condition → Build Plan) : Build Plan := do
  let root ← lookup scope.roots param "parameter"
  let choice ← lookup slots.choices root "enum parameter"
  for arm in arms do
    unless arm.owner == choice.owner do
      throw s!"expected {choice.owner} variant, got {arm.owner}"
  checkCoverage choice.order (arms.map Arm.variant)

  -- Each arm needs at least one selector load and an AND, and each
  -- adjacent pair needs an OR. Charge these before expanding helpers.
  reserve (2 * arms.length + (arms.length - 1))
  let mut bodies := []
  for key in choice.order do
    let some arm := arms.find? (·.variant == key) | throw s!"missing variant '{key}'"
    let payload ← bindPayload m slots scope root arm
    if arm.negated then reserve 1
    let body ← lower payload arm.test
    bodies := (if arm.negated then Plan.neg body else body) :: bodies
  let first :: rest := bodies.reverse | throw "empty match"
  return .casesOf choice.selector first rest

/-- The active path rejects cycles but allows a helper to be used twice.
Passing a smaller depth to every call also makes termination explicit to
Lean. A simple path visits at most the number of declared predicates. -/
private def expand (m : Module) (slots : Layout) (active : List String)
    (key : String) (scope : Scope) : Nat → Build Plan
  | 0 => throw s!"recursive predicate '{key}'"
  | depth + 1 => do
    if active.contains key then throw s!"recursive predicate '{key}'"
    let pred ← lookup m.predicates key "predicate"

    -- A second visit may bind different arguments. Expand the body
    -- again even if this declaration already counts as reachable.
    unless (← get).visited.contains key do
      modify fun s => { s with visited := key :: s.visited }

    -- Collect recognition obligations before the body, even when the
    -- caller will negate this helper or ignore the result of its arm.
    let mut scope := scope
    for b in pred.bindings do
      try
        scope ← splitView slots scope b
      catch msg =>
        throw s!"byte {b.offset} in '{key}': {msg}"

    -- A call in an arm obeys the same depth, reachability, and size
    -- limits as any other call. A payload is local to its own arm.
    let lower := fun (payload : LocalPayload) (test : Condition) => do
      let test ← test.resolve fun p => do
        if p.2.isEmpty && (scope.roots.lookup p.1).isSome then return "parameter"
        return (← resolve slots scope payload p).table
      match test with
      | .call callee args =>
        let target ← lookup m.predicates callee "predicate"

        -- A chain of tiny generic helpers can forward many unused
        -- arguments. Charge each call and, for a polymorphic callee,
        -- each argument before allocating its scope. Plain calls alone
        -- cost at most 32 per leaf (the bound on predicate depth), so
        -- old policies with at most 1,024 leaves still fit.
        let cost := if target.generics.keys.isEmpty then 1 else 1 + args.length
        let s ← get
        if cost > s.callBudget then throw "call expansion budget exceeded"
        set { s with callBudget := s.callBudget - cost }
        let nested ← bind slots scope target args
        expand m slots (key :: active) callee nested depth
      | _ =>
        -- A plain word costs one instruction. A length needs at
        -- least that much. This lower bound also counts inactive arms.
        reserve (match test with
          | .sumCmp _ negated .. => if negated then 5 else 4
          | .bits .. | .bytesEqual .. | .compareLen .. => 3
          | _ => 1)
        liftM (lowerTest (resolve slots scope payload) test)

    -- Joining n nonempty subtrees uses n - 1 ANDs. Charge them before
    -- descending, then charge each leading '!' and each leaf as we go.
    reserve (pred.body.length - 1)
    let mut clauses := []
    for clause in pred.body do
      try
        if clause.negated then reserve 1
        let term ← match clause.test with
          | .test test => lower none test
          | .alternatives items => do
            -- Joining n alternatives takes n - 1 ORs. Expand and charge
            -- every branch in source order, including negated calls.
            reserve (items.length - 1)
            let mut terms := []
            for (deny, test) in items do
              if deny then reserve 1
              let expr ← lower none test
              terms := (if deny then Plan.neg expr else expr) :: terms

            -- Prepending gave us [c, b, a]. Starting at c yields
            -- a || (b || c) without emitting a synthetic false operand.
            let last :: rest := terms | throw "empty disjunction"
            pure (rest.foldl (fun acc lhs => Plan.either lhs acc) last)
          | .cases param arms => lowerCases m slots scope param arms lower
        clauses := (if clause.negated then Plan.neg term else term) :: clauses
      catch msg =>
        throw s!"byte {clause.offset} in '{key}': {msg}"

    -- Undo the constant-time prepends before grouping the clauses.
    -- Changing this order could change both bytes and peak stack use.
    let first :: rest := clauses.reverse | throw "empty predicate"
    return .block first rest

/-- Keep captured integer names in field order alongside the checked
entry. A name may recur in two calls, each with its own slot. Every
predicate must be reachable, so an unchecked helper cannot hide in an
accepted file. `conjoin_iff` proves the meaning of grouping typed clauses.
[Check.lean](../Check.lean) tests the earlier parsing and binding steps
against the independently specified bytes for the status policy. -/
def checkModuleWithNames (m : Module) : Except String (Checked × List (UInt8 × String)) := do
  let entry ← lookup m.predicates m.entry "entry predicate"
  let slots ← layout m entry

  -- At the entry, every name stands for itself. Subsequent scopes
  -- rename only those roots, leaving the slot assignments fixed.
  let scope : Scope := { roots := entry.params.map fun (root, _) => (root, root) }
  -- Each generated width check adds two loads, LE, and AND. Reserve
  -- the work before expanding the body; assemble still checks the
  -- entire emitted program independently of this early lower bound.
  let checks := slots.widths.mergeSort fun a b => a.1 <= b.1
  let build : Build Plan := do
    reserve (4 * checks.length)
    expand m slots [] m.entry scope m.predicates.length
  let words := slots.fields.filterMap fun (_, f) => if f.table == "word" then some f.index else none
  let (policy, state) ← build.run { words, views := slots.contracts.map Prod.fst }

  for (key, _) in m.predicates do
    unless state.visited.contains key do throw s!"unreachable predicate '{key}'"
  -- Keep both sets of obligations outside the decision. Sort by
  -- index so reordering entry bindings cannot change the contracts.
  let contracts := slots.contracts.mergeSort fun a b => a.1 <= b.1
  -- Reuse the exact layout used to resolve the body. Do not infer the
  -- host interface from loads: an unread field would disappear, and
  -- neither a word nor its index distinguishes seconds from ticks.
  let fields := slots.fields.mergeSort fun a b =>
    if a.2.table == b.2.table then a.2.index <= b.2.index else a.2.table < b.2.table
  let choices := slots.choices.mergeSort fun a b => a.1 < b.1
  let host := Interface.mk m.entry entry.params fields choices
  let patterns := state.patterns.reverse
  unless patterns.isEmpty do discard <| Pattern.check contracts patterns
  return (⟨host, contracts, checks, slots.checks, policy, patterns⟩, state.wordNames.reverse)

/-- Local names are for diagnostics. Checking and ordinary compilation
use only the typed entry, including every split and capture address. -/
def checkModule (m : Module) : Except String Checked :=
  (checkModuleWithNames m).map Prod.fst

/-- Parse and check the same module used to resolve nominal types. -/
def checkNamed (source : String) : Except String Checked := do
  checkModule (← readModule source)

/-- Only a byte-free entry can be represented by the scalar compiler.
Check the entire layout before resolving the plan, even when all byte
fields are unused. No byte input can become a constant in bytecode. -/
def Checked.scalarPolicy (entry : Checked) : Except String (Expr .flag) := do
  unless entry.contracts.isEmpty do
    throw (if entry.patterns.isEmpty then
      "byte inputs require the marker 02 compiler and a byte-aware backend"
    else "binary patterns require a backend that supports marker 03")
  match entry.specializeBytes [] with
  | .ok policy => return policy
  | .error _ => throw "undeclared byte input"

/-- Ordinary compilation erases the interface only after checking it. -/
def parse (source : String) : Except String (Expr .flag) := do
  (← checkNamed source).scalarPolicy

end Shikaku.Surface
