import Shikaku.Surface.Project
import Shikaku.Surface.Infer

/-!
# Checking a generic policy before assigning slots

The [lease policy](../../../examples/lease.shk) compares two deadlines.
Does its helper still require two leases on the same kind of resource
even though the bytecode never reads an ID? Check each call against the
declared signature before flattening any records.

The parser supplies a module with named type trees. First check every
declaration, including unused ones. Then establish which fields a
generic body can read regardless of its caller. Finally enumerate the
concrete leaves required by [the entry layout](../Surface.lean).
-/

set_option autoImplicit false

namespace Shikaku.Surface.Schema

private abbrev Result := Except String

/-- A wrapper retains its nominal identity until lowering. The table
alone tells us whether the host has to provide a flag, word, or ID. -/
def tableFor (m : Module) (ty : String) : Result String := do
  match (m.scalars.lookup ty).getD ty with
  | "bool" => return "flag"
  | "u64" => return "word"
  | "id" => return "id"
  | _ => throw s!"unknown scalar type '{ty}'"

private def checkNames (m : Module) (keys : List String) : Result Unit := do
  for key in keys do
    if (m.records.lookup key).isSome || (m.enums.lookup key).isSome ||
        (m.predicates.lookup key).isSome || (tableFor m key).isOk then
      throw s!"type parameter '{key}' shadows a declaration"

/-- Return the record dependencies of a field. A reference inside a
type argument also counts, so wrapping a cycle in a new constructor
cannot hide it. Enums still occur only as whole predicate parameters. -/
private def dependencies (m : Module) (vars : List String) : TypeExpr → Result (List String)
  | .var key => do
    unless vars.contains key do throw s!"unknown type parameter '{key}'"
    return []
  | .app key args => do
    if let some record := m.records.lookup key then
      unless record.typeParams.length == args.length do
        throw s!"'{key}' expects {record.typeParams.length} type arguments, got {args.length}"
      let mut deps := [key]
      for arg in args do
        deps := (← dependencies m vars arg) ++ deps
      return deps
    discard <| tableFor m key
    unless args.isEmpty do throw s!"scalar '{key}' takes no type arguments"
    return []

/-- Remove records whose dependencies have already been resolved.
Each nonempty round must remove at least one name. Otherwise every
remaining name points back into the remaining finite set: following
those edges eventually revisits a declaration. This is about the
definitions, not the number of occurrences in `Lease<Lease<JobId>>`. -/
private def checkDeclarations (m : Module) : Result Unit := do
  let mut pending := []
  for (key, record) in m.records do
    checkNames m record.typeParams
    let mut deps := []
    for (_, ty) in record.fields do
      deps := (← dependencies m record.typeParams ty) ++ deps
    pending := (key, deps) :: pending

  let mut known : Std.HashSet String := {}
  for _ in m.records do
    if pending.isEmpty then break
    let before := known.size
    let mut next := []
    for (key, deps) in pending do
      if deps.all known.contains then known := known.insert key
      else next := (key, deps) :: next
    if known.size == before then throw "recursive record declarations"
    pending := next

  -- A selector may name up to 256 positions; enum payloads stay scalar.
  for (key, variants) in m.enums do
    if variants.length > 256 then throw s!"enum '{key}' exceeds 256 variants"
    for (_, payload) in variants do
      if let some ty := payload then discard <| tableFor m ty

  -- Resolve all signatures before matching the first forward call.
  -- T alone gives no record fields or enum variants to the body.
  for (key, pred) in m.predicates do
    checkNames m pred.typeParams
    if key == m.entry && !pred.typeParams.isEmpty then throw "generic entry predicate"
    for (param, ty) in pred.params do
      if pred.typeParams.contains param then throw s!"parameter '{param}' shadows a type parameter"
      let .app name args := ty | throw "expected a record or enum parameter"
      if (m.enums.lookup name).isSome then
        unless args.isEmpty do throw s!"enum '{name}' takes no type arguments"
      else
        unless (m.records.lookup name).isSome do throw s!"expected a record or enum, got {name}"
        discard <| dependencies m pred.typeParams ty

/-- Keep counts across every predicate and entry parameter. Even an
unused leaf needs its own slot. The three byte-sized index spaces are
independent, so filling the flag table leaves all 256 ID slots free. -/
private structure Budget where
  remaining : Nat := 65536
  flags : Nat := 0
  words : Nat := 0
  ids : Nat := 0
  leaves : List (Path × String) := []

private abbrev Check := StateT Budget Result

private def charge (cost : Nat) : Check Unit := do
  let s ← get
  if cost > s.remaining then throw "type expansion budget exceeded"
  set { s with remaining := s.remaining - cost }

/-- Substitute all record arguments simultaneously. Preflight both
measures before constructing a tree: `Pair<T, T>` counts the full
argument twice. See `substWeight_eq` and `substDepth_eq` in
[TypeExpr](TypeExpr.lean) for the exact identities. -/
private def instantiate (record : Record) (args : List TypeExpr) (field : TypeExpr) :
    Check TypeExpr := do
  let s := record.assignment args
  charge (1 + field.substWeight s)
  if field.substDepth s > 32 then throw "expanded type exceeds 32 levels"
  return field.subst s

/-- Resolve a projection with the declaration's own type parameters
still rigid. In `a: Lease<T>`, `a.until` is always a Timestamp. Neither
`a.resource == b.resource` nor `a.resource.id` is valid for every T.
A bare name can only refer to an arm's scalar payload; the ordinary
[arm checker](../Surface.lean) will validate that local binding. -/
private def checkPath (m : Module) (pred : Predicate) (path : Path) : Check Unit := do
  if path.2.isEmpty then return
  let some start := pred.params.lookup path.1 | throw s!"unknown parameter '{path.1}'"
  let mut ty := start
  for part in path.2.splitOn "." do
    let .app key args := ty | throw s!"cannot project '{part}' from type parameter {ty}"
    let some record := m.records.lookup key | throw s!"expected a record, got {key}"
    let some field := record.fields.lookup part | throw s!"unknown field '{key}.{part}'"
    ty ← instantiate record args field
  let .app name [] := ty | throw s!"expected a scalar field, got {ty}"
  discard <| tableFor m name

/-- Literals need no projection. As for binary comparisons, a bare
payload name is resolved later in the scope of its match arm. -/
private def checkOperands (m : Module) (pred : Predicate) (args : List Operand) : Check Unit := do
  for arg in args do
    if let .path p := arg then checkPath m pred p

/-- Only whole parameters can be passed. Match the callee's full
signature at once, so a repeated T has the same meaning at both
positions. The resulting types are already present in the caller:
`infer_sound` lets us discard the substitution after checking it. -/
private def checkCondition (m : Module) (pred : Predicate) : Condition → Check Unit
  | .call key args => do
    let some target := m.predicates.lookup key | throw s!"unknown predicate '{key}'"
    unless target.params.length == args.length do throw "wrong number of predicate arguments"
    let mut actual := []
    for arg in args do
      let some ty := pred.params.lookup arg | throw s!"unknown argument '{arg}'"
      charge ty.weight
      actual := ty :: actual
    discard <| infer target.typeParams (target.params.map Prod.snd) actual.reverse
  | .flag a | .compareLit _ _ a _ => checkPath m pred a
  | .compare _ a b | .withinLit a _ b => do
    checkPath m pred a
    checkPath m pred b
  | .sumCmp _ _ a b c => checkOperands m pred [a, b, c]
  | .bits _ a b => checkOperands m pred [a, b]
  | .chain a b c | .within a b c => do
    checkPath m pred a
    checkPath m pred b
    checkPath m pred c

/-- Inspect each body once in its declaration scope. After this pass
the types of all scalar operations are independent of the substitution.
The ordinary lowering pass checks their operand sorts and nominal names.
Pattern binders always have fixed scalar types. -/
private def checkBodies (m : Module) : Check Unit := do
  for (key, pred) in m.predicates do
    for clause in pred.body do
      try
        match clause.test with
        | .test test => checkCondition m pred test
        | .alternatives items =>
          for (_, test) in items do checkCondition m pred test
        | .cases param arms =>
          let some (.app name []) := pred.params.lookup param | throw "expected an enum parameter"
          unless (m.enums.lookup name).isSome do throw s!"expected an enum, got {name}"
          for arm in arms do
            if let some binder := arm.binder then
              if pred.typeParams.contains binder then
                throw s!"payload binder '{binder}' shadows a type parameter"
            checkCondition m pred arm.test
      catch msg =>
        throw s!"byte {clause.offset} in '{key}': {msg}"

/-- A new scalar requires one distinct address. Reject the 257th
leaf of a given sort before saving its path, even if it goes unread. -/
private def addLeaf (m : Module) (path : Path) (ty : String) : Check Unit := do
  let table ← tableFor m ty
  let s ← get
  let next := match table with
    | "flag" => { s with flags := s.flags + 1 }
    | "word" => { s with words := s.words + 1 }
    | _ => { s with ids := s.ids + 1 }
  if next.flags > 256 || next.words > 256 || next.ids > 256 then
    throw s!"entry exceeds 256 {table} slots"
  set { next with leaves := (path, ty) :: next.leaves }

/-- Stream the entry's concrete fields in depth-first order. For
`x: Lease<Job>`, visiting `resource` substitutes Job for T, and the
next step reaches `x.resource.id`. Visit one child at a time rather
than materializing the product of all descendant field lists. -/
private def flatten (m : Module) (root path : String) (ty : TypeExpr) (depth : Nat) :
    Check Unit := do
  let .app key args := ty | throw "unresolved entry type"
  let some record := m.records.lookup key | return ← addLeaf m (root, path) key
  match depth with
  | 0 => throw "expanded record exceeds 32 projections"
  | n + 1 =>
    for (part, field) in record.fields do
      let child ← instantiate record args field
      let suffix := if path.isEmpty then part else path ++ "." ++ part
      flatten m root suffix child n

/-- The entry is closed. Return the names and nominal scalar types
of all mandatory bindings, including payloads of inactive variants.
Selectors have a separate representation chosen by the host. -/
def check (m : Module) (entry : Predicate) : Result (List (Path × String)) := do
  checkDeclarations m
  let run : Check Unit := do
    checkBodies m
    for (root, ty) in entry.params do
      let .app name _ := ty | throw "unresolved entry type"
      if let some variants := m.enums.lookup name then
        for (variant, payload) in variants do
          if let some scalar := payload then addLeaf m (root, variant) scalar
      else
        flatten m root "" ty 32
  let (_, result) ← run.run {}
  return result.leaves.reverse

end Shikaku.Surface.Schema
