import Shikaku.Surface.Project
import Shikaku.Surface.Infer
import Shikaku.Surface.Binary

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

/-- A wrapper keeps its nominal name for comparisons. Only its
representation determines the VM table and the bound on a literal. -/
def representation (m : Module) (ty : TypeExpr) : TypeExpr :=
  match ty with
  | .app key [] => (m.scalars.lookup key).getD ty
  | _ => ty

def tableFor (m : Module) (ty : TypeExpr) : Result String := do
  match representation m ty with
  | .app "bool" [] => return "flag"
  | .app "uint" [_] => return "word"
  | .app "id" [] => return "id"
  | .app "[u8;]" [_] | .app "[u8;0..=]" [_] => return "bytes"
  | _ => throw s!"expected a scalar, got {ty}"

private def checkNames (m : Module) (keys : List String) : Result Unit := do
  for key in keys do
    if (m.records.lookup key).isSome || (m.enums.lookup key).isSome ||
        (m.predicates.lookup key).isSome || (m.scalars.lookup key).isSome || builtin key then
      throw s!"generic parameter '{key}' shadows a declaration"

/-- Record dependencies include arguments even in phantom positions.
Compute them before checking kinds so a forward reference can use the
same width summary as a declaration earlier in the file. -/
private def dependencies (m : Module) : TypeExpr → List String
  | .app key args =>
    let nested := args.flatMap (dependencies m)
    if (m.records.lookup key).isSome then key :: nested else nested
  | _ => []

/-- For each checked record, remember just which of its constant
parameters eventually supply a bit width. No argument arithmetic
means that the obligation travels unchanged through each application. -/
private abbrev WidthParams := Std.HashMap String (List String)

/-- Check a constant argument. Only a width must be between 1 and 64;
a purely phantom natural argument may be zero or larger than 64.
Return an obligation on a variable instead of guessing its value. -/
private def constant (vars : Parameters) (width : Bool) (arg : TypeExpr) :
    Result (List String) := do
  match arg with
  | .num n =>
    if width && (n == 0 || n > 64) then throw s!"expected a width from 1 through 64, got {n}"
    return []
  | .var k =>
    unless vars.constants.contains k do throw s!"expected a constant, got type parameter '{k}'"
    return if width then [k] else []
  | _ => throw s!"expected a natural constant, got {arg}"

/-- Check types in the declaring scope, before any field is erased.
If `Outer<M>` uses `Sample<M>` and `Sample<N>` contains `uint<N>`, then
`Outer<65>` is invalid even inside an unused record. Summarize the
obligation once for each declaration, without expanding its fields. -/
private def constraints (m : Module) (known : WidthParams) (vars : Parameters) :
    TypeExpr → Result (List String)
  | .num n => throw s!"expected a type, got the constant {n}"
  | .var key => do
    unless vars.keys.contains key && !vars.constants.contains key do
      throw s!"expected a type parameter, got '{key}'"
    return []
  | .app "uint" [width] => constant vars true width
  -- A length alone imposes no width constraint. If another field
  -- uses the same parameter in uint<N>, its obligation still propagates.
  | .app "[u8;]" [n] | .app "[u8;0..=]" [n] => constant vars false n
  | .app key args => do
    if let some record := m.records.lookup key then
      let some widths := known[key]? | throw s!"unresolved record '{key}'"
      let params := record.generics.keys
      unless params.length == args.length do
        throw s!"'{key}' expects {params.length} arguments, got {args.length}"
      let mut required := []
      for arg in args, param in params do
        let obligations ← if record.generics.constants.contains param then
          constant vars (widths.contains param) arg
        else constraints m known vars arg
        required := obligations ++ required
      return required
    unless args.isEmpty do throw s!"invalid arguments for scalar '{key}'"
    discard <| tableFor m (.app key [])
    return []

/-- Remove records whose dependencies have already been resolved.
Each nonempty round must remove at least one name. Otherwise every
remaining name points back into the remaining finite set: following
those edges eventually revisits a declaration. This is about the
definitions, not the number of occurrences in `Lease<Lease<JobId>>`. -/
private def checkDeclarations (m : Module) : Result WidthParams := do
  -- A scalar wrapper has no parameters. Restrict its representation
  -- to a concrete unsigned type or id; do not nest nominal wrappers.
  for (key, base) in m.scalars do
    match base with
    | .app "id" [] => pure ()
    | .app "uint" [width] => discard <| constant {} true width
    | _ => throw s!"expected an unsigned type or id in '{key}'"

  let mut pending := []
  for (key, record) in m.records do
    checkNames m record.generics.keys
    let deps := record.fields.flatMap fun (_, ty) => dependencies m ty
    pending := (key, record, deps) :: pending

  let mut known : WidthParams := {}
  for _ in m.records do
    if pending.isEmpty then break
    let before := known.size
    let mut next := []
    for (key, record, deps) in pending do
      if deps.all known.contains then
        let mut required := []
        for (_, ty) in record.fields do
          required := (← constraints m known record.generics ty) ++ required
        known := known.insert key (record.generics.constants.filter required.contains)
      else next := (key, record, deps) :: next
    if known.size == before then throw "recursive record declarations"
    pending := next

  -- A selector may name up to 256 positions; enum payloads stay scalar.
  for (key, variants) in m.enums do
    if variants.length > 256 then throw s!"enum '{key}' exceeds 256 variants"
    for (_, payload) in variants do
      if let some ty := payload then
        discard <| constraints m known {} ty
        if (← tableFor m ty) == "bytes" then throw "byte enum payloads are not supported"

  -- Every inferred argument is matched at a position whose kind and
  -- width constraint have already been checked in both signatures.
  -- A forwarded variable remains rigid when checking the caller.
  let mut widths : WidthParams := {}
  for (key, pred) in m.predicates do
    checkNames m pred.generics.keys
    if key == m.entry && !pred.generics.keys.isEmpty then throw "generic entry predicate"
    let mut required := []
    for (param, ty) in pred.params do
      if pred.generics.keys.contains param then throw s!"parameter '{param}' shadows a generic parameter"
      let .app name args := ty | throw "expected a record or enum parameter"
      if (m.enums.lookup name).isSome then
        unless args.isEmpty do throw s!"enum '{name}' takes no type arguments"
      else
        unless (m.records.lookup name).isSome || (key != m.entry && ty.isByteView) do
          throw s!"expected a record, enum, or helper byte parameter, got {name}"
        required := (← constraints m known pred.generics ty) ++ required

    -- A width can also occur inside a pattern. Record its constraint
    -- for calls to this helper even if the bound field is discarded.
    for b in pred.bindings do
      for piece in b.pieces do
        match piece with
        | .bind _ ty | .literal _ ty =>
          required := (← constraints m known pred.generics ty) ++ required
        | .rest _ => pure ()
    widths := widths.insert key (pred.generics.constants.filter required.contains)

    -- Existing user predicates on whole records retain their names.
    -- Only the two signatures taken by byte operations are reserved.
    if pred.params.all (fun p => p.2.isByteView) &&
        ((key == "len" && pred.params.length == 1) ||
         (key == "bytes_equal" && pred.params.length == 2)) then
      throw s!"'{key}' on byte views is a built-in operation"
  return widths

/-- Keep counts across every predicate and entry parameter. Even an
unused leaf needs its own slot. The four byte-sized index spaces are
independent, so filling the flag table leaves all 256 ID slots free. -/
private structure Budget where
  remaining : Nat := 65536
  flags : Nat := 0
  words : Nat := 0
  ids : Nat := 0
  byteViews : Nat := 0
  leaves : List (Path × TypeExpr) := []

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

/-- Resolve a projection with the declaration's own variables still
rigid. In `a: Lease<T>`, `a.until` is always a Timestamp; a field of
type `T` is not known to be a scalar. A bare name identifies an earlier
pattern binding, a parameter, or a payload bound only in this arm. -/
private def project (m : Module) (pred : Predicate) (locals : List Named) (path : Path) :
    Check TypeExpr := do
  if path.2.isEmpty then
    if let some ty := locals.lookup path.1 then return ty
    if let some ty := pred.params.lookup path.1 then return ty
    throw s!"unknown local or parameter '{path.1}'"
  let some start := pred.params.lookup path.1 | throw s!"unknown parameter '{path.1}'"
  let mut ty := start
  for part in path.2.splitOn "." do
    let .app key args := ty | throw s!"cannot project '{part}' from type parameter {ty}"
    let some record := m.records.lookup key | throw s!"expected a record, got {key}"
    let some field := record.fields.lookup part | throw s!"unknown field '{key}.{part}'"
    ty ← instantiate record args field
  discard <| tableFor m ty
  return ty

/-- The declarations supply the range of every literal compared
directly with a field. For an unknown width, use its least possible
value, 1: fitting two values (0 and 1) is necessary and sufficient
to fit all permitted widths. Calls cannot strengthen this assumption. -/
private def checkLiteral (m : Module) (ty : TypeExpr) (n : UInt64) : Result Unit := do
  let .app "uint" [arg] := representation m ty | throw s!"expected a word, got {ty}"
  let width := match arg with
    | .num w => w
    | _ => 1
  unless n.toNat < 2 ^ width do throw s!"literal {n} does not fit {ty}"

/-- The range of an unsigned field is contained in every larger
unsigned range. A comparison can therefore use the raw natural
values directly. This never unwraps a nominal type or widens a mask. -/
private def compareTypes (a b : TypeExpr) : Result Unit := do
  if a == b then return
  if let .app "uint" [_] := a then
    if let .app "uint" [_] := b then return
  throw s!"cannot compare {a} and {b}"

/-- Reject symbolic mismatches before substituting concrete entry
types: `uint<N>` and `uint<M>` might coincide at this entry, but a bit test
on the two would not work for every call. Whole-parameter calls are
matched structurally. `infer_sound` lets us discard each substitution
once all occurrences of every variable have agreed. -/
private def checkCondition (m : Module) (pred : Predicate) (locals : List Named)
    (widths : List String) (requirements : WidthParams)
    (test : Condition) : Check Unit := do
  -- Classify before specialization. A generic T cannot acquire byte
  -- operations just because one particular caller supplies a byte array.
  -- Resolving a two-argument call may need both projections before
  -- we know the operation. Keep them for the checks below so each
  -- occurrence consumes its type expansion budget exactly once.
  let cached : List (Path × TypeExpr) ← match test with
    | .call _ [a, b] => do
      let x ← project m pred locals a
      let y ← project m pred locals b
      pure [(a, x), (b, y)]
    | _ => pure []
  let projected := fun (p : Path) => do
    if let some ty := cached.lookup p then return ty
    project m pred locals p
  let test ← test.resolve fun p => do
    let ty ← projected p
    if p.2.isEmpty && (pred.params.lookup p.1).isSome && !ty.isByteView then return "parameter"
    liftM (tableFor m ty)
  let field : Path → Check TypeExpr := fun p => do
    let ty ← projected p
    if (← tableFor m ty) == "bytes" then throw "use len or bytes_equal on byte fields"
    return ty
  let bytes : Path → Check Unit := fun p => do
    let ty ← projected p
    unless (← tableFor m ty) == "bytes" do throw s!"expected a byte field, got {ty}"
  let plain := fun (p : Path) => do
    let ty ← field p
    let .app "uint" [_] := ty | throw s!"expected a plain unsigned integer, got {ty}"
    return ty
  -- A length is a plain u64. Literals must already fit that width;
  -- every other path must name a plain unsigned field or payload.
  let term : Operand → Check Unit := fun arg => do
    match arg with
    | .lit _ => pure ()
    | .path p => discard <| plain p
    | .len p => bytes p
  match test with
  | .call key args =>
    let some target := m.predicates.lookup key | throw s!"unknown predicate '{key}'"
    unless target.params.length == args.length do throw "wrong number of predicate arguments"
    let mut actual := []
    for arg in args do
      let ty ← projected arg
      unless ty.isByteView || (arg.2.isEmpty && (pred.params.lookup arg.1).isSome) do
        throw "arguments must be whole parameters or borrowed byte views"
      charge ty.weight
      actual := ty :: actual
    let subst ← infer target.generics.keys (target.params.map Prod.snd) actual.reverse
    for param in requirements[key]?.getD [] do
      let some arg := subst.lookup param | throw s!"unresolved width '{param}'"
      checkWidthArgument widths arg
  | .flag a => discard <| field a
  | .compareLit _ _ a n => checkLiteral m (← field a) n
  | .compare _ a b => compareTypes (← field a) (← field b)
  | .chain a b c =>
    let mid ← field b
    compareTypes (← field a) mid
    compareTypes mid (← field c)
  | .bytesEqual a b =>
    bytes a
    bytes b
  | .compareLen _ a b =>
    term a
    term b
  | .sumCmp _ _ a b c =>
    term a
    term b
    term c
  | .bits _ a b =>
    match a, b with
    | .len _, _ | _, .len _ => throw "lengths are not bit-test operands"
    | .lit _, .lit _ => pure ()
    | .lit n, .path p | .path p, .lit n => checkLiteral m (← plain p) n
    | .path p, .path q =>
      unless (← plain p) == (← plain q) do throw "bit tests require equal unsigned widths"
  | .within a _ c | .withinLit a _ c =>
    unless (← field a) == (← field c) do throw "window endpoints must have the same type"
    if let .within _ b _ := test then discard <| field b

/-- Check nominal equality and width constraints while the parameters
are still rigid. Lowering checks the VM sorts and match coverage on
the concrete layout. Pattern binders have fixed scalar types. -/
private def checkBodies (m : Module) (requirements : WidthParams) : Check Unit := do
  for (key, pred) in m.predicates do
    let widths := requirements[key]?.getD []
    let mut locals := []
    for b in pred.bindings do
      try
        -- Resolve the source before introducing the group. Freshness
        -- prevents accidental equality tests and repeated captures.
        let src ← project m pred locals b.source
        for (k, ty) in ← b.types widths src do
          -- The two local banks contain 32 positions each. Bound
          -- name lookup here, before expansion checks each bank
          -- across all invocations of the predicate.
          if locals.length ≥ 64 then throw "more than 64 pattern bindings"
          charge ty.weight
          if pred.generics.keys.contains k || (pred.params.lookup k).isSome ||
              (locals.lookup k).isSome then throw s!"duplicate or shadowed pattern binder '{k}'"
          locals := (k, ty) :: locals
      catch msg =>
        throw s!"byte {b.offset} in '{key}': {msg}"
    for clause in pred.body do
      try
        match clause.test with
        | .test test => checkCondition m pred locals widths requirements test
        | .alternatives items =>
          for (_, test) in items do checkCondition m pred locals widths requirements test
        | .cases param arms =>
          let some (.app name []) := pred.params.lookup param | throw "expected an enum parameter"
          let some variants := m.enums.lookup name | throw s!"expected an enum, got {name}"
          for arm in arms do
            if let some binder := arm.binder then
              if pred.generics.keys.contains binder || (locals.lookup binder).isSome then
                throw s!"payload binder '{binder}' shadows a local or generic parameter"
            let payload := do
              let binder ← arm.binder
              let some ty ← variants.lookup arm.variant | none
              some (binder, ty)
            checkCondition m pred (payload.toList ++ locals) widths requirements arm.test
      catch msg =>
        throw s!"byte {clause.offset} in '{key}': {msg}"

/-- A new scalar requires one distinct address. Reject the 257th
leaf of a given sort before saving its path, even if it goes unread. -/
private def addLeaf (m : Module) (path : Path) (ty : TypeExpr) : Check Unit := do
  let table ← tableFor m ty
  let s ← get
  let next := match table with
    | "flag" => { s with flags := s.flags + 1 }
    | "word" => { s with words := s.words + 1 }
    | "bytes" => { s with byteViews := s.byteViews + 1 }
    | _ => { s with ids := s.ids + 1 }
  if next.flags > 256 || next.words > 256 || next.ids > 256 || next.byteViews > 256 then
    throw s!"entry exceeds 256 {table} slots"
  set { next with leaves := (path, ty) :: next.leaves }

/-- Stream the entry's concrete fields in depth-first order. For
`x: Lease<Job>`, visiting `resource` substitutes Job for T, and the
next step reaches `x.resource.id`. Visit one child at a time rather
than materializing the product of all descendant field lists. -/
private def flatten (m : Module) (root path : String) (ty : TypeExpr) (depth : Nat) :
    Check Unit := do
  let .app key args := ty | throw "unresolved entry type"
  let some record := m.records.lookup key | return ← addLeaf m (root, path) ty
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
def check (m : Module) (entry : Predicate) : Result (List (Path × TypeExpr)) := do
  let requirements ← checkDeclarations m
  let run : Check Unit := do
    checkBodies m requirements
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
