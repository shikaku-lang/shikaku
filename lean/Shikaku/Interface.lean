import Shikaku.Surface

/-!
# Can a new rule use the installed input bindings?

The [lease](../../examples/lease.shk) never reads either resource ID.
Replacing both occurrences of `Lease<JobId>` with `Lease<WindowId>`
changes the host contract even though neither ID appears in the code.
Encode the checked entry and all its projections for the host to hash.
[Encoding 1](../../docs/INTERFACE.md) is an experimental deployment
format, independent of the VM instruction stream.
-/

set_option autoImplicit false

namespace Shikaku.Surface

namespace Descriptor

private abbrev Emit := StateT ByteArray (Except String)

/-- Shared ancestors appear once per bound path. Bound the compiler's
output separately from its source and type expansion budgets. Each
fragment below is at most one name and its length (65 bytes). -/
private def put (xs : List UInt8) : Emit Unit := do
  if (← get).size + xs.length > 1024 * 1024 then
    throw "interface exceeds 1 MiB"
  modify fun out => xs.foldl ByteArray.push out

/-- Drop i low base-256 digits to obtain byte i modulo 256. Check
the whole value first so the selected width cannot lose high bits. -/
private def number (width n : Nat) : Emit Unit := do
  if n ≥ 256 ^ width then throw "interface integer too large"
  put ((List.range width).map fun i => (n / 256 ^ i).toUInt8)

/-- Source names are ASCII. Prefix their bytes with the length so that
`a.bc` and `ab.c` cannot contribute the same sequence of names. -/
private def ident (key : String) : Emit Unit := do
  number 1 key.utf8ByteSize
  put key.toUTF8.data.toList

/-- A wrapper is nominal even when another wrapper has the same
representation. Include its base type so changing the width of a
named counter also changes the descriptor. -/
private def base : TypeExpr → Emit Unit
  | .app "id" [] => put [1]
  | .app "uint" [.num n] => do put [2]; number 1 n
  | _ => throw "unsupported scalar representation"

/-- Encode phantom arguments too, in their declared positions.
The frontend counts a width or byte bound as one leaf. Decrease the
same 32-level budget only when entering a record argument. -/
private def emitType (m : Module) : Nat → TypeExpr → Emit Unit
  | 0, _ => throw "interface type exceeds 32 levels"
  | _ + 1, .var _ => throw "unresolved interface type"
  | _ + 1, .num n => do put [8]; number 8 n
  | _ + 1, .app "bool" [] => put [0]
  | _ + 1, .app "[u8;]" [.num n] => do put [3]; number 8 n
  | _ + 1, .app "[u8;0..=]" [.num n] => do put [4]; number 8 n
  | depth + 1, .app key args => do
    if key == "id" || key == "uint" then return ← base (.app key args)
    if let some storage := m.scalars.lookup key then
      put [5]
      ident key
      base storage
    else if (m.records.lookup key).isSome then
      put [6]
      ident key
      number 2 args.length
      for arg in args do emitType m depth arg
    else if (m.enums.lookup key).isSome then
      put [7]
      ident key
    else throw s!"unknown interface type '{key}'"

/-- Recover the intermediate record names lost during flattening.
For a checked path the same substitutions already passed the schema
checker's expansion limits. Enum projections name a payload directly. -/
private def project (m : Module) (ty : TypeExpr) (part : String) : Emit TypeExpr := do
  let .app key args := ty | throw "expected a concrete parameter"
  if let some record := m.records.lookup key then
    let some child := record.fields.lookup part | throw "unknown record field"
    return child.subst (record.assignment args)
  let some variants := m.enums.lookup key | throw "expected an enum"
  let some (some payload) := variants.lookup part | throw "expected an enum payload"
  return payload

/-- The selector has no projections. Its table distinguishes a flag
from an ordinal, and the names say which variant each value selects.
All other slots encode each projection through the checked leaf. -/
private def slot (m : Module) (host : Interface) (params : List Named)
    (tag : UInt8) (path : Path) (field : Field) : Emit Unit := do
  let (root, suffix) := path
  let pos := params.findIdx fun p => p.1 == root
  let some (_, initial) := params[pos]? | throw "unknown entry parameter"
  put [tag, field.index]
  number 2 pos
  if suffix.isEmpty then
    let some choice := host.choices.lookup root | throw "missing selector order"
    put [0]
    number 2 choice.order.length
    for variant in choice.order do ident variant
  else
    let parts := suffix.splitOn "."
    number 1 parts.length
    let mut ty := initial
    for part in parts do
      ty ← project m ty part
      ident part
      emitType m 32 ty
    unless ty == field.ty do throw "interface projection disagrees with checked field"

/-- Sort by name before assigning parameter positions. The checked
layout already sorts by index within each table. Visit the four
tables in tag order, independently of their source spelling. -/
private def encode (m : Module) (host : Interface) : Emit Unit := do
  put [0x53, 0x48, 0x4b, 0x49, 1]
  ident host.name
  let params := host.params.mergeSort fun a b => a.1 < b.1
  number 2 params.length
  for (root, ty) in params do
    ident root
    emitType m 32 ty

  number 2 host.fields.length
  let mut written := 0
  for (table, tag) in ["flag", "word", "id", "bytes"].zipIdx do
    for (path, field) in host.fields do
      if field.table == table then
        slot m host params tag.toUInt8 path field
        written := written + 1
  unless written == host.fields.length do throw "unknown interface table"

end Descriptor

/-- Check the entire named policy before emitting any interface.
Resolve each projection against the very same declaration graph
used for type checking. The host hashes the returned bytes. -/
def interfaceBytes (source : String) : Except String (List UInt8) := do
  let m ← readModule source
  let checked ← checkModule m
  let (_, out) ← (Descriptor.encode m checked.inputs).run {}
  return out.data.toList

end Shikaku.Surface
