import Shikaku.Surface
import Shikaku.Rust

/-!
# Which clock goes into word 4?

[The status policy](../../examples/status.shk) distinguishes `Timestamp`
from `Tick`. Both become `u64` in the VM. Use the [checked entry](Surface.lean)
to print Rust records, nominal wrappers, and the one conversion to VM
slots. Generate the program and the [Rust decision](Rust.lean) from that
same entry. See [the host test](../../rust/tests/status_bindings.rs)
for a check against the independent `Status.facts` order.

Only this backend restricts Rust names and record shapes. Bytecode-only
specialization still works without an interface or any source names.
-/

set_option autoImplicit false

namespace Shikaku.Rust

open Surface

private abbrev Result := Except String

/-- The parser guarantees ASCII identifiers, never arbitrary Rust text.
Keep constructors out of the printer's value namespace (`words`, `v0`,
etc.) and reserve the names of the generated items. -/
private def typeName (ty : TypeExpr) : Result String := do
  let .app key [] := ty | throw s!"bindings need a non-generic type, got {ty}"
  unless key.toList.head?.any Char.isUpper && !["Self", "Inputs", "Tables", "PROGRAM"].contains key do
    throw s!"unsupported Rust type name '{key}'"
  return key

/-- Escape Rust keywords without changing the field's identity. The
four path keywords and lone underscore cannot be raw identifiers. -/
private def fieldName (key : String) : Result String := do
  if ["_", "self", "Self", "super", "crate"].contains key then
    throw s!"unsupported Rust field name '{key}'"
  if ["as", "async", "await", "break", "const", "continue", "dyn", "else",
      "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop",
      "match", "mod", "move", "mut", "pub", "ref", "return", "static", "struct",
      "trait", "true", "type", "unsafe", "use", "where", "while", "abstract",
      "become", "box", "do", "final", "gen", "macro", "override", "priv",
      "try", "typeof", "unsized", "virtual", "yield"].contains key then
    return "r#" ++ key
  return key

/-- Narrow words still cross the boundary in full. `uint<4>` must reject
16, not accidentally accept it as zero after a host-side mask. -/
private def storageType (field : Field) : Result String := do
  match field.storage with
  | .app "bool" [] => return "bool"
  | .app "id" [] => return "[u8; 16]"
  | .app "uint" [.num _] => return "u64"
  | _ => throw s!"unsupported Rust storage for {field.ty}"

/-- Emit one declaration per distinct type. For `a: Sample, b: Sample`
the two roots may have different slot assignments but have exactly
the same fields. The frontend checked both against one declaration. -/
private def declarations (host : Interface) : Result String := do
  unless host.choices.isEmpty do throw "Rust bindings do not yet support enum selectors"
  let mut seen : List String := []
  let mut out := ""
  let mut params := ""
  for (root, ty) in host.params do
    let key ← typeName ty
    params := params ++ s!"    pub {← fieldName root}: {key},\n"
    if seen.contains key then continue
    seen := key :: seen

    -- Work from the closed layout, including unread leaves. Never
    -- turn a nested path like `job.id` into a single Rust identifier.
    let mut fields := ""
    for ((param, part), field) in host.fields do
      if param != root then continue
      if part.contains '.' then throw "Rust bindings need flat records"
      let base ← storageType field
      let mut name := base
      if field.ty != field.storage then
        name ← typeName field.ty
        if !seen.contains name then
          out := out ++ s!"pub struct {name}(pub {base});\n\n"
          seen := name :: seen
      fields := fields ++ s!"    pub {← fieldName part}: {name},\n"
    out := out ++ "pub struct " ++ key ++ " {\n" ++ fields ++ "}\n\n"
  return out ++ "pub struct Inputs {\n" ++ params ++ "}\n\n"

/-- A read at 255 requires 256 slots, so count in Nat. Trailing
unused fields stay in the records but need no space in the VM. -/
private def packed (host : Interface) (table : String) (size : Nat) (pad : String) :
    Result String := do
  let mut items := #[]
  for i in [:size] do
    let some ((root, part), field) := host.slot table i | do
      items := items.push pad
      continue
    let unwrap := if field.ty == field.storage then "" else ".0"
    items := items.push s!"self.{← fieldName root}.{← fieldName part}{unwrap}"
  if items.isEmpty then return "[]"
  let inline := "[" ++ String.intercalate ", " items.toList ++ "]"
  if inline.length ≤ 60 then return inline
  return "[\n            " ++ String.intercalate ",\n            " items.toList ++ ",\n        ]"

/-- Show each instruction byte in hex, as in `Status.program`. At six
columns per byte including punctuation, sixteen bytes and four spaces
fit on one Rust source line. Keep a short program on a single line. -/
private def programLiteral (bytes : List UInt8) : String := Id.run do
  let octets := bytes.map fun b =>
    "0x" ++ String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]
  if bytes.length ≤ 10 then return "&[" ++ String.intercalate ", " octets ++ "]"
  let mut out := "&["
  for (octet, i) in octets.zipIdx do
    out := out ++ (if i % 16 == 0 then "\n    " else " ") ++ octet ++ ","
  return out ++ "\n]"

/-- Assemble once, then specialize those exact bytes. This entry point
takes only source, so a caller cannot attach one checked layout to
another program with the same input counts. -/
def bindings (source : String) : Result String := do
  let checked ← checkNamed source
  let tree ← checked.scalarPolicy
  let some bytes := assemble tree
    | throw "program exceeds 32 stack slots or 1024 instructions"
  let some policy := specialize bytes 1024 | throw "could not specialize compiled entry"
  let host := checked.inputs
  let records ← declarations host

  -- Determine all three lengths from the same loads as the private
  -- predicate. Reject an inconsistent layout before printing arrays.
  let ops := compile policy
  unless ops.all host.coversLoad do throw "unbound load in specialized entry"
  let s := requiredInputs ops
  let flags ← packed host "flag" s.flags "false"
  let words ← packed host "word" s.words "0"
  let ids ← packed host "id" s.ids "[0; 16]"

  -- Keep the VM bytes with the adapter so either backend can use
  -- the very same snapshot. A byte string has no host endianness.
  let mut out := "// Generated by Shikaku. Regenerate with Main.lean bindings.\n"
  out := out ++ s!"// Entry: {host.name}\n\n" ++ records
  out := out ++ "pub const PROGRAM: &[u8] = " ++ programLiteral bytes ++ ";\n\n"
  out := out ++ s!"pub type Tables = ([bool; {s.flags}], [u64; {s.words}], [[u8; 16]; {s.ids}]);\n\n"
  out := out ++ "impl Inputs {\n    pub fn pack(&self) -> Tables {\n"
  out := out ++ s!"        let flags = {flags};\n        let words = {words};\n        let ids = {ids};\n"
  out := out ++ "        (flags, words, ids)\n    }\n\n"
  out := out ++ "    pub fn allowed(&self) -> bool {\n        let (flags, words, ids) = self.pack();\n"
  out := out ++ "        allowed(flags, words, ids)\n    }\n}\n\n"
  return out ++ function policy false

end Shikaku.Rust
