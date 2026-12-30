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
def fieldName (key : String) : Result String := do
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
  | .app "bool" [] => return "__shk::primitive::bool"
  | .app "id" [] => return "[__shk::primitive::u8; 16]"
  | .app "uint" [.num _] => return "__shk::primitive::u64"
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
  return coreImport "__shk" ++ out ++ "pub struct Inputs {\n" ++ params ++ "}\n\n"

/-- Read a checked flat field, unwrapping a nominal type only where
the expression needs its scalar representation. The direct backend and
the table packer must use the same spelling for Rust keywords. -/
def access (root part : String) (field : Field) : Result String := do
  let unwrap := if field.ty == field.storage then "" else ".0"
  return s!"self.{← fieldName root}.{← fieldName part}{unwrap}"

/-- A read at 255 requires 256 slots, so count in Nat. Trailing
unused fields stay in the records but need no space in the VM. -/
private def packed (host : Interface) (table : String) (size : Nat) (pad : String) :
    Result String := do
  let mut items := #[]
  for i in [:size] do
    let some ((root, part), field) := host.slot table i | do
      items := items.push pad
      continue
    items := items.push (← access root part field)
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

/-- Name the opcode and, when present, its symbolic selector. The
encoder decides which literals carry extra bytes and supplies all
numeric values, including the comparison and bit-test selectors. -/
private def names (op : Op) (wide : Bool) : String × Option String :=
  match op with
  | .bool b => ("BOOL", some (if b then "TRUE" else "FALSE"))
  | .flag _ => ("FLAG", none)
  | .word _ => ("WORD", none)
  | .ident _ => ("ID", none)
  | .lit _ => (if wide then "CONST64" else "CONST", none)
  | .not => ("NOT", none)
  | .and => ("AND", none)
  | .or => ("OR", none)
  | .eqWord => ("EQ_WORD", none)
  | .eqId => ("EQ_ID", none)
  | .lt => ("LT", none)
  | .le => ("LE", none)
  | .within => ("WITHIN", none)
  | .sumCmp .eq => ("SUM_CMP", some "SUM_EQ")
  | .sumCmp .lt => ("SUM_CMP", some "SUM_LT")
  | .sumCmp .le => ("SUM_CMP", some "SUM_LE")
  | .bits .contains => ("BITS", some "CONTAINS")
  | .bits .intersects => ("BITS", some "INTERSECTS")

/-- Read field names from the same slot map used by the packer. For a
wide literal, show the number beside its eight little-endian bytes. -/
private def annotation (host : Interface) (op : Op) (wide : Bool) : Result String := do
  let (table, index) ← match op with
    | .flag i => pure ("flag", i)
    | .word i => pure ("word", i)
    | .ident i => pure ("id", i)
    | .lit n => return if wide then s!" // {n}" else ""
    | _ => return ""
  let some ((root, part), _) := host.slot table index.toNat
    | throw "unbound load in compiled program"
  return s!" // {root}.{part}"

/-- Keep the instruction listing usable directly by the VM. Each
instruction occupies one source line, including any trailing bytes.
Scope the constants inside PROGRAM so they cannot shadow host types. -/
private def listing (host : Interface) (ops : List Op) (bytes : List UInt8) : Result String := do
  let header := serialize []
  unless header ++ ops.flatMap Op.encode == bytes do
    throw "instruction listing differs from assembled bytes"
  let magic := header.map fun b =>
    let c := Char.ofNat b.toNat
    if c.isAlpha then s!"b'{c}'" else toString b
  let mut body := "        " ++ String.intercalate ", " magic ++ ", // scalar program\n"
  let mut symbols : List (String × UInt8) := []
  for op in ops do
    let tag :: arg :: extra := op.encode | throw "missing opcode or operand"
    let wide := !extra.isEmpty
    let (name, selector) := names op wide

    -- Give each referenced symbol exactly one definition. Reject a
    -- spelling that would silently change a byte in a later instruction.
    for (key, value) in (name, tag) :: selector.toList.map (·, arg) do
      if let some seen := symbols.lookup key then
        unless seen == value do throw s!"conflicting byte values for {key}"
      else
        symbols := (key, value) :: symbols
    let parts := name :: selector.getD (toString arg) :: extra.map toString
    body := body ++ "        " ++ String.intercalate ", " parts ++ "," ++
      (← annotation host op wide) ++ "\n"

  -- The listing can also be compiled separately from the adapter.
  let mut out := coreImport "__shk_op" ++ "// Keep each instruction and its operands on one line.\n#[rustfmt::skip]\n"
  out := out ++ "pub const PROGRAM: &[__shk_op::primitive::u8] = {\n"
  for (key, value) in symbols.reverse do
    out := out ++ s!"    const {key}: __shk_op::primitive::u8 = {value};\n"
  return out ++ "\n    &[\n" ++ body ++ "    ]\n};\n"

/-- Both Rust backends start with the same checked interface, bytes,
and specialized expression. Keep the original tree for opcode listings. -/
structure Prepared where
  host : Interface
  records : String
  tree : Expr .flag
  bytes : List UInt8
  policy : Expr .flag
  shape : InputShape

/-- Assemble and specialize one checked entry. Verify that each
remaining load can be resolved to a field of that same entry. -/
def prepare (source : String) : Result Prepared := do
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
  return ⟨host, records, tree, bytes, policy, requiredInputs ops⟩

/-- Emit an independent VM fixture for differential tests. The
listing describes the original instructions, before specialization. -/
def Prepared.opcodes (p : Prepared) : Result String := do
  let banner := s!"// Generated by Shikaku.\n// Entry: {p.host.name}\n\n"
  return banner ++ (← listing p.host (compile p.tree) p.bytes)

/-- Print the table adapter and its bytecode, optionally splitting
the instructions into a second file. -/
private def generate (source : String) (stem : Option String) : Result (String × String) := do
  let prepared ← prepare source
  let ⟨host, records, _, bytes, policy, s⟩ := prepared
  let flags ← packed host "flag" s.flags "false"
  let words ← packed host "word" s.words "0"
  let ids ← packed host "id" s.ids "[0; 16]"

  -- Flag and word comparisons work in a Rust 1.85 constant. ID equality
  -- calls the array's PartialEq implementation, which requires a runtime
  -- decision. An unused ID field never reaches the specialized program.
  let isConst := s.ids == 0
  let method := if isConst then "pub const fn " else "pub fn "

  -- The standalone CLI emits a single file. For split bindings, list
  -- the original instructions in a sibling Rust file so reviewers can
  -- compare the checked source with the exact sequence fed to the VM.
  let mut out := ""
  let mut program := ""
  if let some name := stem then
    let banner := s!"// Generated by Shikaku.\n// Entry: {host.name}\n\n"
    out := banner ++ records ++ s!"__shk::include!(\"{name}_program.rs\");\n\n"
    program ← prepared.opcodes
  else
    out := "// Generated by Shikaku. Regenerate with Main.lean bindings.\n"
    out := out ++ s!"// Entry: {host.name}\n\n" ++ records
    out := out ++ "pub const PROGRAM: &[__shk::primitive::u8] = " ++ programLiteral bytes ++ ";\n\n"
  out := out ++ "pub type Tables = (\n" ++
    s!"    [__shk::primitive::bool; {s.flags}],\n    [__shk::primitive::u64; {s.words}],\n" ++
    s!"    [[__shk::primitive::u8; 16]; {s.ids}],\n);\n\n"
  out := out ++ "impl Inputs {\n    " ++ method ++ "pack(&self) -> Tables {\n"
  out := out ++ s!"        let flags = {flags};\n        let words = {words};\n        let ids = {ids};\n"
  out := out ++ "        (flags, words, ids)\n    }\n\n"
  out := out ++ "    " ++ method ++ "allowed(&self) -> __shk::primitive::bool {\n" ++
    "        let (flags, words, ids) = self.pack();\n"
  out := out ++ "        allowed(flags, words, ids)\n    }\n}\n\n"
  return (out ++ function policy false isConst, program)

/-- A standalone Rust module including the serialized program. -/
def bindings (source : String) : Result String :=
  (generate source none).map Prod.fst

/-- Emit a module and a separate instruction listing. Restrict the
file stem before quoting it in Rust or using it as a path component. -/
def splitBindings (source stem : String) : Result (List (String × String)) := do
  unless !stem.isEmpty && stem.toList.all (fun c => c.isAlpha || c.isDigit || c == '_') do
    throw "expected a Rust module name"
  let (rust, program) ← generate source (some stem)
  return [(stem ++ ".rs", rust), (stem ++ "_program.rs", program)]

end Shikaku.Rust
