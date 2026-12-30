import Shikaku.Codegen

/-!
# Rust output for a fixed policy

Compare `live` in [status.shk](../../examples/status.shk) with the first
two bindings in [the generated function](../../rust/tests/fixtures/status.rs).
The `entry` block maps `facts.bound` to flag 0 and `facts.revoked` to flag 1.
By the time we reach this printer the names have disappeared. We emit
`!flags[1]` as `v0`, then `flags[0] && v0` as `v1`. Only fixed names, slot
numbers, temporary numbers, and literal values enter the output.

[Specialization](Specialize.lean) proves that evaluating the remaining
Lean expression agrees with the VM. Translating that expression into a
Rust function is a separate step. See the [audit guide](../../docs/AUDIT.md#check-the-generated-rust)
for how to regenerate the fixture and compare the two Rust paths for
that particular program.
-/

set_option autoImplicit false

namespace Shikaku.Rust

/-- State shared across a traversal. `lines[i]` holds the right-hand side that computes `vi`.
Read `StateM Body String` below like a Rust helper that takes `&mut Body`
and returns a `String`. Lean passes the updated state to the next action. -/
private structure Body where
  isConst : Bool := false
  needsWide : Bool := false
  lines : Array String := #[]

/-- `include!` places the generated items in the host's namespace.
Even `::core` can name the host after `extern crate self as core`.
Import the actual library once per generated module. Distinct aliases
let the named and table predicates share a scope in differential tests. -/
def coreImport (name : String) : String :=
  s!"extern crate core as {name};\n\n"

/-- Resolve the widening type and conversion through that library.
A host alias or a trait with another `from` must not affect the sum. -/
def wideImports (isConst : Bool) (lib : String := "__shk") : String :=
  if isConst then s!"use self::{lib}::primitive::u128;"
  else "use self::" ++ lib ++ "::{convert::From, primitive::u128};"

/-- Rust 1.85 cannot call `From::from` during constant evaluation.
Every operand here is a `u64`, so the cast to `u128` only adds zero
bits. Parentheses keep a following `<` from starting a type argument. -/
private def widening : StateM Body (String → String) := do
  modify fun b => { b with needsWide := true }
  if (← get).isConst then return fun word => s!"({word} as u128)"
  return fun word => s!"<u128 as From<_>>::from({word})"

/-- Name each intermediate result so even a long chain of operations
produces flat Rust. Line i can only mention earlier temporaries. -/
private def save (rhs : String) : StateM Body String := do
  let i := (← get).lines.size
  modify fun b => { b with lines := b.lines.push rhs }
  return s!"v{i}"

/-- Return the Rust operand for a subtree. A leaf is already an operand.
For an operation we first lower its children, then save the calculation
and return the name of its result. -/
private def lower : {t : Ty} → Expr t → StateM Body String
  | _, .bool b => pure (toString b)
  | _, .lit n => pure s!"{n}u64"

  -- [Codegen.lean](Codegen.lean) sizes all three arrays before the
  -- caller supplies facts. Each slot becomes a constant array index.
  | _, .flag i => pure s!"flags[{i}]"
  | _, .word i => pure s!"words[{i}]"
  | _, .ident i => pure s!"ids[{i}]"

  -- Rust can skip the right operand of && or ||. The VM visits both.
  -- Every load here is in bounds by the input array lengths, and the
  -- expressions are pure and total. Skipping one cannot hide a missing
  -- input error as it could with the interpreter's variable-length slices.
  | _, .not a => do save s!"!{← lower a}"
  | _, .and a b => do save s!"{← lower a} && {← lower b}"
  | _, .or a b => do save s!"{← lower a} || {← lower b}"
  | _, .eqWord a b => do save s!"{← lower a} == {← lower b}"
  | _, .eqId a b => do save s!"{← lower a} == {← lower b}"
  | _, .lt a b => do save s!"{← lower a} < {← lower b}"
  | _, .le a b => do save s!"{← lower a} <= {← lower b}"
  | _, .bits op a b => do
    -- Compare the common bits with the whole mask (all) or zero (any).
    let value ← lower a
    let mask ← lower b
    let common ← save s!"{value} & {mask}"
    match op with
    | .contains => save s!"{common} == {mask}"
    | .intersects => save s!"{common} != 0"

  | _, .sumCmp op a b c => do
    -- A sum of two u64 values needs at most 65 bits. Widen both
    -- inputs separately, then compare the exact sum to the bound.
    let wide ← widening
    let total ← save s!"{wide (← lower a)} + {wide (← lower b)}"
    let cmp := match op with | .eq => "==" | .lt => "<" | .le => "<="
    save s!"{total} {cmp} {wide (← lower c)}"

  | _, .within a b c => do
    -- In ticks, the interval includes start and excludes start + width.
    -- The start and current tick each appear twice in the calculation.
    let start ← lower a
    let width ← lower b
    let now ← lower c

    -- Two u64 inputs can sum to 2 * (2^64 - 1) = 2^65 - 2. Widen
    -- before adding to preserve the exact endpoint from `Expr.eval`.
    -- Compare with `validAt64` in [Time.lean](Time.lean), which computes
    -- the same answer using only the age in a single machine word.
    let wide ← widening
    let stop ← save s!"{wide start} + {wide width}"
    save s!"{start} <= {now} && {wide now} < {stop}"

/-- Keep a position for each table in the calling convention. Prefix an
unused parameter with `_` so the generated Rust compiles without an
unused-variable warning. -/
private def param (name ty : String) (size : Nat) : String :=
  let arg := if size == 0 then "_" ++ name else name
  s!"{arg}: [{ty}; {size}]"

/-- Emit the decision over raw tables. Only the bytecode-only command
exposes this function. [Named bindings](Bindings.lean) keep it private
and expose a method on the typed inputs instead. -/
def function (p : Expr .flag) (expose : Bool) (isConst : Bool := false) : String := Id.run do
  -- Rust presents each table directly, without packing flags or IDs.
  let shape := inputs p
  let (answer, body) := (lower p).run { isConst }
  -- Named bindings already imported core for their record fields.
  let lib := if expose then "__shk_eval" else "__shk"
  let args := String.intercalate ",\n    "
    [param "flags" s!"{lib}::primitive::bool" shape.flags,
     param "words" s!"{lib}::primitive::u64" shape.words,
     param "ids" s!"[{lib}::primitive::u8; 16]" shape.ids]
  let mut out := if expose then coreImport lib ++ "pub " else ""
  if isConst then out := out ++ "const "
  out := out ++ s!"fn allowed(\n    {args},\n) -> {lib}::primitive::bool " ++ "{\n"
  if body.needsWide then out := out ++ s!"    {wideImports isConst lib}\n"

  -- Every line except the last names an intermediate calculation.
  -- `pop` gives that prefix without modifying the original array.
  for (line, i) in body.lines.pop.zipIdx do
    out := out ++ s!"    let v{i} = {line};\n"

  -- Use the last right-hand side as the function's tail expression.
  -- A lone flag or Boolean literal saved no lines, so `getD` supplies
  -- the operand itself in that case.
  return out ++ "    " ++ body.lines.back?.getD answer ++ "\n}\n"

/-- Emit a standalone predicate when only bytecode is available. -/
def render (p : Expr .flag) : String :=
  "// Generated by Shikaku. Regenerate with Main.lean specialize.\n" ++ function p true

end Shikaku.Rust
