import Shikaku.Bindings

/-!
# Can a Rust reader see which field satisfies a requirement?

For `q.used + q.request <= q.limit`, print the three field accesses
directly. A reviewer can then check both the operand order and the
widening. The generated module needs only Rust's primitive types.

[Preparation](Bindings.lean) still checks the named entry, assembles it,
and specializes the resulting bytes. Only the checked expression and
its field map reach this printer. [Specialization](Specialize.lean)
proves a property of that expression. Checking the emitted Rust against
the VM is a separate obligation for each generated module.
-/

set_option autoImplicit false

namespace Shikaku.Rust
open Surface

namespace Aot

/-- Higher numbers bind more tightly. Fields and literals need no
parentheses. Keep comparisons together under negation, and disjunctions
together under conjunction. -/
private structure Term where
  code : String
  precedence : Nat := 4

private def Term.under (t : Term) (outer : Nat) : String :=
  if t.precedence < outer then "(" ++ t.code ++ ")" else t.code

/-- Reuse the same widened sum across comparisons. Check long Boolean
subexpressions in locals to bound the nesting Rust has to parse. All
loads are total, and the only addition is exact in 128 bits. Therefore
evaluating a local eagerly cannot introduce a new failure. -/
private structure Body where
  sums : Array String := #[]
  conditions : Array String := #[]

private abbrev Print := StateT Body (Except String)

private def load (host : Interface) (table : String) (i : UInt8) : Print Term := do
  let some ((root, part), field) := host.slot table i.toNat
    | throw s!"missing field for {table}:{i}"
  return { code := ← access root part field }

/-- Widen each addend before addition. Two full u64 values sum to
at most 2^65 - 2. The casts also work in Rust 1.85 const functions. -/
private def sum (a b : Term) : Print String := do
  let rhs := s!"({a.code} as u128) + ({b.code} as u128)"
  let sums := (← get).sums
  let i := sums.idxOf rhs
  if i == sums.size then modify fun s => { s with sums := sums.push rhs }
  return if i == 0 then "sum" else s!"sum{i}"

/-- A fixed width keeps long runs of operators from producing one
deep Rust expression. Never split a field name or a numeric literal. -/
private def keep (t : Term) : Print Term := do
  if t.code.length ≤ 78 then return t
  let i := (← get).conditions.size
  modify fun s => { s with conditions := s.conditions.push t.code }
  return { code := s!"condition{i}" }

private def logic (op : String) (prec : Nat) (a b : Term) : Print Term :=
  keep ⟨s!"{a.under prec} {op} {b.under prec}", prec⟩

private def compareTerms (op : String) (a b : Term) : Term :=
  ⟨s!"{a.code} {op} {b.code}", 3⟩

/-- Word literals can take their widened type directly. A field must
be widened explicitly, even when it holds a narrow unsigned integer. -/
private def wideBound (x : Expr .word) (t : Term) : String :=
  match x with
  | .lit n => s!"{n}u128"
  | _ => t.code ++ " as u128"

/-- The half-open window uses two comparisons. Keep them together
under a disjunction or negation, or print both at the top level. -/
private def window (start width now : Term) : Print (Term × Term) := do
  let stop ← sum start width
  return (compareTerms "<=" start now, ⟨s!"({now.code} as u128) < {stop}", 3⟩)

/-- Word and identifier operands are always leaves of the scalar
grammar. Only Boolean expressions can contain nested operators. -/
private def render (host : Interface) : {t : Ty} → Expr t → Print Term
  | _, .bool x => pure { code := toString x }
  | _, .lit n => pure { code := s!"{n}u64" }
  | _, .flag i => load host "flag" i
  | _, .word i => load host "word" i
  | _, .ident i => load host "id" i
  | _, .not (.eqWord a b) | _, .not (.eqId a b) => do
    return compareTerms "!=" (← render host a) (← render host b)
  | _, .not (.bits .intersects a b) => do
    return ⟨s!"{(← render host a).code} & {(← render host b).code} == 0", 3⟩
  | _, .not (.sumCmp .lt a b c) => do
    let total ← sum (← render host a) (← render host b)
    return ⟨s!"{total} >= {wideBound c (← render host c)}", 3⟩
  | _, .not a => do keep { code := "!" ++ (← render host a).under 4 }
  | _, .and a b => do logic "&&" 2 (← render host a) (← render host b)
  | _, .or a b => do logic "||" 1 (← render host a) (← render host b)
  | _, .eqWord a b | _, .eqId a b => do
    return compareTerms "==" (← render host a) (← render host b)
  | _, .lt a b => do return compareTerms "<" (← render host a) (← render host b)
  | _, .le a b => do return compareTerms "<=" (← render host a) (← render host b)
  | _, .bits op a b => do
    let value := (← render host a).code
    let mask := (← render host b).code
    let common := s!"{value} & {mask}"
    return match op with
      | .contains => ⟨s!"{common} == {mask}", 3⟩
      | .intersects => ⟨s!"{common} != 0", 3⟩
  | _, .sumCmp op a b c => do
    let total ← sum (← render host a) (← render host b)
    let bound := wideBound c (← render host c)
    let cmp := match op with | .eq => "==" | .lt => "<" | .le => "<="
    return ⟨s!"{total} {cmp} {bound}", 3⟩
  | _, .within a b c => do
    let (lo, hi) ← window (← render host a) (← render host b) (← render host c)
    logic "&&" 2 lo hi

/-- Display each top-level conjunction as a separate requirement.
Keep disjunctions intact so a condition cannot escape its branch. -/
private def clauses (host : Interface) : Expr .flag → Print (List Term)
  | .and a b => do return (← clauses host a) ++ (← clauses host b)
  | .within a b c => do
    let (lo, hi) ← window (← render host a) (← render host b) (← render host c)
    return [lo, hi]
  | p => do return [← render host p]

def methodBody (host : Interface) (policy : Expr .flag) : Except String String := do
  let (terms, body) ← (clauses host policy).run {}
  let mut out := ""
  if !body.sums.isEmpty then out := s!"        {wideImports true}\n"
  for (rhs, i) in body.sums.toList.zipIdx do
    let name := if i == 0 then "sum" else s!"sum{i}"
    out := out ++ s!"        let {name} = {rhs};\n"
  for (rhs, i) in body.conditions.toList.zipIdx do
    out := out ++ s!"        let condition{i} = {rhs};\n"
  let parts := terms.map (·.under (if terms.length > 1 then 2 else 0))
  let line := String.intercalate " && " parts
  let result := if line.length ≤ 92 then line else String.intercalate "\n            && " parts
  return out ++ "        " ++ result ++ "\n"

end Aot

/-- Emit just the typed input records and a method named for the
entry predicate. Comparing arrays uses PartialEq, which Rust 1.85
cannot call in a const function. Unread identifiers do not count. -/
def Prepared.aot (p : Prepared) : Except String String := do
  let name ← fieldName p.host.name
  let method := if p.shape.ids == 0 then "pub const fn " else "pub fn "
  let body ← Aot.methodBody p.host p.policy
  return "// Generated by Shikaku. Regenerate with Main.lean aot.\n\n" ++
    p.records ++ "impl Inputs {\n    " ++ method ++ name ++ "(&self) -> ::core::primitive::bool {\n" ++
    body ++ "    }\n}\n"

/-- Compile a named entry to a standalone Rust module. -/
def aot (source : String) : Except String String := do
  (← prepare source).aot

end Shikaku.Rust
