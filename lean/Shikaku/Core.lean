import Std

/-!
# Shikaku expressions

Read `(within word:0 word:1 word:2)` in [grant.shk](../../examples/grant.shk)
as a tree. Each `word` leaf reads one fact supplied by the host. The
`within` node takes the three words and answers a yes/no question. Its
Lean spelling is `.within (.word 0) (.word 1) (.word 2)`.

Both the [core syntax](../../docs/GRAMMAR.md#core-expressions) and
[named predicates](../../docs/TYPES.md#calls-layout-and-erasure) end up
here. A policy is one tree of type `Expr .flag`. There are no calls,
bound variables, or loops left to interpret. `Expr.eval` gives the answer
that [the stack compiler](Compiler.lean) must preserve.
-/

set_option autoImplicit false

namespace Shikaku

/-- The three possible result types after the frontend has checked names.
For example, a job ID and a window ID both reach this layer as `ident`. -/
inductive Ty where
  | flag | word | ident

/-- Only equality is defined on identifiers. Their bytes have no endianness. -/
abbrev Identifier := { bytes : List UInt8 // bytes.length = 16 }

/-- Interpret a type tag as a Lean type. For example, `Ty.Val .word` reduces
to `Nat`. Every `u64` embeds exactly, and the only word results are loads
and literals. Even `within` returns a Boolean, so its intermediate sum
never needs to be stored in a word. -/
abbrev Ty.Val : Ty → Type
  | .flag => Bool
  | .word => Nat
  | .ident => Identifier

/-- A function like `UInt8 → Bool` supplies a Boolean for every possible
slot. Table indices are independent, so `flag:0` and `word:0` can coexist.
The [Rust VM](../../rust/src/lib.rs) takes slices instead. A load beyond
the end of a slice is an error, a case this total model cannot express. -/
structure Facts where
  flags : UInt8 → Bool
  words : UInt8 → Nat
  ids : UInt8 → Identifier

/-- Compare a mathematical sum to one bound. The other orientations
use symmetry of equality or the Boolean complement of an ordering. -/
inductive SumCmp where
  | eq | lt | le

/-- State the specification over naturals. The sum of two machine
words may take 65 bits; only the Boolean goes on the operand stack. -/
def SumCmp.test (op : SumCmp) (a b c : Nat) : Bool :=
  match op with
  | .eq => decide (a + b = c)
  | .lt => decide (a + b < c)
  | .le => decide (a + b ≤ c)

/-- Compare sets of bits. A request for no bits is always contained
and never intersects another set. Neither test returns a new word. -/
inductive BitTest where
  | contains | intersects

/-- The common bits of a grant and a request are their intersection.
Containment means the intersection is the entire request. -/
def BitTest.test (op : BitTest) (a b : Nat) : Bool :=
  match op with
  | .contains => decide (a &&& b = b)
  | .intersects => decide (a &&& b ≠ 0)

/-- Think of an enum whose variants can constrain their own result type.
The index `t` in `Expr t` records that type at each node. For example,
`.lt` requires two `Expr .word` children and produces an `Expr .flag`.
Lean rejects `.lt (.bool true) (.lit 3)` before evaluation even starts. -/
inductive Expr : Ty → Type where
  | bool (b : Bool) : Expr .flag
  | flag (i : UInt8) : Expr .flag
  | word (i : UInt8) : Expr .word
  | ident (i : UInt8) : Expr .ident
  | lit (n : UInt64) : Expr .word
  | not (a : Expr .flag) : Expr .flag
  | and (a b : Expr .flag) : Expr .flag
  | or (a b : Expr .flag) : Expr .flag
  | eqWord (a b : Expr .word) : Expr .flag
  | eqId (a b : Expr .ident) : Expr .flag
  | lt (a b : Expr .word) : Expr .flag
  | le (a b : Expr .word) : Expr .flag
  | bits (op : BitTest) (a b : Expr .word) : Expr .flag
  | within (start width now : Expr .word) : Expr .flag
  | sumCmp (op : SumCmp) (a b c : Expr .word) : Expr .flag

/-- Express an inclusive sum bound with a window test. [Quota](Quota.lean)
proves this expansion agrees with the direct sum comparison. -/
def Expr.sumLe (a b c : UInt8) : Expr .flag :=
  .and (.le (.word a) (.word c))
       (.not (.within (.word a) (.word b) (.word c)))

/-- Evaluate a tree against one set of facts. Lean infers `t` from the tree,
so a comparison returns a `Bool` and its operands already have the types
the comparison needs. No runtime type test or failure case is necessary. -/
def Expr.eval (f : Facts) : {t : Ty} → Expr t → t.Val
  -- A slot index is one byte. A literal denotes a whole word even
  -- when its value has a compact encoding.
  | _, .bool b => b
  | _, .flag i => f.flags i
  | _, .word i => f.words i
  | _, .ident i => f.ids i
  | _, .lit n => n.toNat

  -- Only the truth value matters here. Both children have a value on
  -- total facts. The VM emits both operands even if one decides the answer.
  | _, .not a => !(a.eval f)
  | _, .and a b => a.eval f && b.eval f
  | _, .or a b => a.eval f || b.eval f

  -- Lean's equality and order relations are propositions. decide computes
  -- the Boolean that a parent node such as .and can consume.
  | _, .eqWord a b => decide (a.eval f = b.eval f)
  | _, .eqId a b => decide (a.eval f = b.eval f)
  | _, .lt a b => decide (a.eval f < b.eval f)
  | _, .le a b => decide (a.eval f ≤ b.eval f)
  | _, .bits op a b => op.test (a.eval f) (b.eval f)

  -- The interval includes start and excludes start + width. We can add
  -- without overflow here because both operands are natural numbers.
  | _, .within start width now =>
    decide (start.eval f ≤ now.eval f ∧ now.eval f < start.eval f + width.eval f)
  | _, .sumCmp op a b c => op.test (a.eval f) (b.eval f) (c.eval f)

end Shikaku
