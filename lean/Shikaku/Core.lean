import Std

/-!
# Shikaku expressions

Each expression carries its result type. There is no variable binding or
unbounded iteration: all leaves are literals or indexed facts. A policy
is an expression of type `flag`. The host chooses the meaning of each slot.
-/

set_option autoImplicit false

namespace Shikaku

inductive Ty where
  | flag | word | ident

/-- Only equality is defined on identifiers. Their bytes have no endianness. -/
abbrev Identifier := { bytes : List UInt8 // bytes.length = 16 }

/-- Model unsigned words by naturals. Every u64 embeds exactly, and the
language has no operation producing a word larger than its inputs or literals. -/
abbrev Ty.Val : Ty → Type
  | .flag => Bool
  | .word => Nat
  | .ident => Identifier

/-- Total tables describe the facts available to a successful evaluation.
A host with partial tables must reject any load of an absent slot. -/
structure Facts where
  flags : UInt8 → Bool
  words : UInt8 → Nat
  ids : UInt8 → Identifier

inductive Expr : Ty → Type where
  | bool (b : Bool) : Expr .flag
  | flag (i : UInt8) : Expr .flag
  | word (i : UInt8) : Expr .word
  | ident (i : UInt8) : Expr .ident
  | lit (n : UInt8) : Expr .word
  | not (a : Expr .flag) : Expr .flag
  | and (a b : Expr .flag) : Expr .flag
  | or (a b : Expr .flag) : Expr .flag
  | eqWord (a b : Expr .word) : Expr .flag
  | eqId (a b : Expr .ident) : Expr .flag
  | lt (a b : Expr .word) : Expr .flag
  | le (a b : Expr .word) : Expr .flag
  | within (start width now : Expr .word) : Expr .flag

/-- Source meaning. In particular, the exclusive upper endpoint of a
window is a mathematical sum, even if it exceeds the host's largest word. -/
def Expr.eval (f : Facts) : {t : Ty} → Expr t → t.Val
  | _, .bool b => b
  | _, .flag i => f.flags i
  | _, .word i => f.words i
  | _, .ident i => f.ids i
  | _, .lit n => n.toNat
  | _, .not a => !(a.eval f)
  | _, .and a b => a.eval f && b.eval f
  | _, .or a b => a.eval f || b.eval f
  | _, .eqWord a b => decide (a.eval f = b.eval f)
  | _, .eqId a b => decide (a.eval f = b.eval f)
  | _, .lt a b => decide (a.eval f < b.eval f)
  | _, .le a b => decide (a.eval f ≤ b.eval f)
  | _, .within start width now =>
    decide (start.eval f ≤ now.eval f ∧ now.eval f < start.eval f + width.eval f)

end Shikaku
