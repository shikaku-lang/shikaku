import Shikaku.Compiler

/-!
# The v1 wire format

The header is ASCII SHK followed by the version byte. Every instruction
has a one-byte opcode and a one-byte operand. Reserved operands must be zero.
Theorems below relate a list of bytes, not just a list of instructions,
to the value of the typed expression.
-/

set_option autoImplicit false

namespace Shikaku

def Op.encode : Op → UInt8 × UInt8
  | .bool b => (0, if b then 1 else 0)
  | .flag i => (1, i)
  | .word i => (2, i)
  | .ident i => (3, i)
  | .lit n => (4, n)
  | .not => (5, 0)
  | .and => (6, 0)
  | .or => (7, 0)
  | .eqWord => (8, 0)
  | .eqId => (9, 0)
  | .lt => (10, 0)
  | .le => (11, 0)
  | .within => (12, 0)

def Op.decode : UInt8 → UInt8 → Option Op
  | 0, 0 => some (.bool false)
  | 0, 1 => some (.bool true)
  | 1, i => some (.flag i)
  | 2, i => some (.word i)
  | 3, i => some (.ident i)
  | 4, n => some (.lit n)
  | 5, 0 => some .not
  | 6, 0 => some .and
  | 7, 0 => some .or
  | 8, 0 => some .eqWord
  | 9, 0 => some .eqId
  | 10, 0 => some .lt
  | 11, 0 => some .le
  | 12, 0 => some .within
  | _, _ => none

theorem Op.roundtrip (i : Op) : decode i.encode.1 i.encode.2 = some i := by
  cases i with
  | bool b => cases b <;> rfl
  | _ => rfl

def encodeBody : List Op → List UInt8
  | [] => []
  | op :: rest => op.encode.1 :: op.encode.2 :: encodeBody rest

def decodeBody : List UInt8 → Option (List Op)
  | [] => some []
  | [_] => none
  | op :: arg :: rest => do
    let i ← Op.decode op arg
    return i :: (← decodeBody rest)

def serialize (ops : List Op) : List UInt8 := [0x53, 0x48, 0x4b, 1] ++ encodeBody ops

def deserialize : List UInt8 → Option (List Op)
  | 0x53 :: 0x48 :: 0x4b :: 1 :: body => decodeBody body
  | _ => none

theorem roundtrip (ops : List Op) : deserialize (serialize ops) = some ops := by
  change decodeBody (encodeBody ops) = some ops
  induction ops with
  | nil => rfl
  | cons op rest ih => simp [encodeBody, decodeBody, Op.roundtrip, ih]

/-- Track the number of live values after consuming each instruction.
Underflow and type errors are rejected separately by `step`. -/
def fitsStack : List Op → Nat → Bool
  | [], _ => true
  | op :: rest, n =>
    let next := match op with
      | .bool _ | .flag _ | .word _ | .ident _ | .lit _ => n + 1
      | .not => n
      | .within => n - 2
      | _ => n - 1
    decide (next ≤ 32) && fitsStack rest next

def fits (ops : List Op) : Bool := decide (ops.length ≤ 1024) && fitsStack ops 0

/-- Produce bytes only for policies admitted by the v1 resource limits. -/
def assemble (p : Expr .flag) : Option (List UInt8) :=
  let ops := compile p
  if fits ops then some (serialize ops) else none

/-- Reference execution for total inputs. Reject malformed encodings,
insufficient budget, and anything but a single Boolean result. -/
def execute (f : Facts) (bytes : List UInt8) (budget : Nat) : Option Bool := do
  let ops ← deserialize bytes
  guard (fits ops && decide (ops.length ≤ budget))
  let [.flag result] ← run f ops [] | none
  return result

/-- With sufficient budget, executing the bytes produced by a successful
assembly returns exactly the result of the source predicate. -/
theorem bytecode_correct (f : Facts) (p : Expr .flag) (bytes : List UInt8) (budget : Nat)
    (built : assemble p = some bytes) (enough : (compile p).length ≤ budget) :
    execute f bytes budget = some (p.eval f) := by
  simp only [assemble] at built
  split at built
  next h =>
    cases built
    simp [execute, roundtrip, h, enough, compile_correct, guard]
  next => contradiction

end Shikaku
