import Shikaku.Compiler

/-!
# From a typed predicate to Shikaku v0.1 bytecode

Follow [grant.shk](../../examples/grant.shk) through the
[compiler](Compiler.lean). It loads three words, then asks whether the
third lies in the window described by the first two. [Grant.lean](Grant.lean)
pins the resulting twelve bytes. Read them in hex, from left to right.

* `53 48 4b 01` is ASCII SHK followed by the fixed marker `0x01`.
* `02 00 02 01 02 02` loads the start, lifetime, and current tick.
* `0c 00` applies `within`. The stack has grown from zero to three words
  and now holds one flag. The caller pays for four instructions.

There are three distinct questions. Can we decode the bytes into instructions?
Do they fit the resource limits? Will the instructions consume the right
types and leave one flag? `execute` answers all three. For example, a file
containing just the header and `0c 00` decodes and fits, but has no operands.

See the [opcode table](../../docs/GRAMMAR.md#bytecode), the proof for
[arbitrary input bytes](Validation.lean), and the independent
[Rust interpreter](../../rust/src/lib.rs).
-/

set_option autoImplicit false

namespace Shikaku

/-- The pair is (opcode, operand), like a Rust `(u8, u8)`. Even operations
that take all inputs from the stack reserve a zero operand byte. -/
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

/-- Match both bytes. For example, `(0, 2)` is an invalid Boolean and
`(5, 1)` is an invalid negation. Neither silently becomes a valid instruction. -/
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

/-- Decoding an encoded instruction recovers it, including its operand. -/
theorem Op.roundtrip (i : Op) : decode i.encode.1 i.encode.2 = some i := by
  -- Split the instruction enum into variants. Only the Boolean encoder
  -- branches on its argument. Once we know that bit, both sides reduce
  -- to the same term, which is exactly what `rfl` checks.
  cases i with
  | bool b => cases b <;> rfl
  | _ => rfl

/-- Write each pair in execution order. `.1` and `.2` project the two
fields of a Lean pair, like `.0` and `.1` on a Rust tuple. -/
def encodeBody : List Op → List UInt8
  | [] => []
  | op :: rest => op.encode.1 :: op.encode.2 :: encodeBody rest

/-- The empty suffix ends a complete stream. A lone byte is a truncated
instruction. Either failed decode in the last branch propagates `none`
through `←`, like `?` in a Rust function returning `Option`. -/
def decodeBody : List UInt8 → Option (List Op)
  | [] => some []
  | [_] => none
  | op :: arg :: rest => do
    let i ← Op.decode op arg
    return i :: (← decodeBody rest)

/-- A program of N instructions occupies exactly `4 + 2*N` bytes. -/
def serialize (ops : List Op) : List UInt8 := [0x53, 0x48, 0x4b, 1] ++ encodeBody ops

/-- Match the fixed header. The marker does not encode the crate version. -/
def deserialize : List UInt8 → Option (List Op)
  | 0x53 :: 0x48 :: 0x4b :: 1 :: body => decodeBody body
  | _ => none

/-- Serialization preserves any instruction list, even one that would
underflow the stack. This is a claim about representation alone. -/
theorem roundtrip (ops : List Op) : deserialize (serialize ops) = some ops := by
  -- The known header reduces away. For the remaining list, recover the
  -- first pair with `Op.roundtrip` and the entire suffix with `ih`,
  -- the induction hypothesis for the shorter list.
  change decodeBody (encodeBody ops) = some ops
  induction ops with
  | nil => rfl
  | cons op rest ih => simp [encodeBody, decodeBody, Op.roundtrip, ih]

/-- Track the number `n` of live values before each instruction. This
checks only the upper bound. Subtraction on `Nat` stops at zero, so an
empty stack can pass this check and still fail in `step`. -/
def fitsStack : List Op → Nat → Bool
  | [], _ => true
  | op :: rest, n =>
    -- Every operation pushes one result. After taking k operands, the
    -- new depth is n + 1 - k on a well-formed stack. Loads take none,
    -- `not` takes one, `within` takes three, and the rest take two.
    let next := match op with
      | .bool _ | .flag _ | .word _ | .ident _ | .lit _ => n + 1
      | .not => n
      | .within => n - 2
      | _ => n - 1

    -- Check every prefix. The final depth alone misses peaks such as
    -- the three live words just before the grant's window test.
    decide (next ≤ 32) && fitsStack rest next

/-- The format limits total work to 1,024 instructions and scratch space
to 32 values. The caller can separately choose a smaller execution budget. -/
def fits (ops : List Op) : Bool := decide (ops.length ≤ 1024) && fitsStack ops 0

/-- Produce bytes only for policies admitted by the v0.1 resource limits. -/
def assemble (p : Expr .flag) : Option (List UInt8) :=
  let ops := compile p
  if fits ops then some (serialize ops) else none

/-- Reference execution with a value at every possible fact index.
`some false` means the predicate ran and denied the request. `none` means
there was no decision. Rust can additionally encounter a missing input. -/
def execute (f : Facts) (bytes : List UInt8) (budget : Nat) : Option Bool := do
  -- Every instruction executes exactly once in a successful run, so
  -- the program's cost is known before reading any facts.
  let ops ← deserialize bytes
  guard (fits ops && decide (ops.length ≤ budget))

  -- Pattern matching the whole stack rejects extra values underneath
  -- an otherwise valid flag as well as a failed run or wrong result type.
  let [.flag result] ← run f ops [] | none
  return result

/-- With sufficient budget, executing the bytes produced by a successful
assembly returns exactly the result of the source predicate. -/
theorem bytecode_correct (f : Facts) (p : Expr .flag) (bytes : List UInt8) (budget : Nat)
    (built : assemble p = some bytes) (enough : (compile p).length ≤ budget) :
    execute f bytes budget = some (p.eval f) := by
  -- Unpack the successful assembly. Splitting its conditional gives us
  -- the resource check `h` on the branch that produced bytes.
  simp only [assemble] at built
  split at built
  next h =>
    -- Substitute the actual serialization for `bytes`. The decoder now
    -- cancels the encoder, the two cost checks pass, and `compile_correct`
    -- supplies the one-element stack containing the predicate's value.
    cases built
    simp [execute, roundtrip, h, enough, compile_correct, guard]

  -- The other branch would require `none = some bytes`.
  next => contradiction

end Shikaku
