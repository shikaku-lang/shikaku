import Shikaku.Codegen

/-!
# How does a fixed policy become a WebAssembly function?

For [grant.shk](../../examples/grant.shk), the host calls
`allowed(10, 30, 39)` and gets 1. The three words become parameters
0, 1, and 2. At tick 40, the age is 30 and the same function returns 0.

Start with the typed tree from [specialization](Specialize.lean).
Select a straight-line sequence of integer instructions, then encode it
as a standalone Core 1 module. The [guide](../../docs/WASM.md) describes
the calling convention, tests, and remaining proof obligations.
-/

set_option autoImplicit false

namespace Shikaku.Wasm

/-- Pack 32 consecutive flags in each i32. Round up even if the last
group contains only one bit. The empty table needs no parameters. -/
def flagParams (s : InputShape) : Nat := (s.flags + 31) / 32

/-- The entire instruction vocabulary, excluding the fixed function end.
In particular there are no calls, memory operations, jumps, or signed
comparisons. Both constants are nonnegative and fit in a byte. -/
private inductive Instr where
  | get (index : Nat)
  | const32 (n : UInt8)
  | const64 (n : UInt8)
  | eqz32 | and32 | or32 | shrU32
  | eq64 | ltU64 | leU64 | sub64

/-- The typed tree also tells us how much code a subtree needs.
A word takes a single instruction. An ID is a pair of consecutive
parameters, so we need only its first index. A flag can involve a
whole calculation. As in [the compiler](Compiler.lean), prepend that
calculation to a continuation instead of copying instruction lists. -/
private abbrev Operand : Ty → Type
  | .word => Instr
  | .ident => Nat
  | .flag => List Instr → List Instr

/-- Lowering follows the structure of the tree, including the result
type of each node. Every flag case leaves a canonical i32 Boolean,
so bitwise AND and OR implement logical conjunction and disjunction. -/
private def lower (s : InputShape) : {t : Ty} → Expr t → Operand t
  -- Word zero follows the last packed flag group. ID zero follows
  -- the last word, and advancing i IDs skips 2*i parameters.
  | _, .lit n => .const64 n
  | _, .word i => .get (flagParams s + i.toNat)
  | _, .ident i => flagParams s + s.words + 2 * i.toNat
  | _, .bool b => fun k => .const32 (if b then 1 else 0) :: k
  | _, .flag i => fun k =>
    -- Division chooses the group; the remainder selects its bit.
    -- Shift it to bit zero and discard all the higher bits.
    .get (i.toNat / 32) :: .const32 (i % 32) :: .shrU32 :: .const32 1 :: .and32 :: k
  | _, .not a => fun k => lower s a (.eqz32 :: k)
  | _, .and a b => fun k => lower s a (lower s b (.and32 :: k))
  | _, .or a b => fun k => lower s a (lower s b (.or32 :: k))
  | _, .eqWord a b => fun k => lower s a :: lower s b :: .eq64 :: k
  | _, .lt a b => fun k => lower s a :: lower s b :: .ltU64 :: k
  | _, .le a b => fun k => lower s a :: lower s b :: .leU64 :: k
  | _, .eqId a b => fun k =>
    -- Both halves must agree. Comparing just the first would make
    -- two identifiers differing only in byte 15 indistinguishable.
    let i := lower s a
    let j := lower s b
    .get i :: .get j :: .eq64 :: .get (i + 1) :: .get (j + 1) :: .eq64 :: .and32 :: k
  | _, .within start width now => fun k =>
    -- Keep start <= now below the age calculation on the operand stack.
    -- Wasm subtraction wraps. Before the start the first result masks
    -- that wrapped age; otherwise the difference fits exactly.
    lower s start :: lower s now :: .leU64 ::
      lower s now :: lower s start :: .sub64 :: lower s width :: .ltU64 :: .and32 :: k

/-- The eager machine-word test above agrees with the unbounded interval
on all triples. This is an arithmetic lemma, not a proof of the encoder
or of Wasm instruction semantics. -/
theorem within_eq (start width now : UInt64) :
    (decide (start ≤ now) && decide (now - start < width)) =
      decide (start.toNat ≤ now.toNat ∧ now.toNat < start.toNat + width.toNat) := by
  -- Replace the interval by the existing guarded subtraction theorem.
  -- The only remaining difference is whether subtraction is eager.
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← validAt_iff, ← validAt64_eq]
  by_cases h : start ≤ now <;> simp [validAt64, h]

/-! ## Binary encoding

See [WebAssembly Core 1, sections 5.1-5.5](https://www.w3.org/TR/wasm-core-1/#binary-format).
Only the integer instructions below and four sections are needed.
-/

/-- Unsigned LEB128 for sizes, counts, and parameter indices. Each byte
carries seven low bits. Bit 7 announces another group. -/
private def unsigned (n : Nat) : List UInt8 :=
  -- Each continuation strictly decreases a positive remainder, so
  -- n continuations suffice. Structural recursion on this loose bound
  -- lets the kernel compute concrete encodings directly.
  groups n n
where
  groups : Nat → Nat → List UInt8
    | 0, value => [value.toUInt8]
    | left + 1, value =>
      if value < 128 then [value.toUInt8]
      else (128 + value % 128).toUInt8 :: groups left (value / 128)

/-- Wasm constants instead take *signed* LEB128. A final byte with bit
6 set means negative, so 64 needs 0xc0 0x00, not 0x40. All our values
are in 0..255, hence a second group of at most 1 always suffices. -/
private def positive (n : UInt8) : List UInt8 :=
  if n < 64 then [n] else [128 + n % 128, n / 128]

/-- Core 1 sections 5.4.3 and 5.4.5: local access and numeric instructions.
The opcode determines which kind of immediate, if any, follows it. -/
private def encode : Instr → List UInt8
  | .get i => 0x20 :: unsigned i
  | .const32 n => 0x41 :: positive n
  | .const64 n => 0x42 :: positive n
  | .eqz32 => [0x45]
  | .and32 => [0x71]
  | .or32 => [0x72]
  | .shrU32 => [0x76]
  | .eq64 => [0x51]
  | .ltU64 => [0x54]
  | .leU64 => [0x58]
  | .sub64 => [0x7d]

/-- A section or function body's length excludes the length itself. -/
private def sized (bytes : List UInt8) : List UInt8 := unsigned bytes.length ++ bytes

/-- Emit one function, `allowed`, with no imports or mutable state.
The argument types alone do not distinguish words from ID halves.
Use the same [input shape](Codegen.lean) as the Rust generator. -/
def render (p : Expr .flag) : ByteArray := Id.run do
  let s := inputs p

  -- The type section contains one function type (0x60). The input
  -- vector counts parameters, not bytes. One i32 is the only result.
  let params := List.replicate (flagParams s) 0x7f ++
    List.replicate (s.words + 2 * s.ids) (0x7e : UInt8)
  let types := [1, 0x60] ++ sized params ++ [1, 0x7f]

  -- The function section assigns type 0 to the only function. There
  -- are no imports, so the export's function index is also 0.
  let functions := [1, 0]
  -- Spell "allowed" in ASCII so the kernel can reduce the section
  -- length without relying on a runtime string conversion.
  let name := [0x61, 0x6c, 0x6c, 0x6f, 0x77, 0x65, 0x64]
  let exports := [1] ++ sized name ++ [0, 0]

  -- Body size includes the empty locals vector and end opcode. Code
  -- section size additionally includes the count and the body's size.
  let body := 0 :: ((lower s p []).flatMap encode ++ [0x0b])
  let code := 1 :: sized body
  let header := [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0]
  return ⟨(header ++ [1] ++ sized types ++ [3] ++ sized functions ++
    [7] ++ sized exports ++ [10] ++ sized code).toArray⟩

end Shikaku.Wasm
