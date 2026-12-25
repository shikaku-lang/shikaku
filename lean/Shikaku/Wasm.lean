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
comparisons. Flag constants and shift counts fit in a byte. -/
private inductive Instr where
  | get (index : Nat)
  | const32 (n : UInt8)
  | const64 (n : UInt64)
  | eqz32 | and32 | or32 | shrU32
  | eq64 | ne64 | ltU64 | leU64 | sub64 | and64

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
  | _, .bits op a b => fun k =>
    -- AND leaves just the common bits. An empty mask is contained
    -- in every value but intersects none, including itself.
    let mask := lower s b
    let test := match op with
      | .contains => mask :: .eq64 :: k
      | .intersects => .const64 0 :: .ne64 :: k
    lower s a :: mask :: .and64 :: test
  | _, .sumCmp op a b c => fun k =>
    -- The exact condition is a ≤ c AND b op (c - a). If a > c
    -- the eager i64 subtraction wraps, but the first test masks it.
    -- Keep b below the difference so the second test compares in
    -- the right direction. Each word operand is a load or a literal.
    let cmp := match op with | .eq => Instr.eq64 | .lt => .ltU64 | .le => .leU64
    lower s a :: lower s c :: .leU64 :: lower s b ::
      lower s c :: lower s a :: .sub64 :: cmp :: .and32 :: k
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

/-- For each selector the two machine comparisons implement one exact
sum comparison. This covers the arithmetic, not the binary encoder. -/
theorem sumCmp_eq (op : SumCmp) (a b c : UInt64) :
    (decide (a ≤ c) && match op with
      | .eq => decide (b = c - a)
      | .lt => decide (b < c - a)
      | .le => decide (b ≤ c - a)) = op.test a.toNat b.toNat c.toNat := by
  -- Only move subtraction through toNat when it is representable.
  -- Now both the comparison and its specification are over naturals.
  by_cases h : a ≤ c
  · have bound := UInt64.le_iff_toNat_le.mp h
    rw [Bool.eq_iff_iff, Bool.and_eq_true]
    cases op <;> simp only [SumCmp.test, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
      ← UInt64.toNat_inj, UInt64.toNat_sub_of_le c a h] <;> omega
  -- When a alone exceeds c, no nonnegative b can make the sum fit.
  · have bound := mt UInt64.le_iff_toNat_le.mpr h
    cases op <;> simp [h, SumCmp.test] <;> omega

/-- Testing the common bits at word width gives the same answer as
the reference set predicates on naturals, including the high bit. -/
theorem bits_eq (op : BitTest) (a b : UInt64) :
    (match op with
      | .contains => decide (a &&& b = b)
      | .intersects => decide (a &&& b ≠ 0)) = op.test a.toNat b.toNat := by
  -- Converting an AND to naturals preserves each bit, including zeros
  -- above bit 63. Equality is reflected because toNat is injective.
  cases op <;> simp only [BitTest.test, Ne, ← UInt64.toNat_inj,
    UInt64.toNat_and, UInt64.toNat_zero]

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

/-- Wasm constants use signed LEB128. Interpret a word with bit 63
set as a negative integer by subtracting 2^64, preserving all bits.
After nine groups of seven bits, only the sign remains (0 or -1). -/
private def signedWord (n : UInt64) : List UInt8 :=
  let value : Int := n.toNat
  groups 9 (if value < 2^63 then value else value - 2^64)
where
  groups : Nat → Int → List UInt8
    | 0, value => [(value % 128).toNat.toUInt8]
    | left + 1, value =>
      -- The last group's bit 6 is the sign, so 64 needs another
      -- group but -64 fits. Euclidean division extends the sign
      -- while the remainder always gives the low seven bits.
      let bits := (value % 128).toNat.toUInt8
      if -64 ≤ value ∧ value < 64 then [bits]
      else (128 + bits) :: groups left (value / 128)

/-- Core 1 sections 5.4.3 and 5.4.5: local access and numeric instructions.
The opcode determines which kind of immediate, if any, follows it. -/
private def encode : Instr → List UInt8
  | .get i => 0x20 :: unsigned i
  | .const32 n => 0x41 :: signedWord n.toUInt64
  | .const64 n => 0x42 :: signedWord n
  | .eqz32 => [0x45]
  | .and32 => [0x71]
  | .or32 => [0x72]
  | .shrU32 => [0x76]
  | .eq64 => [0x51]
  | .ne64 => [0x52]
  | .ltU64 => [0x54]
  | .leU64 => [0x58]
  | .sub64 => [0x7d]
  | .and64 => [0x83]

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
