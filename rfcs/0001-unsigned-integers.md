# RFC 0001: Unsigned integer widths

- Feature name: `unsigned_integer_widths`
- Start date: 2026-12-24
- Status: Accepted
- Revised: 2026-12-27. Spell the unsigned integer constructor `uint` and leave `u` available to policies.
- RFC PR: [#29](https://github.com/shikaku-lang/shikaku/pull/29)
- Tracking issue: [#30](https://github.com/shikaku-lang/shikaku/issues/30)

## Summary

Add `uint<N>` for an unsigned integer whose value fits in `N` bits, from
1 through 64. A width constrains a **value**. It does not choose the
precision of a computation, the size of a VM slot, or a wire encoding.

Here is the [narrow quota policy](../examples/narrow.shk) for a device
that reports two four-bit counters and a five-bit limit. See the
[grammar](../docs/GRAMMAR.md) for the implemented language.

```rust
struct Quota {
    used: uint<4>,
    request: uint<4>,
    limit: uint<5>,
}

predicate fits(q: Quota) {
    require q.used + q.request <= q.limit;
}

entry fits {
    q.used = word:0;
    q.request = word:1;
    q.limit = word:2;
}
```

If `used` is 15 and `request` is 1, a limit of 16 allows the request
and a limit of 15 denies it. A host word of 16 for `used` is outside
the field's range. It must never become zero.

## Motivation

In the [original quota](../examples/quota.shk), all three fields
are `u64`. The host knows the counters came from four-bit fields,
but that fact disappears at the policy boundary.
One author might check each field, another might mask away high bits,
and a third might assume that the decoder already did the work.

Putting a range test inside a helper is particularly subtle. Suppose
`empty(q)` checks that `used` fits and equals zero. For the malformed
word 16, the helper returns false. Now `!empty(q)` grants access.
The range must hold even when a policy negates the whole helper.

Protocol fields give us another reason to support more than the
usual machine widths. [IPv4, section 3.1](https://www.rfc-editor.org/rfc/rfc791.html#section-3.1)
packs a four-bit version and a four-bit header length into the first
octet. The fragment offset occupies 13 bits. We should be able to name
those ranges without defining a different arithmetic for each one.

## Guide-level explanation

### State a range once

The four familiar spellings are transparent built-ins. These equations
describe their meaning; they do not introduce user-defined aliases.

```rust
type u8  = uint<8>;
type u16 = uint<16>;
type u32 = uint<32>;
type u64 = uint<64>;
```

For example, `uint<4>` has 16 values, 0 through 15. The one-bit integer
`uint<1>` has the values 0 and 1. It cannot stand in for a Boolean condition.

Give fields with different meanings different names. A decoder supplies
these values after recognizing a packet:

```rust
struct IpVersion(uint<4>);
struct HeaderWords(uint<4>);

struct Header {
    version: IpVersion,
    ihl: HeaderWords,
    fragment_offset: uint<13>,
}

predicate plausible(h: Header) {
    require h.version == 4;
    require 5 <= h.ihl;
}
```

The header length counts 32-bit words. Its minimum of five words
is a protocol rule, not a consequence of fitting in four bits. This
predicate checks only two fields. It does not parse or validate IPv4.

These requirements are **intentionally rejected** inside `plausible`:

```rust
require h.version == h.ihl;      // Different nominal types.
require h.ihl < 16;              // 16 cannot inhabit HeaderWords.
require h.fragment_offset;       // A number is not a condition.
```

### Reuse a rule across widths

A [single rule](../examples/counter.shk) can compare two samples of
the same counter. The caller chooses a width through its record types.
No width argument crosses the host boundary.

```rust
struct Sample<const N: nat> { count: uint<N> }

predicate advanced<const N: nat>(before: Sample<N>, after: Sample<N>) {
    require before.count < after.count;
}

predicate check(a: Sample<8>, b: Sample<8>) {
    require advanced(a, b);
}
```

The first argument fixes `N` to 8. Changing just `b` to `Sample<16>`
is an error. A direct comparison of the two **plain fields** could
compare their values exactly. That does not make the two **records**
interchangeable.

Bit tests have a different constraint. A mask describes positions in
a particular field. For a three-bit field, bit 2 exists and bit 3
does not. Here the mask 4 selects bit 2, counting from zero:

```rust
struct Flags { bits: uint<3> }

predicate enabled(f: Flags) {
    require contains_bits(f.bits, 4);
}
```

Replacing 4 with 8 is a compile-time error. A silent truncation of 8
would produce the empty mask, which every field contains.

## Reference-level explanation

### Types and substitution

For a width `N`, the lower bound is zero and there are `2^N` possible
bit patterns. The largest value is therefore `2^N - 1`. An illustrative
Lean model packages a natural number with precisely this upper bound:

```lean
abbrev Unsigned (n : Nat) := Fin (2 ^ n)
```

Check `1 <= N <= 64` separately, before exponentiation. Do not compute
`1 << 64` in a 64-bit word. A full-width slot already satisfies its
bound. The Lean model must still establish that an incoming natural
number represents a host word.

1. Permit `uint<N>` everywhere a plain `u64` scalar type is accepted,
   including record arguments, scalar representations, and enum
   payloads. Normalize the four aliases before checking equality.
   Other names such as `u13` are not aliases. A named wrapper keeps
   its own identity and underlying width.
2. A width is a decimal natural literal or a constant parameter in
   scope. Use the existing decimal spelling without leading zeros.
   Reject `uint<0>`, `uint<65>`, `uint<T>` for a type parameter `T`,
   `uint<N + 1>`, and widths read from facts. Reject constant arguments
   above `2^64 - 1` during parsing. Check the smaller width bound
   before computing a maximum.
3. Extend the existing [generic declarations](../docs/GRAMMAR.md#generic-declarations)
   for records and predicates with `const N: nat`. A declaration fixes
   the kind of each positional argument. Check arity and kinds before
   substitution. Apply the same shadowing rules to both kinds of parameter.
   Recognize `const` and `nat` contextually in a constant declaration.
4. Using `N` in `uint<N>` imposes `1 <= N <= 64` on that parameter.
   Forward this obligation through record applications and calls
   until the concrete entry supplies a number. Check every instantiation,
   including unused fields. This is a bound on **widths**, not all
   natural constants. A future array length of zero may be meaningful.
5. Infer constants by structural matching, just like type arguments.
   Two constants agree if they are the same literal or the same
   in-scope parameter after substitution. Reject an unconstrained
   callee parameter that cannot be inferred. Check generic bodies for
   every allowed substitution, not just the instantiations in one
   entry. Keep the existing limits on nesting, argument lists, and
   expansion; count constant arguments too. No generic entry, new
   recursion, solver, or runtime parameter is needed.

### Expressions

Widths refine operands of existing operations. This RFC adds no new
expression forms. Preserve each operator's rules about which positions
accept literals, fields, and match binders.

| Context | Rule |
| --- | --- |
| Plain integer comparisons, including chains | Compare natural values. Zero extension to the larger width is lossless. |
| Nominal comparisons | Require the same wrapper on both sides, except for a fitting literal. No implicit unwrapping. |
| Literal compared directly with a field or binder | Check it against that operand's range, including a wrapper's underlying width. |
| `within(start, width, now)` | Keep identical endpoint types. The duration is an independent word in the same units, as [today](../docs/GRAMMAR.md#named-policies). |
| Sum comparisons | Accept plain unsigned operands of any widths. Compare the exact natural sum. No nominal operands. |
| `contains_bits`, `intersects_bits` | Require equal plain widths. A literal must fit its partner. No nominal operands. |

Check an otherwise untyped numeric literal as a `u64`, including
durations and terms in a sum comparison. A sum has no narrow result
type to supply a context. Retain the target's literal encoding limits.
When `N` is unknown, a literal checked against `uint<N>` must fit for
every possible `N`. With widths 1 through 64, only 0 and 1 qualify.
Do not infer a stronger constraint from a literal in a body.

The only implicit widening here is local to a comparison. There is
no conversion from `uint<8>` to `uint<4>`, even under a preceding requirement.
Requirements are logical conditions, not sequencing or proof terms.

For the quota, let `a` and `b` be the counters. Each is at most 15, so
`a + b <= 15 + 15 = 30 < 2^5`. The comparison remains meaningful even
when no supported type holds all possible sums. Two `u64` values can
sum to `2^65 - 2`. A comparison against any word must still answer
correctly. Project to natural numbers **before** addition:

```lean
def fits {m n k : Nat} (a : Unsigned m) (b : Unsigned n)
    (limit : Unsigned k) : Prop :=
  a.val + b.val <= limit.val
```

Adding in `Fin` or `BitVec` first would give modular arithmetic. The
[existing quota proof](../lean/Shikaku/Quota.lean)
shows how to decide this relation without computing a word-sized sum.

### Entry checks and erasure

A host recognizes a complete input before binding facts. In particular,
it must reject a malformed document instead of masking, truncating,
or defaulting a missing value. A policy over a word table cannot
recover evidence the decoder already discarded.

As a second check, the compiler emits one outer condition per narrow
entry slot, including unused fields, nominal wrappers, and inactive
payloads. Use fixed public zero padding for inactive unsigned fields.
For the quota, this Rust oracle gives the intended decision:

```rust
// The three raw inputs are u64. Widen both addends before adding.
let sum = u128::from(used) + u128::from(request);
let body = sum <= u128::from(limit);
let answer = body && used <= 15 && request <= 15 && limit <= 31;
```

The checks belong to the **entry**, outside every negation,
alternative, call, and match. Apply them once per slot, not once
per use. Never replace a word by its low bits. Even if the policy
ignores a narrow field, its slot must be present because the check
loads it.

This follows the [enum selector rule](../docs/ENUMS.md#binding-a-choice-to-host-inputs).
Retain the existing selector checks. After their result, append the
width checks in ascending word-slot order. For each, load the original
word, push the maximum, compare with `<=`, and conjoin with the
accumulated Boolean. Erase width annotations; the comparisons stay.

| Boundary | Outcome |
| --- | --- |
| Invalid width, type mismatch, or unsupported literal encoding | Compilation error |
| Invalid bytecode, insufficient budget, or missing loaded slot | Validation or evaluation error, no decision |
| Complete raw tables, sufficient budget, out-of-range word | `false`, even if the body returns true |
| Complete, in-range inputs | The predicate's answer |

A host that must report invalid input separately checks the schema
before invoking the raw VM. The Boolean result alone cannot distinguish
a failed range check from any other denial. Separately supplied bytecode
carries no proof of its source type. A host relying on this contract
must select the compiled policy it intended to run.

The VM evaluates both sides of a conjunction. A range check constrains
the **answer**, not which operations execute. Every instruction must
still be total on arbitrary words. In particular, optimizers cannot
assume a host word fits before the check, and a caller cannot negate
a raw denial and recover its cause.

### Cost and compatibility

For `g` narrow slots, the four instructions per check add `4 * g`
instructions. Starting with one Boolean, the successive stack depths
are 2, 3, 2, and 1. With at least one guard the new peak is therefore
`max(old_peak, 3)`. Stacking every check before the body would instead
leave one Boolean per check live across it.

The worked quota has three guards. All three maxima fit a short
literal, so the guards cost `3 * 4 = 12` instructions and 24 bytes.
Including the four-byte header, the two lowerings give:

| Quota lowering | Body instructions | Total instructions | Bytes | Peak values |
| --- | ---: | ---: | ---: | ---: |
| [v0.2 sum comparison](../docs/ARITHMETIC.md#check-the-cost) | 4 | 16 | 36 | 3 |
| [Equivalent window expansion](../lean/Shikaku/Quota.lean) | 9 | 21 | 46 | 4 |

For `uint<13>`, the maximum is `2^13 - 1 = 8191`. It exceeds 255, so
the [v0.2 encoding](../docs/GRAMMAR.md#bytecode) uses a wide literal.
Each such maximum adds eight bytes but no extra instruction. With
`g` guards of which `w` need wide literals, the additional size is
`8 * g + 8 * w` bytes. No width opcode, header change, extra VM stack
type, allocation, or new host table is required.

Charge all generated work against expansion and execution limits.
The VM independently [checks the emitted program](../docs/GRAMMAR.md#validation-and-budget),
the caller's budget, and the input lengths. It derives the peak
itself. This bounds VM operands, not the native call stack of a host
or a generated function.

Existing `u64` policies need no width checks. Preserve their output
on a fixed target. Adding `uint`, `u8`, `u16`, and `u32` to the built-in
namespace can collide with user declarations, generic parameters,
or match binders. Diagnose collisions and require a rename in the
new language version. Never silently reinterpret an old declaration.
Field names remain available. This RFC assigns no release or opcode.

### How to check the design

Assume a well-typed entry, a complete snapshot of host facts with
representable words, and sufficient resources. Prove both directions:

1. If the generated policy allows, every selector and width check
   passes and the source policy allows on the corresponding values.
2. If the inputs satisfy those checks and the source policy allows,
   the generated policy allows on the same snapshot.

First show that a checked word determines a unique element of
`Fin (2 ^ N)` with the same value. Then prove erasure preserves each
operation on such values. Extend the argument to the whole entry using
[`guardPolicy_iff`](../lean/Shikaku/Surface/Selector.lean). The proposed
fold puts the accumulated decision on the **left** of each new AND;
prove that order separately, including its stack bound. The existing
theorem establishes a Boolean property, not a stack bound.

The implementation PR should include:

- Rejections for 0 and 65 bits, bad literal bounds, conflicting
  substitutions, mixed nominal units, and invalid unused declarations.
- Boundary cases at widths 1, 4, 8, 9, 13, 63, and 64. Check zero,
  the maximum, and the first invalid word when one exists. Check
  `u64::MAX + 1 <= u64::MAX` as a mathematical claim, not a wrapping sum.
- An invalid word under a negated call, a true alternative, an unused
  field, and inactive padding. Check missing slots and a budget one
  instruction short independently of denial.
- Fixed byte vectors, table lengths, costs, and peaks. Compare the Lean
  evaluator, Rust VM, generated Rust, and Wasm with an independent
  oracle that sums in `Nat` or `u128`. Exhaust the quota's
  `16 * 16 * 32 = 8192` valid triples and exercise malformed tables.

These are proposed obligations. A source erasure theorem does not by
itself verify the Rust interpreter, emitted code, or a host decoder.

## Drawbacks

The same four-bit counter still occupies one whole VM word. An unused
narrow field can now require a longer input table. A policy with many
such fields may exceed the instruction limit even when its predicate
is small. The raw API loses the reason for a denial. Generic widths
also add a second kind of argument to the compiler.

## Rationale and alternatives

- **Leave all checking to the host.** Cheaper when one decoder already
  establishes the range. Every other host would have to reproduce it,
  and the checked bytecode alone would omit the restriction.
- **Check a typed input manifest at admission.** This can distinguish
  malformed words from denials without spending predicate instructions.
  It requires binding the manifest to the right program and checking it
  consistently in the VM and specialized backends. Revisit this if the
  cost of the entry checks dominates real policies.
- **Use only machine widths or per-width arithmetic.** Machine widths
  lose the distinction between four and five bits. Per-width modular
  addition would turn 15 plus 1 into 0 at four bits, reversing the
  answer to a quota check against 15. Neither is required to compare
  natural numbers.

## Prior art

- [Zig integers](https://ziglang.org/documentation/0.15.2/#Integers)
  illustrate widths such as `u13`. Shikaku uses one constructor so a
  width can also be a parameter.
- [Rust RFC 2000](https://rust-lang.github.io/rfcs/2000-const-generics.html)
  distinguishes const and type arguments. Limiting widths to literals
  and parameters avoids deciding equality of symbolic arithmetic.
- [F*'s bounded unsigned interface](https://fstar-lang.org/tutorial/book/part3/part3_typeclasses.html)
  separates a value's natural interpretation from evidence that an
  operation fits. [Lean bitvectors](https://lean-lang.org/doc/reference/latest/Basic-Types/Bitvectors/)
  provide a useful model of finite values. We want exact comparisons
  even where bitvector addition would wrap.

## Unresolved questions

The following questions arose during review. The [v0.2 compiler](../docs/GRAMMAR.md#named-policies)
uses denial for out-of-range raw words, permits comparisons across
plain unsigned widths, and supports both concrete and parameterized
widths. A release decision is separate.

- Should an out-of-range raw word deny, as proposed, or should a typed
  admission API be a prerequisite? Which callers need that distinction?
- Is comparing unequal plain widths worth an exception to exact type
  matching? Requiring equality everywhere would rule out the opening
  quota unless sum comparisons alone kept their mathematical semantics.
- Should the first implementation ship concrete widths before constant
  parameters? If so, keep the same judgments for all concrete programs.

## Future possibilities

### Range patterns and nonzero values

A width tells us which values a field can hold. Some formats reserve
zero. Others permit zero but a particular operation must deny it.
Use a type refinement for the former and a requirement for the latter.

A future integer pattern could restrict a base type to an interval.
With a type parameter, the use site looks like Rust's
[`NonZero<u16>`](https://doc.rust-lang.org/std/num/struct.NonZero.html):

```rust
// Future sketch only. The alias preserves its base type.
type NonZero<U: Unsigned> = U is 1..;
// Equivalent: type NonZero<U: Unsigned> = U is 1..=U::MAX;
```

Read `U is 1..` as "a value of `U` at least one." The base type
already supplies the upper bound. For `U = uint<N>` the interval is
`1 <= x < 2^N`. With [Rust's range conventions](https://doc.rust-lang.org/reference/expressions/range-expr.html),
`1..U::MAX` drops the largest value. For `uint<1>` that would drop
the **only** nonzero value. The inclusive form keeps it without
requiring a representable `U::MAX + 1`.

Here `Unsigned` could be a closed family of built-in unsigned types.
For `U = uint<N>`, the compiler knows the order and can derive
`U::MAX = 2^N - 1`. An open trait with a constant named `MAX` would
not establish that every value is at most that constant. It would
need a law and evidence that each implementation satisfies it.

If the only parameter we need is the width, even that bound is
unnecessary:

```rust
// Alternative future spelling: NonZero<16> rather than NonZero<u16>.
type NonZero<const N: nat> = uint<N> is 1..;
```

The first spelling takes a **type** and the second takes a **number**.
Prefer the type argument if a closed `Unsigned` bound has other uses.
Neither spelling requires runtime dispatch. Defer general traits,
associated constants, and [library predicate bindings](../docs/GENERICS.md#macaroons-data-versus-interpretation).

Start with interval membership. A refinement can forget its extra
condition; going the other way requires evidence. Neither direction
should erase a nominal distinction such as `Port` versus `Amount`.

[Experimental Rust pattern types](https://github.com/rust-lang/rust/issues/123646)
inspire the notation. This sketch promises no Rust layout optimization,
wire encoding, or unchecked construction. It also exposes two decisions
we should defer until we have a consumer:

- Zero is valid padding at every width in this RFC. For a nonzero enum
  payload, should we check the extra refinement only when its variant
  is active, or require valid public padding such as 1?
- A later instruction such as division would need to be total even in
  an inactive arm. A Boolean check on the final answer cannot establish
  that a divisor was nonzero when the instruction ran.

### Binary patterns and lengths

An [Erlang-style binary pattern](https://www.erlang.org/doc/system/bit_syntax.html)
could later bind the first octet to two `uint<4>` values. A pattern
would have to specify bit order, bounds, and what happens on a short
input. A width alone says none of that.

[RFC 0002](0002-byte-inputs.md) reuses constant parameters for byte
lengths. In `[u8; 0..=N]` the 8 counts bits per element and `N`
bounds the number of **bytes**. Neither type chooses a parser or
permits reading beyond the actual input.
