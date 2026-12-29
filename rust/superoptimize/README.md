# superoptimize

A proof-guided Rust superoptimizer with a constant-time mode that can choose cheaper code when only public inputs affect the modeled execution trace.

![DANGER: EXPERIMENTAL](https://raw.githubusercontent.com/shikaku-lang/shikaku/main/art/danger-experimental.svg)

> Beware of bugs in the above code; I have only proved it correct,
> not tried it.
>
> [Donald E. Knuth, 1977](https://www-cs-faculty.stanford.edu/~knuth/faq.html)

**`superoptimize` is experimental and still in early development.
Do not use it in production, especially for cryptography.**

We're working toward a proof that the optimizer is sound. In the
meantime, we want to see how it performs in a few toy applications.

At compile time, the `superoptimize` attribute searches for a cheaper
way to compute the same integer result. It runs on the build host,
emits ordinary Rust, and works with `no_std`. You don't need a local
Lean installation.

## What does one extra bit buy us?

Add one to `i32::MAX` and the low 32 bits are `0x8000_0000`. Add
zero to `i32::MIN` and you get the same bits. Saturating addition
must return different answers.

```rust
use superoptimize::superoptimize;

#[superoptimize(size)]
const fn add(x: i32, y: i32) -> i32 {
    x.saturating_add(y)
}

assert_eq!(add(i32::MAX, 1), i32::MAX);
assert_eq!(add(i32::MIN, 0), i32::MIN);
```

The exact sum fits in **33 signed bits**. Bit 32 holds its sign.
If bit 31 agrees, dropping bit 32 preserves the value. Otherwise,
bit 32 tells us which limit to return. In the first example it's
zero, so the positive sum saturates at `i32::MAX`. In the second
it's one, so the low word already represents the exact sum.

The same test works for signed fixed-point scaling. The byte
`factor` represents the multiplier `factor / 128`. A value of 64
halves `x`, 128 preserves it, and 255 nearly doubles it. Even when
the multiplier is one, the intermediate product `x * 128` can
overflow an `i32`. Widen both operands before multiplying.

```rust
use superoptimize::superoptimize;

#[superoptimize(size)]
fn scale(x: i32, factor: u8) -> i32 {
    let shifted = (i64::from(x) * i64::from(factor)) >> 7;
    i32::try_from(shifted.clamp(i64::from(i32::MIN), i64::from(i32::MAX)))
        .expect("clamped to i32")
}

assert_eq!(scale(-3, 64), -2);
assert_eq!(scale(i32::MAX, 128), i32::MAX);
assert_eq!(scale(i32::MIN, 255), i32::MIN);
```

The shift rounds down, so half of -3 becomes -2. Integer division
in Rust would give -1. The product has magnitude at most `2^31 x 255`,
so dividing by 128 gives a magnitude below `2^32`. Rounding down
leaves a result in the same signed 33-bit range as addition. The
[proofs](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/Saturation.lean)
cover every input pair for both operations.

## Can we replace two comparisons with one mask?

Once we know a result fits in 33 signed bits, its upper 32 bits in
an `i64` are copies of bit 32. An arithmetic right shift of the low
word gives us 32 copies of bit 31. XOR the two words. We get zero
when the result fits in an `i32` and all ones when it overflows.

```rust
fn overflow_mask(q: i64) -> i32 {
    let [a, b, c, d, e, f, g, h] = q.to_le_bytes();
    let low = i32::from_le_bytes([a, b, c, d]);
    let high = i32::from_le_bytes([e, f, g, h]);
    high ^ (low >> 31)
}

assert_eq!(overflow_mask(i64::from(i32::MIN)), 0);
assert_eq!(overflow_mask(i64::from(i32::MAX) + 1), -1);
assert_eq!(overflow_mask(i64::from(i32::MIN) - 1), -1);
```

The optimizer uses the mask to select either the low word or the
appropriate signed limit. The bound is essential. Try `q = 1_i64 << 32`
and the mask is `1`, which selects just the bottom bit of the limit.
Each operation needs its own range proof to use this shortcut.

The [measured scaling functions](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize/probes#can-a-wide-product-avoid-two-wide-comparisons)
show why the choice depends on the target. On i686 the mask reduces
the function from 62 bytes to 36 and from 20 instructions to 12.
On AArch64 the original comparisons take 40 bytes and the mask takes
44, so the search keeps the original.

## What have we proved?

We use [Lean](https://github.com/shikaku-lang/shikaku/tree/main/lean/superoptimize)
to answer three separate questions.

- **Is the rewrite valid?** We prove arithmetic identities for every
  input. What counts as the same result depends on the caller. For
  example, two shifts can agree on every result bit and disagree on
  the processor's carry flag.
- **Does the search choose a minimum?** We prove that the Shikaku VM
  model running [`fits`](https://github.com/shikaku-lang/shikaku/blob/main/superoptimize/policy.shk)
  accepts exactly the candidates that meet the cost and disclosure
  limits. CI checks that compiling the source produces the bytecode
  in the proof. The [search model](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/Policy.lean)
  picks a permitted candidate of minimum cost from the supplied list, or
  reports that none qualifies. The host supplies the list, costs,
  and trace classifications.
- **What did the compiler emit?** We use Shikaku
  [`bits` patterns](https://github.com/shikaku-lang/shikaku/tree/main/superoptimize)
  to check isolated functions for saturating negation, saturating
  addition, and fixed-point scaling on all eleven profiles. Lean
  proves that each compiled pattern agrees with its checked source
  on every input byte string.
  The [checker](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/Source.lean)
  also requires an exact match with the bytes in the return-value
  proof. Each of the 33 proofs covers every valid input under a small
  model of the instructions and argument locations.

We still need to connect the Rust macro's parsing, search, and code
generation to these proofs. We also rely on the Shikaku frontend,
the Rust VM, the Rust compiler, and the accuracy of the instruction
models. Inlining alone can change the bytes in your application.

**A correct result can still leak a secret.** `constant_time` filters
candidates using a model of control flow and memory addresses. The
value proofs say nothing about execution time on your hardware.

## How much does one exceptional input cost?

```rust
use superoptimize::superoptimize;

#[superoptimize(size)]
pub fn magnitude(x: i32) -> i32 {
    x.saturating_abs()
}

assert_eq!(magnitude(-7), 7);
assert_eq!(magnitude(i32::MIN), i32::MAX);
```

The magnitude of the most negative integer is one greater than the
largest positive integer. Wrapping negation leaves that input negative.
That gives us a way to recognize the exceptional case without a separate
comparison. Shift the wrapping magnitude right by 31. The result is zero
for every ordinary input and all ones for the exception.

```rust
fn corrected(x: i32) -> i32 {
    let y = x.wrapping_abs();
    y ^ (y >> 31)
}

assert_eq!(corrected(i32::MIN), i32::MAX);
```

XOR with zero preserves the magnitude. XOR with all ones complements
`0x8000_0000` to `0x7fff_ffff`. Another candidate adds the same mask
with wrapping arithmetic. Adding -1 to the minimum wraps to the maximum.
The [proof](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/Abs.lean)
checks both identities for all 32-bit inputs.

The search considers XOR, wrapping addition, and the original expression
in that order. It keeps the first candidate at the minimum modeled cost.
These [measurements](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize/probes)
include the return instruction.

| Target | Original bytes | Selected bytes | Original instructions | Selected instructions |
| --- | ---: | ---: | ---: | ---: |
| Armv7-A (A32) | 28 | 24 | 7 | 6 |
| AArch64 | 24 | 16 | 6 | 4 |
| Thumbv6-M | 36 | 16 | 15 | 8 |
| Thumbv7-M | 24 | 16 | 11 | 7 |
| Thumbv7E-M | 16 | 16 | 7 | 7 |
| x86 | 30 | 19 | 12 | 8 |
| x86-64 | 28 | 15 | 12 | 7 |
| RV32I | 44 | 24 | 11 | 6 |
| RV32IMAC | 36 | 16 | 11 | 6 |
| RV64GC | 32 | 16 | 10 | 6 |
| pi32v2 | 40 | 14 | 14 | 5 |

## Which negative result signals overflow?

For magnitude, a negative result always signals overflow. For
negation, every positive input gives a negative result. Only the
opposite of `i32::MIN` falls outside the signed range.

```rust
use superoptimize::superoptimize;

#[superoptimize(size)]
const fn negate(x: i32) -> i32 {
    x.saturating_neg()
}

assert_eq!(negate(7), -7);
assert_eq!(negate(-7), 7);
assert_eq!(negate(i32::MIN), i32::MAX);
```

Call the wrapping negative `n`. For any nonzero input other
than the minimum, `x` and `n` have opposite signs. At zero both sign
bits are clear. Only at the minimum are both set. AND the two words
and copy that sign bit to all 32 positions to get the correction mask.

```rust
fn corrected(x: i32) -> i32 {
    let n = x.wrapping_neg();
    n ^ ((x & n) >> 31)
}

assert_eq!(corrected(7), -7);
assert_eq!(corrected(i32::MIN), i32::MAX);
```

The same two corrections work with this mask. The search also considers
the original expression. On Thumbv7E-M the compiler can subtract the
input from zero with a saturating `qsub`. Keeping that expression costs
12 bytes, while either correction costs 14. On pi32v2 the XOR expression
takes 12 bytes and the original takes 34. See the
[measurements for all eleven targets](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize/probes).

## What can I annotate?

The function must return a primitive `i32`. The macro recognizes the
following complete function bodies. Other expressions cause a compile
error with `size` or `speed`.

- For one `i32`, use `x.saturating_abs()`, `x.saturating_neg()`, or two
  arithmetic right shifts by unsuffixed integer literals in 1 through 31.
- For two `i32` inputs, use `x.saturating_add(y)` in parameter order.
- For `i32` and `u8`, use the two statements in `scale` above. You can
  rename the parameters and local variable and change the string literal.
  The shift, bounds, conversions, and order of operations are significant.

Choose an objective for each function.

- `#[superoptimize(size)]` minimizes estimated encoded bytes.
- `#[superoptimize(speed)]` minimizes static instruction count. Measure
  cycles in your application before drawing conclusions about speed.
- `#[superoptimize(none)]` passes a function through for comparison.

The search chooses an expression for each target. When profiles disagree,
`cfg` selects the winner in the caller's crate. For targets outside the
model, ordinary requests use a portable fallback.
Estimates come from isolated release builds with LLVM 23.1.8. The macro
does not inspect the compiler's output. CPU features, optimization flags,
and inlining can all change the code.

## Which inputs can affect the trace?

```rust
# #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
# {
use superoptimize::superoptimize;

#[superoptimize(speed, constant_time)]
fn magnitude(x: i32) -> i32 {
    x.saturating_abs()
}

#[superoptimize(size, constant_time)]
fn public_magnitude(#[public] x: i32) -> i32 {
    x.saturating_abs()
}

assert_eq!(magnitude(-7), public_magnitude(-7));
# }
```

**Experimental.** `constant_time` filters the search using a model of
control flow and memory addresses. All inputs are secret by default.
Marking an input `#[public]` allows a candidate to expose it through
those observations. An unknown trace fails either request.

For a sum the overflow test depends on both operands. In the pi32v2
profile, declaring both public admits a 20-byte implementation with
conditional execution. Keeping either operand secret selects a 22-byte
implementation with a fixed trace. In `scale`, marking `factor`
public still requires the trace to be independent of `x`.

```rust
# #[cfg(any(target_arch = "x86_64", all(target_arch = "aarch64", target_endian = "little")))]
# {
use superoptimize::superoptimize;

#[superoptimize(size, constant_time)]
fn add(x: i32, #[public] y: i32) -> i32 {
    x.saturating_add(y)
}

assert_eq!(add(i32::MAX, 1), i32::MAX);
# }
```

For magnitude, the measured x86-64 baseline branches on the argument.
Declaring it public admits that baseline, but the correction still costs
less. On Armv7-A, Thumbv7-M, and Thumbv7E-M every measured magnitude
uses conditional execution. The model treats predication as observable,
so only a public magnitude qualifies on these profiles.

Negation, addition, and scaling admit secret inputs on all eleven profiles.
On Thumbv7-M, LLVM predicates the ordinary sum and both corrections
based on a wrapping sum. Widening before adding retains the overflow
bit and lets us reuse the overflow mask from `scale`. That costs
30 bytes for secret inputs. Two public operands let us keep the
18-byte original.

RV32I lacks a multiply instruction. The 88-byte version of `scale`
calls a helper whose trace is unknown. Even two public inputs cannot
admit that helper under `constant_time`. Instead, seven signed averages
and a final saturating addition give the same result without a call.
The measured function takes 244 bytes. The
[proof](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/riscv/Halving.lean)
explains why rounding down after every average is exact.

The pi32v2 profile still rejects constant-time magnitude and shifts
because their traces are unmodeled.

The macro applies a `cfg` guard in the caller. These selectors identify
target families. On bare-metal 32-bit Arm we use the ABI and atomic
widths as proxies. For example, soft-float Thumbv7E-M can match the
Thumbv7-M selector. The i686 profile assumes Linux with GNU and SSE2.
RISC-V selectors inspect the bare-metal features reported by rustc.
Additional extensions can change the code even when a selector still
matches. A constant-time request without an admitted recipe produces
a compile error.

**Check the shipped binary independently.** This option provides no
machine-code timing guarantee. It cannot constrain later optimizations,
instruction latency, speculation, or callers. The
[BINSEC checks](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize/binsec)
cover the release probes on x86-64 and AArch64.

## Can we rescale a fixed-point product in one step?

Multiplying two integers with 15 fractional bits gives a product with
30 fractional bits. Suppose one stage keeps 15 and the next keeps 7.
Each stage discards the excess low bits and keeps the result in `i32`.

```rust
use superoptimize::superoptimize;

#[superoptimize(size)]
fn rescale(product: i32) -> i32 {
    (product >> 15) >> 8
}

let x = i32::from(i16::MIN);
assert_eq!(rescale(x * x), 128);
assert_eq!(rescale(-1), -1);
```

The first stage discards 30 - 15 = 15 bits. The second discards
15 - 7 = 8 more. A single shift by 23 reads exactly the same bits.
Both paths round toward negative infinity, so even a product of -1
stays negative. Signed integer division would round it to zero.

The width matters, too. In the first assertion the product represents
exactly 1. Its intermediate value is 32768, one beyond `i16::MAX`.
Narrowing or saturating between stages would change the problem.

LLVM already combines these shifts on every measured target. This
example lets us ask what it would take to prove a minimum.

## What if the next instruction reads carry?

```rust
use superoptimize::superoptimize;

#[superoptimize(speed)]
fn sign_mask(x: i32) -> i32 {
    (x >> 31) >> 1
}

assert_eq!(sign_mask(0x4000_0000), 0);
assert_eq!(sign_mask(-1), -1);
```

The [Lean model and proofs](https://github.com/shikaku-lang/shikaku/tree/main/lean/superoptimize)
compare all registers and four flags across the two instruction sequences.
For `0x4000_0000`, bit 30 is set and bit 31 is clear. A shift by 31
returns zero and puts bit 30 in carry. Shifting once more still returns
zero but clears carry. A branch on carry could tell the difference.

The pi32v2 witness shifts by 32, putting bit 31 in carry. The Rust
function exposes only the word. Its expansion can stop at 31, the
largest legal shift count for an `i32`.

## Where does Shikaku run?

The build host enumerates candidates. For each profile the Shikaku VM
checks a [cost and disclosure predicate](https://github.com/shikaku-lang/shikaku/blob/main/superoptimize/policy.shk)
on each proposal. The host supplies costs and observations. The predicate
never receives the application input. The scan tightens its cost bound
after each success. No search or interpreter ships in the target code.

This check happens before LLVM chooses instructions. The expansion
contains no compilation certificate. The
[Lean checker](https://github.com/shikaku-lang/shikaku/tree/main/lean/superoptimize)
certifies the isolated functions after code generation. That proof
doesn't extend to an arbitrary caller's final binary.

For shifts, a second [predicate](https://github.com/shikaku-lang/shikaku/blob/main/superoptimize/pi32v2/asr.shk)
checks which of the 32 count fields preserves the machine state. The
macro runs its generated Rust evaluator. The repository tests compare
that evaluator with the development VM on both decoded instructions
and raw bytes. The minimum proof covers the modeled shift instruction
set. For saturation, the search minimizes only over the measured
candidates for that operation and profile.

Licensed under either the MIT or Apache License, Version 2.0, at your option.

`superoptimize` was developed with assistance from OpenAI Codex.
