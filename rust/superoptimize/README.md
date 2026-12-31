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
emits ordinary Rust, and works with `no_std`. Rust checks a compilation
certificate in the expansion. A 512-byte lookup table supplies shortest
bitwise programs for overflow checks and conditional selection. We
independently synthesize the overflow checks with
[`shikaku-sat`](https://crates.io/crates/shikaku-sat).
Cargo consumers need neither Lean nor a SAT solver.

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

Subtraction also needs 33 bits. Negating the second input and adding
can lose the extra bit too early. For example, subtracting MIN from
itself gives zero. Adding its saturating negation gives -1.

```rust
use superoptimize::superoptimize;

#[superoptimize(speed)]
const fn difference(x: i32, y: i32) -> i32 {
    x.saturating_sub(y)
}

assert_eq!(difference(i32::MIN, i32::MIN), 0);
assert_eq!(difference(0, i32::MIN), i32::MAX);
```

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

## When can we clip a product with two XORs?

Use a signed fraction to multiply by a value from -1 inclusive to 1
exclusive. A Q15 coefficient stores the numerator in an `i16` with a
denominator of `2^15`. Q31 uses an `i32` and `2^31`. Both functions
return an integer rounded down and clamped to the range of `i32`.

```rust
use superoptimize::superoptimize;

#[superoptimize(size)]
fn product15(x: i32, y: i16) -> i32 {
    let q = (i64::from(x) * i64::from(y)) >> 15;
    i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
}

#[superoptimize(speed)]
fn product31(x: i32, y: i32) -> i32 {
    let q = (i64::from(x) * i64::from(y)) >> 31;
    i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
}

assert_eq!(product15(-3, 1 << 14), -2);
assert_eq!(product31(-3, 1 << 30), -2);
assert_eq!(product15(i32::MIN, i16::MIN), i32::MAX);
assert_eq!(product31(i32::MIN, i32::MIN), i32::MAX);
```

The [only overflow](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/Product.lean)
is `i32::MIN` times -1. The exact result is `2^31`, one above MAX.
Its low word is MIN. Complementing that word gives MAX, so the entire
correction is `low ^ (high ^ (low >> 31))`. For every other input
the two sign words cancel and the low word passes through unchanged.

On Thumbv7-M this cuts the Q15 function from 34 to 28 bytes and Q31
from 32 to 24. On x86-64 the mask saves two bytes but costs two extra
instructions, so `size` and `speed` disagree. See the
[measurements](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize/probes#which-signed-product-can-overflow)
for all eleven profiles.

## What have we proved?

We use [Lean](https://github.com/shikaku-lang/shikaku/tree/main/lean/superoptimize)
to answer four separate questions.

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
  reports that none qualifies. In the model, a successful certificate
  check implies the scan would pick the same entry, including on ties.
  The host supplies the list, costs, and trace classifications. For
  the RV32IMAC subtraction blend and XOR correction, a [separate proof](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/riscv/Disclosure.lean)
  connects the constant-time filter to the conditional branches in
  the decoded bodies. Either operand can change the blend's branch
  direction. The XOR correction has no conditional branches.
  The [probes](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize/probes)
  use the attribute's emitter for each correction, even when it loses.
  The cost test counts bytes and instructions before linking. It does
  not measure latency.
- **Does the generated Rust agree with Shikaku?** Charon and Aeneas
  translate the two Rust modules that Cargo compiles. The
  [proofs](https://github.com/shikaku-lang/shikaku/blob/main/tests/aeneas/OptimizerProof.lean)
  show that `fits` and `replaces` return normally and give the finite
  VM's decision for every assignment to their input records. The
  comparison includes field selection, short-circuiting, and widening
  before addition. CI repeats it on each generated module.
- **What did the compiler emit?** We use Shikaku
  [`bits` patterns](https://github.com/shikaku-lang/shikaku/tree/main/superoptimize)
  to check isolated functions for saturating negation, saturating
  addition, subtraction, and three fixed-point products on all eleven
  profiles. Lean proves that each compiled pattern agrees with its
  checked source on every input byte string.
  The [checker](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/Source.lean)
  also requires an exact match with the bytes in the return-value
  proof. Each of the 68 proofs covers every valid input under a small
  model of the instructions and argument locations.

## How many Boolean programs fit in 512 bytes?

Suppose we want to select bits from two words. Take a bit from X when
the corresponding mask bit Z is clear and from Y when it is set. Each
bit position asks the same question. Number the eight possible rows
by `x + 2*y + 4*z`. The low four rows copy X and the high four copy Y.
Packing their answers into a byte gives `0b1100_1010`.

```rust
use superoptimize::boolean::{synthesize, Gate, Input, Update};

const SELECT: u8 = 0xca;
let p = synthesize(SELECT).unwrap();
assert_eq!(p.len(), 3);
assert_eq!(p.step(0), Some(Update::Y(Gate::Xor, Input::X)));
assert_eq!(p.step(1), Some(Update::Y(Gate::And, Input::Z)));
assert_eq!(p.step(2), Some(Update::X(Gate::Xor, Input::Y)));
```

The first XOR finds the bits where X and Y differ. AND keeps the
differences selected by Z. The last XOR changes just those bits in X.
The macro looks up this program on the build host and emits ordinary
Rust. No runtime operand indexes the table.

| Function | X | Y | Z | Chosen table | Updates |
| --- | --- | --- | --- | --- | ---: |
| Addition overflow | Left sign | Right sign | Sum sign | `0x18` | 3 |
| Subtraction overflow | Left sign | Right sign | Difference sign | `0x42` | 3 |
| Select | Word | Endpoint | Mask | `0xca` | 3 |
| Finish a blend | Word AND inverted mask | Mask | Endpoint | `0x6a` | 2 |

Each update combines X or Y with any register using AND, OR, or XOR.
Z stays intact. Only the final X matters. All three gates preserve a
zero input triple, so exactly half the 256 masks are impossible. The
[table](https://github.com/shikaku-lang/shikaku/blob/main/rust/superoptimize-core/src/boolean/table.rs)
holds one `u32` for each of the other 128 masks.
[Lean](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/Boolean.lean)
proves that each program computes the requested result in the fewest
updates under these rules. The target profile still decides which
implementation to use. A shortest Boolean program need not yield the
smallest machine code.

### What if the caller already did some work?

The blend clears the word wherever the mask selects the endpoint.
Clear the opposite bits instead and two words that differ only where
the mask is clear become indistinguishable. We still need those bits
to return the right word. No remaining instructions can recover them.

```rust
use superoptimize::boolean::{INPUTS, Program, synthesize_from};

const SUFFIX: Program = {
    // Public truth tables for all eight inputs, including secret values.
    let [word, limit, mask] = INPUTS;
    let select = (word & !mask) | (limit & mask);
    assert!(synthesize_from(select, [word & mask, mask, limit]).is_none());

    let live = [word & !mask, mask, limit];
    let suffix = synthesize_from(select, live).unwrap();
    assert!(suffix.computes(select, live));
    suffix
};
assert_eq!(SUFFIX.len(), 2);
```

With the correct prefix, X and Y can never both be set. OR and XOR
can both combine X with `Y & Z`. The search breaks ties by the
lowest truth table, choosing XOR (`0x6a`). The two updates exclude
computing `word & !mask`. Keeping both the ordinary selector and
the blend matters because LLVM can lower them differently.

The macro derives this suffix when the macro crate builds. Its
expansion still checks the emitted expression against the original
selection rule. The [Lean proof](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/BooleanPrefix.lean)
covers the search model for arbitrary starting columns. The caller
must supply the values those columns describe. The search may branch
on the public tables. Never pass runtime secrets to it.

[Superoptimization and information loss](https://github.com/shikaku-lang/shikaku/blob/main/docs/SUPEROPTIMIZATION.md)
follows this selector into a separate experiment. What happens when
we can complement a register, or when we need two control bits?

## What does the SAT solver choose?

There are no SAT calls during macro expansion. Breadth-first search
builds the Boolean table offline. The macro uses that table and
compares measured recipes. Separately, CI runs `shikaku-sat` to
rediscover the two overflow programs and rule out shorter ones.

The [generator](https://github.com/shikaku-lang/shikaku/tree/main/tests/solvers/sat-window)
fixes the wrapping operation and the final saturation correction.
Between them it chooses AND, OR, or XOR and two registers per instruction.
For `z = x.wrapping_sub(y)` it found `(y ^ x) & (x ^ z)`. Evaluating
the left comparison first lets the compiler reuse `y` while `x` is
still available. In the RV32IMAC size probe the two XORs and the AND
each fit in a two-byte compressed instruction. The complete function
takes 24 bytes, two fewer than the original, with one extra instruction.

One run produces the [register updates](https://github.com/shikaku-lang/shikaku/blob/main/rust/superoptimize-derive/src/overflow.rs)
and LRAT proofs for the shorter lengths. Each update writes one of two
registers. The wrapped result stays read-only. CI regenerates the module,
compares its instructions with the table, checks the proofs against
independently constructed clauses, and compares
both concrete instruction witnesses with the proved bytes on pi32v2.
The macro lowers the same updates to Rust on every target. The host
selects among measured implementations, including the original.

There is also a [minimum over a whole family of circuits](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/Overflow.lean).
Let `sx` and `sy` be the sign bits of two operands and `sz` the sign bit
of their wrapping sum. Signed overflow means that both signs changed.
The expression `(sz ^ sx) & (sz ^ sy)` uses three gates. Lean checks a
refutation from `shikaku-sat` and proves that even if each gate can
compute **any** Boolean function of two inputs, two gates cannot do it.
The sign bits are available for free in this model. A processor may
already report overflow in a flag. The same lower bound holds for
subtraction. If `x + y` wraps to `z`, then `z - y` wraps back to `x`
with the same overflow bit. Swapping those two input wires costs
no gates.

The separate [byte-count proof](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/pi32v2/Window.lean)
is specific to the compact pi32v2 instruction grammar. It shows
that six bytes suffice and are minimal for the overflow bit
using the compact register operations. It leaves open whether a
different implementation of the entire function could do better.

We still need to connect the Rust macro's parsing, search, and code
generation to these proofs. We also rely on the Shikaku frontend,
rustc, Charon, Aeneas, and the accuracy of the Rust and instruction
models. Inlining alone can change the bytes in your
application.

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
12 bytes, while either correction costs 14. On Thumbv7-M the XOR expression
takes 14 bytes and the original takes 20. See the
[measurements for all eleven targets](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize/probes).

## What can I annotate?

The function must return a primitive `i32`. The macro recognizes the
following complete function bodies. Other expressions cause a compile
error with `size` or `speed`.

- For one `i32`, use `x.saturating_abs()`, `x.saturating_neg()`, or two
  arithmetic right shifts by unsuffixed integer literals in 1 through 31.
- For two `i32` inputs, use `x.saturating_add(y)` or `x.saturating_sub(y)`
  in parameter order.
- For a product, use `scale` with a `u8`, `product15` with an `i16`, or
  `product31` with an `i32` as the second argument. You can
  rename the parameters and local variable and change the string literal.
  The shift, bounds, conversions, and order of operations are significant.

Choose an objective for each function.

- `#[superoptimize(size)]` minimizes estimated encoded bytes.
- `#[superoptimize(speed)]` minimizes static instruction count. Measure
  cycles in your application before drawing conclusions about speed.
- `#[superoptimize(none)]` passes a function through for comparison.

The first eligible entry wins a tie. We test the measured tables so
that among equal instruction counts, `speed` picks the smallest encoding.
Among equal byte counts, `size` picks the fewest instructions. For
example, RV32IMAC negation takes five instructions with either correction.
XOR occupies 12 bytes and ADD occupies 14, so both objectives pick XOR.

The search chooses an expression for each target. When profiles disagree,
`cfg` selects the winner in the caller's crate. For targets outside the
model, ordinary requests use a portable fallback.
Estimates come from isolated release builds with LLVM 23.1.8. The macro
does not inspect the compiler's output. CPU features, optimization flags,
and inlining can all change the code.

## Which inputs can affect the trace?

```rust
# #[cfg(all(superoptimize_measured, any(target_arch = "x86_64", target_arch = "aarch64")))]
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

For a sum the overflow test depends on both operands. On Thumbv7-M,
declaring both public admits the 18-byte original. Keeping either secret
requires a fixed trace, so the optimizer widens the sum and uses 30 bytes.
In `scale`, marking `factor` public still requires the trace to be
independent of `x`.

For RV32IMAC subtraction, marking both operands public lets `size`
choose a 24-byte implementation that branches on overflow. The
26-byte original uses one fewer instruction and wins for `speed`.
With either operand secret, both objectives choose the 30-byte
fixed sequence.

```rust
# #[cfg(superoptimize_measured)]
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

Negation, addition, subtraction, and all three products admit secret
inputs on all eleven profiles.
On Thumbv7-M, LLVM predicates the ordinary sum and both corrections
based on a wrapping sum. Widening before adding retains the overflow
bit and lets us reuse the overflow mask from `scale`. That costs
30 bytes for secret inputs. Two public operands let us keep the
18-byte original. Subtraction has the same tradeoff on this target.

RV32I lacks a multiply instruction. The 88-byte version of `scale`
calls a helper whose trace is unknown. Even two public inputs cannot
admit that helper under `constant_time`. Instead, seven signed averages
and a final saturating addition give the same result without a call.
The measured function takes 244 bytes. The
[proof](https://github.com/shikaku-lang/shikaku/blob/main/lean/superoptimize/riscv/Halving.lean)
explains why rounding down after every average is exact.

With signed coefficients, Thumbv6-M and RV32I use 31 averages and
a final saturating subtraction to avoid an opaque multiply helper.
On RV64GC, the 20-byte Q31 original branches on the product. Marking
both inputs public admits that branch. With either input secret the
optimizer chooses the 22-byte correction instead.

The pi32v2 profile still rejects constant-time magnitude and shifts
because their traces are unmodeled.

The macro applies a `cfg` guard in the caller. For `constant_time`, a
compile-time assertion also requires Cargo's destination triple to match
the [measured profile](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize/probes).
For example, `thumbv8m.main-none-eabihf` has the same ABI and atomic
widths as `thumbv7em-none-eabihf`. Its subtraction can predicate an
instruction on secret overflow, so it cannot use the Thumbv7E-M trace.
An unmeasured triple or a missing recipe causes a compile error, even
for public inputs. Ordinary `size` and `speed` requests remain available.

Use `constant_time` on free functions. The macro requests
`#[inline(never)]` and rejects conflicting inline hints. Keeping the
call alone proved insufficient. When the only caller passed a public
zero on the left, LLVM specialized the subtraction anyway. Both MIN
and MIN + 1 return MAX, yet the generated code branched on the secret
right operand.

The macro also takes the function's address in a `#[used]` static
so the compiler sees a use with unknown arguments. That pointer can
add data to the binary. The cost table counts the function body alone.
CI checks the linked Thumb-1 caller and callee with and without LTO,
at optimization levels `3` and `s`. Neither hint enforces this boundary
on arbitrary builds.

The target check assumes the standard target definitions. The triple alone
does not identify a custom target, CPU features, compiler, or flags.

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

The reference shift model uses a count of 32, putting bit 31 in carry. The Rust
function exposes only the word. Its expansion can stop at 31, the
largest legal shift count for an `i32`.

## Can I run the search myself?

Yes. The default `derive` feature re-exports the attribute from
`superoptimize-derive`. To use just the allocation-free
`superoptimize-core` API through this crate, disable default features.
The same code works with `derive` enabled.

```toml
[dependencies]
superoptimize = { version = "0.0.2", default-features = false }
```

Choose the target explicitly. On RV32IMAC, the 24-byte subtraction
branches on overflow. With either operand secret the search rejects
that branch and selects the 30-byte XOR correction.

```rust
use superoptimize::{Goal, Operation, Optimizer, Recipe, Request, Target};

const SUB: Request = Request {
    operation: Operation::Difference,
    goal: Goal::Size,
    constant_time: true,
    public_input: false,
};

let optimizer = Optimizer::new().unwrap();
assert_eq!(optimizer.search(Target::Rv32imac, SUB).unwrap(), Some(Recipe::Xor));
const _: () = assert!(SUB.verify(Target::Rv32imac, Recipe::Xor));
const _: () = assert!(!SUB.verify(Target::Rv32imac, Recipe::Blend));
```

Set `public_input` only when **all** operands are public. The modeled
binary observations can depend on either one. A request with no
eligible recipe returns `Ok(None)`. The core still depends on `shikaku`
for its public `Error` type. Existing callers can keep the same
`Result` signatures for `Optimizer::new` and `Optimizer::search`.

## Where does Shikaku run?

Shikaku compiles the [cost and disclosure policy](https://github.com/shikaku-lang/shikaku/blob/main/superoptimize/policy.shk)
ahead of time to [`Inputs::fits`](https://github.com/shikaku-lang/shikaku/blob/main/rust/superoptimize-core/src/policy.rs),
a Rust `const fn`. The build host enumerates candidates, calling that
function with each proposal's cost and observations. The predicate
never receives the application input. The scan tightens its cost
bound after each success.

The core crate ships both generated predicates. Only the
[repository tests](https://github.com/shikaku-lang/shikaku/blob/main/tests/superoptimize/vm.rs)
need the bytecode and interpreter.

For each target the proposed recipe is a compact certificate. In the
selected `cfg` branch, a `const` assertion calls `Request::verify` with
the original request, the profile, and the recipe. It looks up the
costs and trace classifications again. The same generated predicate
must accept the proposal, and no other eligible entry may be cheaper
or precede it at equal cost. A bad certificate fails compilation even
if the function is never called. An ordinary portable fallback reuses
the pi32v2 choice and only certifies it against that reference profile.
`none` skips both search and verification.

The [emitter](https://github.com/shikaku-lang/shikaku/blob/main/rust/superoptimize-derive/src/window.rs)
also generates `const` assertions for the expressions it synthesizes.
For addition and subtraction it checks bit 31 on all eight triples
of sign bits. AND, OR, and XOR cannot move a lower bit into that
position. For the selector or blend it varies the low bit of the
wrapped word, its sign, and the mask independently. Each of the eight
examples checks the whole result against the word or the limit.

We still rely on the macro to recognize the source and emit the
surrounding arithmetic correctly. The [Lean checker](https://github.com/shikaku-lang/shikaku/tree/main/lean/superoptimize)
separately certifies the isolated functions after code generation.
These checks leave the final binary of an arbitrary caller open.

For shifts, a second [predicate](https://github.com/shikaku-lang/shikaku/blob/main/superoptimize/pi32v2/asr.shk)
checks which of the 32 count fields preserves the machine state. The
optimizer calls [`Inputs::replaces`](https://github.com/shikaku-lang/shikaku/blob/main/rust/superoptimize-core/src/checker.rs).
The assertion checks both source counts and the effective count
before projecting 32 to 31 for the Rust shift. The repository tests
compare that evaluator with the development VM on both decoded instructions
and raw bytes. The minimum proof covers the modeled shift instruction
set. For saturation, the search minimizes only over the measured
candidates for that operation and profile.

Licensed under either the MIT or Apache License, Version 2.0, at your option.

`superoptimize` was developed with assistance from OpenAI Codex.
