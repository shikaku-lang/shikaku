# superoptimize

Search for a cheaper way to compute the same integer result at compile
time. The attribute runs on the build host and emits ordinary Rust for
the caller. It works with `no_std` and requires no local Lean installation.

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
The [proof](https://github.com/shikaku-lang/shikaku/blob/main/tests/superoptimize/Abs.lean)
checks both identities for all 32-bit inputs.

The search considers XOR, wrapping addition, and the original expression
in that order. It keeps the first candidate at the minimum modeled cost.
These [measurements](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize/probes)
include the return instruction.

| Target | Original bytes | Selected bytes | Original instructions | Selected instructions |
| --- | ---: | ---: | ---: | ---: |
| x86-64 | 28 | 15 | 12 | 7 |
| AArch64 | 24 | 16 | 6 | 4 |
| Thumbv6-M | 36 | 16 | 15 | 8 |
| Thumbv7E-M | 16 | 16 | 7 | 7 |
| RV32IMAC | 36 | 16 | 11 | 6 |
| RV64GC | 32 | 16 | 10 | 6 |
| pi32v2 | 40 | 14 | 14 | 5 |

## How do I invert a sample's polarity?

For signed 32-bit samples, a polarity inversion exchanges positive and
negative values. The opposite of `i32::MIN` is 2^31, just outside the
range. Saturating negation maps it to `i32::MAX`.

```rust
use superoptimize::superoptimize;

#[superoptimize(size)]
const fn invert(sample: i32) -> i32 {
    sample.saturating_neg()
}

assert_eq!(invert(7), -7);
assert_eq!(invert(-7), 7);
assert_eq!(invert(i32::MIN), i32::MAX);
```

A negative result is ordinary here. How can we distinguish it from
overflow? Call the wrapping negative `n`. For any nonzero input other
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
[measurements for all seven targets](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize/probes).

## What can I annotate?

Use one primitive `i32` parameter and return an `i32`. The entire body
must be `x.saturating_abs()`, `x.saturating_neg()`, or two arithmetic
right shifts of the parameter by unsuffixed integer literals in 1
through 31. Other expressions cause a compile error.

- `#[superoptimize(size)]` minimizes estimated encoded bytes.
- `#[superoptimize(speed)]` minimizes static instruction count. Measure
  cycles in your application before drawing conclusions about speed.
- `#[superoptimize(none)]` passes a function through for comparison.

The search chooses an expression for each target. When profiles disagree,
`cfg` selects the winner in the caller's crate. For targets outside the
model, ordinary requests use the first profile's portable expression.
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

For example, the measured x86-64 baseline branches on the argument.
Declaring it public admits that baseline, but the correction still costs
less. The Thumbv7E-M magnitude candidates all use conditional execution
under an IT instruction. The model conservatively counts that as an
observation. Only the public request admits a magnitude on this profile.

Saturating negation admits a secret input on all seven measured profiles.
On Thumbv7E-M the subtraction runs unconditionally. On pi32v2 the XOR
correction uses only registers and a return. The pi32v2 profile still
rejects constant-time requests for magnitude and shifts because those
traces are unmodeled.

The macro applies a `cfg` guard in the caller. These selectors identify
target families. For example, the two bare-metal Arm profiles use the
ABI and availability of 32-bit atomics as proxies. Thumbv8-M Mainline
can match the same selector as Thumbv7E-M. RISC-V profiles require the
bare-metal ISA features reported by rustc. Older compilers may omit
floating-point features and reject RV64GC. A selector with no admitted
recipe produces a compile error.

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

The [Lean model and proofs](https://github.com/shikaku-lang/shikaku/tree/main/tests/superoptimize)
compare all registers and four flags across the two instruction sequences.
For `0x4000_0000`, bit 30 is set and bit 31 is clear. A shift by 31
returns zero and puts bit 30 in carry. Shifting once more still returns
zero but clears carry. A branch on carry could tell the difference.

The pi32v2 witness shifts by 32, putting bit 31 in carry. The Rust
function exposes only the word. Its expansion can stop at 31, the
largest legal shift count for an `i32`.

## Where does Shikaku run?

The build host enumerates candidates. For each profile the Shikaku VM
checks a [cost and disclosure predicate](https://github.com/shikaku-lang/shikaku/blob/main/examples/superoptimize.shk)
on each proposal. The host supplies costs and observations. The predicate
never receives the application input. The scan tightens its cost bound
after each success. No search or interpreter ships in the target code.

For shifts, a second [predicate](https://github.com/shikaku-lang/shikaku/blob/main/examples/asr.shk)
checks which of the 32 count fields preserves the machine state. The
macro runs its generated Rust evaluator. The repository tests compare
that evaluator with the development VM on both decoded instructions
and raw bytes. The minimum proof covers the modeled shift instruction
set. Each saturation search compares only the three listed expressions.

Licensed under either the MIT or Apache License, Version 2.0, at your option.
