# Where does saturation get smaller?

On AArch64, saturating absolute value takes 24 bytes and six instructions
in the baseline build. The size winner needs 16 bytes and four
instructions. Both counts include the return.

In [magnitude.rs](magnitude.rs), `baseline` and `optimized` have the same
body, `x.saturating_abs()`. The first uses `#[superoptimize(none)]` to
leave LLVM the ordinary Rust expression. The second uses
`#[superoptimize(size)]`. The functions `xor` and `add` let us measure
both candidates independently of the search. The probes and the macro
share the code that emits each recipe.

## Can the caller change a trace?

In [caller.rs](caller.rs) the only call is `subtract(0, y)`. Try
`y = i32::MIN` and `y = i32::MIN + 1`. Both differences saturate
to MAX. Even with a separate call, LLVM specialized the callee on
Thumb-1 and branched on whether `y` was MIN.

The attribute also retains a pointer to the function. On the pinned
build the 30 bytes of the general subtraction survive unchanged.
CI checks the complete 44-byte text section, including the caller's
argument setup, call target, and return. It tries optimization levels
`3` and `s` with LTO disabled, thin LTO, and fat LTO. This is a
regression test for those builds. The per-function costs below omit
the pointer, any other retained data, and caller overhead.

## Measure the object

Run these commands from [tests/superoptimize](../). Use Rust 1.101.0
(`4fe83d837`) with the target installed and LLVM tools that support it.
Replace the triple below to inspect another standard Rust target. Keep
uncalled functions for inspection with `-Clink-dead-code`.

```sh
triple=aarch64-unknown-none
cargo rustc --release --locked --lib --target "$triple" -- \
  -Copt-level=3 -Cpanic=abort -Ccodegen-units=1 -Clink-dead-code=yes \
  --emit=obj=target/"$triple".o,asm=target/"$triple".s
llvm-nm -S --radix=d --demangle target/"$triple".o
llvm-objdump -Cd target/"$triple".o
```

### Do the costs in the search table still match?

The [profile check](../../../rust/superoptimize-core/src/search/measurements.rs)
looks up each recipe in the original object, including candidates that
lose or fail a trace requirement. A change to a losing row can change
the winner. The shift row uses `rescale` as its 23-bit proxy.

Use the matching `llvm-objdump` from Rust's `llvm-tools-preview` component.
CI runs this check on the ten standard targets and uses the
[pi32v2 compiler and LLVM tools](#inspect-pi32v2) for the eleventh.

```sh
bin="$(rustc --print target-libdir)/../bin"
"$bin/llvm-objdump" -tCd --no-show-raw-insn --disassemble-zeroes \
  "target/$triple.o" > "target/$triple.dump"
SUPEROPTIMIZE_DUMP="$PWD/target/$triple.dump" cargo test --locked \
  --manifest-path ../../rust/Cargo.toml -p superoptimize-core --lib compiled_profile -- --ignored
```

For example, the Thumbv6-M Q15 baseline and subtraction Blend each
return at offset `0x24` on the last path. The assembler inserts a
two-byte `mov r8, r8` at `0x26` to align a four-byte literal at `0x28`.
Both functions occupy 44 bytes. The padding and literal contribute
zero instructions. The Q15 baseline has 18 instructions and Blend has
19 because their mixes of two-byte and four-byte instructions differ.
The check counts a call once and excludes the helper's body. It checks
these two costs only. Trace classifications need separate evidence.

### Does the attribute emit the recipe we measured?

Suppose the macro passes the operands to the subtraction blend in
reverse order. The blend can still occupy 24 bytes on x86-64. Ordinary
size builds keep the original subtraction, and the direct probe in
[build.rs](../build.rs) never exercises that argument mapping.

Run [force.sh](../force.sh) from the test crate with one or more
installed targets. For pi32v2 set both `RUSTC` and `LLVM_OBJDUMP`
to the matching tools and run it separately.

```sh
./force.sh x86_64-unknown-linux-gnu thumbv6m-none-eabi
```

The [test](../../../rust/superoptimize-core/src/search/measurements/force.rs)
copies the crates into a temporary directory. It gives each candidate
in turn a unique size advantage. The ordinary `#[superoptimize(size)]`
caller still goes through recognition, binding checks, search, and
the target's constant certificate. No consumer can opt into test prices.

Compare that caller with the direct recipe in the same object, or the
`none` baseline for Original. The shift row compares the 23-bit proxy
with the source pair. Resolve both symbols even if LLVM merged their
bodies. Check the bytes and relocations, since a call can use identical
placeholder bytes for different helpers.

The test counts the expected comparisons directly from the cost tables.
It also requires a real Thumb-1 multiply relocation so a missing listing
cannot make two empty lists agree. The direct probes share the emitter
with the macro, so keep the arithmetic tests, trace checks, and linked
caller checks separate.

### How much does each magnitude recipe cost?

Each cell gives **bytes / static instructions** for a single function.
Use the second column of `llvm-nm` for size. Count instructions on all
paths, including every return. On Thumbv6-M the baseline also contains
two bytes of padding and a four-byte literal. These count only toward
size. LLVM can give identical functions multiple names at one address.

| Target | Baseline | Optimized | XOR | Add | Either shift by 23 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `armv7a-none-eabi` | 28 / 7 | 24 / 6 | 24 / 6 | 24 / 6 | 16 / 4 |
| `aarch64-unknown-none` | 24 / 6 | 16 / 4 | 16 / 4 | 16 / 4 | 8 / 2 |
| `thumbv6m-none-eabi` | 36 / 15 | 16 / 8 | 16 / 8 | 16 / 8 | 8 / 4 |
| `thumbv7m-none-eabi` | 24 / 11 | 16 / 7 | 16 / 7 | 16 / 7 | 8 / 4 |
| `thumbv7em-none-eabihf` | 16 / 7 | 16 / 7 | 16 / 7 | 16 / 7 | 8 / 4 |
| `i686-unknown-linux-gnu` | 30 / 12 | 19 / 8 | 19 / 8 | 19 / 8 | 8 / 3 |
| `x86_64-unknown-linux-gnu` | 28 / 12 | 15 / 7 | 15 / 7 | 15 / 7 | 6 / 3 |
| `riscv32i-unknown-none-elf` | 44 / 11 | 24 / 6 | 24 / 6 | 24 / 6 | 8 / 2 |
| `riscv32imac-unknown-none-elf` | 36 / 11 | 16 / 6 | 16 / 6 | 16 / 6 | 4 / 2 |
| `riscv64gc-unknown-none-elf` | 32 / 10 | 16 / 6 | 16 / 6 | 16 / 6 | 4 / 2 |
| `pi32v2-unknown-none` | 40 / 14 | 14 / 5 | 14 / 5 | 14 / 5 | 4 / 2 |

Thumbv7E-M already has a saturating subtraction, so the baseline ties
both candidates. The last column compares `shift_pair` with `rescale`.
LLVM already combines the shifts on every target. These costs describe
isolated functions at the default target CPU and features. Inlining,
link-time optimization, other compilers, and other flags can change
the result. Static instruction counts give no cycle measurements or
constant-time guarantee.

## What about saturating negation?

The `negate_baseline` probe leaves `x.saturating_neg()` to LLVM. Compare
the two corrections (`negate_xor` and `negate_add`) with the size winner
(`negate_size`) and the winner for a secret input (`negate_ct`, minimizing
instruction count). Compare a public input too (`negate_public`).
All three functions have identical bytes within each profile. The
[patterns and proofs](../../../superoptimize/#what-does-saturating-negation-look-like)
cover those exact bytes. Each cell gives bytes / static instructions.

| Target | Baseline | XOR | Add | Selected | Winner |
| --- | ---: | ---: | ---: | ---: | --- |
| `armv7a-none-eabi` | 20 / 5 | 24 / 6 | 24 / 6 | 20 / 5 | Original |
| `aarch64-unknown-none` | 16 / 4 | 16 / 4 | 20 / 5 | 16 / 4 | XOR |
| `thumbv6m-none-eabi` | 24 / 9 | 14 / 7 | 14 / 7 | 14 / 7 | XOR |
| `thumbv7m-none-eabi` | 20 / 9 | 14 / 6 | 14 / 6 | 14 / 6 | XOR |
| `thumbv7em-none-eabihf` | 12 / 5 | 14 / 6 | 14 / 6 | 12 / 5 | Original |
| `i686-unknown-linux-gnu` | 25 / 9 | 16 / 7 | 16 / 7 | 16 / 7 | XOR |
| `x86_64-unknown-linux-gnu` | 20 / 8 | 12 / 6 | 12 / 6 | 12 / 6 | XOR |
| `riscv32i-unknown-none-elf` | 32 / 8 | 20 / 5 | 20 / 5 | 20 / 5 | XOR |
| `riscv32imac-unknown-none-elf` | 26 / 8 | 12 / 5 | 14 / 5 | 12 / 5 | XOR |
| `riscv64gc-unknown-none-elf` | 20 / 6 | 14 / 5 | 16 / 5 | 14 / 5 | XOR |
| `pi32v2-unknown-none` | 34 / 12 | 12 / 5 | 12 / 5 | 12 / 5 | XOR |

The baseline branches on Thumbv6-M, all three RISC-V profiles, and
pi32v2. Thumbv7-M predicates the subtraction. Armv7-A and Thumbv7E-M
subtract from zero with an unconditional `qsub`, saving one instruction
over either correction. AArch64 folds the sign shift into `eor`, tying
the original. The search visits XOR first and keeps it on a tie.

## How does a second input change the choice?

The two inputs can push a sum past either limit. Compare
`add_baseline` with `sum_xor` and `sum_blend` in [binary.rs](binary.rs).
Both corrections compute the wrapping sum and test whether its sign
differs from **both** inputs. XOR changes only the bits that differ
from the desired saturated result. The blend selects whole words with
complementary masks. [Saturation.lean](../../../lean/superoptimize/Saturation.lean) proves both.

As above, the costs are bytes / static instructions. The last two
columns give the winners for `add_size` and `add_ct`, respectively.
The latter minimizes instructions with two secret arguments. A tie
for either binary operation keeps the original expression.

| Target | Original | XOR | Blend | Size | Speed, constant time |
| --- | ---: | ---: | ---: | --- | --- |
| Armv7-A (A32) | 16 / 4 | 40 / 10 | 40 / 10 | Original | Original |
| AArch64 | 20 / 5 | 36 / 9 | 32 / 8 | Original | Original |
| Thumbv6-M | 18 / 9 | 30 / 15 | 44 / 19 | Original | XOR |
| Thumbv7-M | 18 / 7 | 26 / 11 | 26 / 11 | Original | Wide (30 / 11) |
| Thumbv7E-M | 10 / 4 | 26 / 11 | 26 / 11 | Original | Original |
| x86 | 26 / 8 | 38 / 14 | 33 / 13 | Original | Original |
| x86-64 | 17 / 6 | 29 / 12 | 23 / 9 | Original | Original |
| RV32I | 36 / 9 | 48 / 12 | 40 / 10 | Original | XOR |
| RV32IMAC | 24 / 9 | 30 / 12 | 24 / 10 | Original | XOR |
| RV64GC | 22 / 8 | 32 / 12 | 26 / 10 | Original | XOR |
| pi32v2 | 34 / 15 | 22 / 11 | 20 / 9 | Blend | XOR |

Armv7-A and Thumbv7E-M already use an unconditional `qadd`. On
Thumbv7-M all three ordinary candidates predicate part of the sum.
Only this profile considers `sum_wide`. It preserves bit 32 by widening
before addition, then applies the same mask as the scaling probe below.
The [Thumb-2 pattern](../../../superoptimize/thumbv7m/add.shk) checks
the carry into the high word and the instructions that use it.

On pi32v2 the blend uses conditional execution. Since the condition
depends on both operands, `add_mixed` and `add_left_public` need the XOR
correction even with one public input. Only `add_public` permits the
blend under `constant_time`.

## Can a wide product avoid two wide comparisons?

The `scale_baseline` probe widens the signed integer `x` and the unsigned
byte `factor` before multiplying. The fixed-point multiplier is
`factor / 128`, so an arithmetic shift right by seven rounds the
scaled value down. At most 33 signed bits remain.
In `scale_xor`, compare the upper word with the sign extension of the
lower word. Their XOR is zero for a value that fits and all ones for
either overflow. This gives the same correction mask as for a sum.

Compare `scale_size` with `scale_ct`. Both minimize bytes. The latter
also requires a fixed trace for two secret inputs. The same code wins
for `scale_x_public`, `scale_factor_public`, and `scale_public` on each
of the measured targets.

| Target | Original | XOR | Size | Size, constant time |
| --- | ---: | ---: | --- | --- |
| Armv7-A (A32) | 64 / 16 | 56 / 14 | XOR | XOR |
| AArch64 | 40 / 10 | 44 / 11 | Original | Original |
| Thumbv6-M | 76 / 34 | 42 / 20 | XOR | Split (52 / 26) |
| Thumbv7-M | 52 / 18 | 40 / 14 | XOR | XOR |
| Thumbv7E-M | 52 / 18 | 40 / 14 | XOR | XOR |
| x86 | 62 / 20 | 36 / 12 | XOR | XOR |
| x86-64 | 50 / 11 | 41 / 14 | XOR | XOR |
| RV32I | 140 / 35 | 88 / 22 | XOR | Halve (244 / 61) |
| RV32IMAC | 74 / 27 | 38 / 14 | XOR | XOR |
| RV64GC | 36 / 12 | 30 / 11 | XOR | XOR |
| pi32v2 | 82 / 27 | 26 / 10 | XOR | XOR |

On x86-64 the original wins for `speed`, saving three instructions
at the cost of nine bytes. On Thumbv6-M both wide implementations call
`__aeabi_lmul`. The counts include the call once and exclude the
body of the helper. Its trace is unknown. Only this profile considers
`scale_split`, which computes two smaller products in registers.
Write `x = 256a + b` with `0 <= b < 256`. Then
`floor(x * factor / 128) = 2a * factor + floor(b * factor / 128)`.
This holds even for negative `x` because the first term is an integer.

RV32I calls `__muldi3` for the wide product. Splitting it still calls
`__mulsi3`. Neither helper has a modeled trace. As on Thumbv6-M, the
counts include calls and exclude helper bodies.

## Can we scale without multiplying?

On RV32I, `scale_halves` in [binary.rs](binary.rs) reads the unsigned
factor from the least significant bit up. Start at zero. For each of
bits 0 through 6, average the accumulator with `x` if the bit is set
and with zero otherwise. Bit 0's contribution is halved seven times,
and bit 6's only once. Bit 7 contributes a full `x` when set, so
finish with a saturating addition.

For example, take `x = -5` and `factor = 3`. The first average
gives -3. The second gives -4. Five more halvings give -1, which is
also the floor of -15 / 128. The [rounding proof](../../../lean/superoptimize/riscv/Halving.lean)
shows why this works for every `i32` input and every `u8` factor.

The compiler unrolls all seven averages. The [pattern](../../../superoptimize/rv32i/scale.shk)
checks the shift amounts even where the compiler prepares bit 7 before
bit 6. The [instruction proof](../../../lean/superoptimize/riscv/ScaleByte.lean)
connects those 61 instructions to the same clipped result. The
constant-time search selects this larger function even for two public
inputs because both shorter implementations call unmodeled helpers.

## What does the secret input change?

On x86-64 and AArch64, `magnitude_ct` treats the input as secret and
`magnitude_public` declares it public with `#[public]`. The x86-64
baseline branches on the sign of the input. Declaring the input public
admits that branch, but the XOR candidate still wins on instruction
count. LLVM emits the same code for both functions on each target,
using a conditional move on x86-64 and a conditional negation on AArch64.
[The BINSEC checks](../binsec/) look for secret-dependent control flow
and memory addresses in these and the two-input probes on both targets.

On Armv7-A, Thumbv7-M, and Thumbv7E-M every measured magnitude
uses conditional execution. The [cost model](../../../rust/superoptimize-core/src/search.rs)
treats predication as observable. It admits a public magnitude and
rejects a secret one. CI passes `--cfg probe_rejection` to the probe
crate on these three targets and requires the policy diagnostic for
secret magnitude. On RV32I the constant-time scaling request now succeeds.

## Can subtraction reuse the same three gates?

Compare the [subtraction probes](subtract.rs). For `z = x.wrapping_sub(y)`,
overflow requires a sign change between x and z and opposite signs for
x and y. The [proof](../../../lean/superoptimize/Subtract.lean) includes
the case `y == i32::MIN`. Each cell below counts bytes / instructions.
The last column is the measured `subtract_ct` function with two secrets.

| Target | Original | XOR | Blend | Secret |
| --- | ---: | ---: | ---: | ---: |
| Armv7-A (A32) | 16 / 4 | 40 / 10 | 40 / 10 | 16 / 4 |
| AArch64 | 20 / 5 | 36 / 9 | 32 / 8 | 20 / 5 |
| Thumbv6-M | 18 / 9 | 30 / 15 | 44 / 19 | 30 / 15 |
| Thumbv7-M | 18 / 7 | 28 / 11 | 28 / 11 | Wide (30 / 11) |
| Thumbv7E-M | 10 / 4 | 28 / 11 | 28 / 11 | 10 / 4 |
| x86 | 27 / 9 | 39 / 15 | 34 / 14 | 27 / 9 |
| x86-64 | 18 / 7 | 30 / 13 | 24 / 10 | 18 / 7 |
| RV32I | 36 / 9 | 48 / 12 | 40 / 10 | 48 / 12 |
| RV32IMAC | 26 / 9 | 30 / 12 | 24 / 10 | 30 / 12 |
| RV64GC | 22 / 8 | 32 / 12 | 26 / 10 | 32 / 12 |
| pi32v2 | 28 / 12 | 22 / 11 | 20 / 9 | 22 / 11 |

On RV32IMAC, `difference_public_size` saves two bytes. The
[synthesized overflow test](../../solvers/sat-window/) compiles to two
compressed XORs and a compressed AND. A branch skips the correction
when the result fits. With both inputs public, `speed` keeps the
nine-instruction original and `size` chooses the ten-instruction blend.
With either input secret, the fixed XOR wins both objectives under
`constant_time`.

Only one other target improves on the original for public inputs.
See [the pi32v2 disassembly](#inspect-pi32v2) below. For secrets,
Armv7-M uses a widened difference to avoid conditional execution.
See [the patterns](../../../superoptimize/#how-do-the-targets-add-and-scale)
for the exact bytes checked on each target.

## Which signed product can overflow?

The [signed product probes](product.rs) multiply an `i32` by a signed
fraction. Q15 uses an `i16` coefficient divided by 2^15. Q31 uses an
`i32` coefficient divided by 2^31. In both cases, widen before multiplying
and round down with an arithmetic shift. For example, scaling -3 by
one half gives -2, using either 16384 in Q15 or 1073741824 in Q31.

The multiplier ranges from -1 inclusive to 1 exclusive. The largest
possible magnitude is therefore 2^31, attained only at `i32::MIN` times
-1. The [proof](../../../lean/superoptimize/Product.lean) shows why
the correction needs just two XORs. For a representable result, the
high word equals 32 copies of the low word's sign. Their XOR is zero.
At +2^31, the high word is zero and the low word is `i32::MIN`. Their
signs disagree, so XOR with the resulting all-ones mask gives `i32::MAX`.

Compare `product15_baseline` with `product15_xor` and `product15_ct`,
then repeat with `product31`. Each cell counts bytes / static instructions.
The secret columns show `size, constant_time` with two secret arguments.

| Target | Q15 original | Q15 XOR | Q15 secret | Q31 original | Q31 XOR | Q31 secret |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Armv7-A (A32) | 48 / 12 | 40 / 10 | 40 / 10 | 44 / 11 | 32 / 8 | 32 / 8 |
| AArch64 | 28 / 7 | 28 / 7 | 28 / 7 | 24 / 6 | 24 / 6 | 24 / 6 |
| Thumbv6-M | 44 / 18 | 32 / 15 | 90 / 45 | 44 / 19 | 32 / 15 | 88 / 44 |
| Thumbv7-M | 34 / 13 | 28 / 10 | 28 / 10 | 32 / 12 | 24 / 8 | 24 / 8 |
| Thumbv7E-M | 34 / 13 | 28 / 10 | 28 / 10 | 32 / 12 | 24 / 8 | 24 / 8 |
| x86 | 33 / 9 | 24 / 8 | 24 / 8 | 32 / 9 | 20 / 7 | 20 / 7 |
| x86-64 | 32 / 8 | 30 / 10 | 30 / 10 | 31 / 8 | 29 / 10 | 29 / 10 |
| RV32I | 100 / 25 | 76 / 19 | 120 / 30 | 100 / 25 | 72 / 18 | 116 / 29 |
| RV32IMAC | 50 / 16 | 26 / 10 | 26 / 10 | 50 / 16 | 24 / 9 | 24 / 9 |
| RV64GC | 20 / 7 | 20 / 7 | 20 / 7 | 20 / 7 | 22 / 8 | 22 / 8 |
| pi32v2 | 44 / 15 | 18 / 7 | 18 / 7 | 42 / 14 | 16 / 6 | 16 / 6 |

Without a trace constraint, `size` selects XOR except for Q31 on RV64GC.
The search visits XOR first, breaking ties on AArch64 and on RV64GC for
Q15. The `speed` choices differ only on x86-64, where both originals save
two instructions at the cost of two bytes. That tradeoff survives
`constant_time` because the originals use conditional moves.

Compare the [disclosure probes](magnitude.rs) with suffixes `_left_public`
(public input word), `_mixed` (public coefficient), and `_public` (both).
Each mixed case keeps the secret choice. On RV64GC the shorter Q31
original branches on the product, so only two public arguments permit
it under `constant_time`. That is the only row where declaring both
arguments public changes the constant-time winner.

## How many times does the averaging loop run?

Thumbv6-M and RV32I call `__aeabi_lmul` and `__muldi3`, respectively,
for both wide candidates. The table counts each call once and excludes
the helper body. Its trace is unknown even for two public inputs.
With `constant_time`, both goals select `product15_halves` or
`product31_halves` on these targets.

Shift a Q15 coefficient left by 16 to put its sign in bit 31.
This leaves the multiplier unchanged because 2^16 / 2^31 = 1 / 2^15.
Now both formats use 31 averages, starting with the least significant
bit. The sign bit contributes -1 when set. Finish with a saturating
subtraction of either the input or zero.

The [Thumbv6-M loop](../../../lean/superoptimize/thumbv6m/Product.lean)
computes two averages on each of 15 passes and one on the last.
The [RV32I loop](../../../lean/superoptimize/riscv/ProductLoop.lean)
computes one per pass. Both loops branch on a rotating counter.
For example, the 29 static instructions on RV32I for Q31 comprise
three setup instructions, a 13-instruction loop, and a 13-instruction
finish. That gives 3 + 31 x 13 + 13 = 419 executed instructions.
The loop proofs cover the result and iteration count. Neither count
measures cycles or establishes hardware timing.

## Inspect pi32v2

The synthesized subtraction mask lets this target reuse the second
argument register. Both objectives choose the 20-byte blend for
public inputs. Naming the endpoint before the last XOR in
`difference_regrouped` produces the same predication. With either input
secret, the left-associated XOR keeps the trace fixed at 22 bytes.

Use [pi32v2 Rust](https://github.com/tidelands/pi32v2-rust) 1.101.0-1
(`b06238ccd`) with its matching LLVM tools. This build reproduces
the earlier probes measured with 1.100.1-4 (`ed3fc0aee`) and 1.100.1-3
(`41f5fa6bd`). All three use LLVM 23.1.8. Set
`RUSTC` for the whole Cargo invocation so the host macro and target
use the same compiler.

```sh
RUSTC=/path/to/pi32v2/bin/rustc cargo rustc --release --locked --lib \
  --target pi32v2-unknown-none -- -Copt-level=3 -Cpanic=abort \
  -Ccodegen-units=1 -Clink-dead-code=yes \
  --emit=obj=target/pi32v2.o,asm=target/pi32v2.s
llvm-nm -S --radix=d --demangle target/pi32v2.o
llvm-objdump -Cd target/pi32v2.o
llvm-objdump -tCd --no-show-raw-insn --disassemble-zeroes \
  target/pi32v2.o > target/pi32v2-unknown-none.dump
SUPEROPTIMIZE_DUMP="$PWD/target/pi32v2-unknown-none.dump" cargo test --locked \
  --manifest-path ../../rust/Cargo.toml -p superoptimize-core --lib compiled_profile -- --ignored
```

On pi32v2, `optimized` takes 14 bytes instead of 40, a 65% reduction.
The first two instructions compute the wrapping magnitude in `r0`.
Only `i32::MIN` stays negative. Its sign extends to an all-ones mask,
so XOR turns `0x8000_0000` into `0x7fff_ffff`. Every other magnitude
gets a zero mask. [Abs.lean](../../../lean/superoptimize/Abs.lean) proves both corrections for
all 32-bit inputs under the specified word semantics.

```text
a1 e0 00 00   r1 = 0x0 - r0
34 e4 01 01   r0 = smax(r0, r1)
89 bf         r1 = r0 >>> 31
18 19         r0 ^= r1
80 00         rts
```

For negation, `r1` holds the wrapping opposite of `r0`. AND preserves
the sign bit only when both words are negative, which happens only at
the minimum. The last two arithmetic instructions apply the correction.

```text
r1 = 0x0 - r0
r0 &= r1
r0 = r0 >>> 31
r0 ^= r1
rts
```

Both shift probes emit `88 b7` and a return. [The carry example](../README.md)
explains why `sign_mask` can emit `88 bf` when only the returned word matters.

In `scale_size`, the multiply and arithmetic shift operate on the
register pair `r1_r0`. The next two instructions compare the sign
extension in `r2` with the upper word in `r1`. The resulting mask in
`r3` controls the correction, with no stack traffic or conditional
execution in this build.

```text
r1 = r1.b0 (u)
r1_r0 = r1 * r0 (s)
r1_r0 >>>= 7
r2 = r0 >>> 31
r3 = r2 ^ r1
r2 ^= r0
r2 ^= 2147483648
r2 &= r3
r0 ^= r2
rts
```

For `product31_ct` the quotient has only one possible overflow.
The [pattern](../../../superoptimize/pi32v2/product31.shk) checks
the full six-instruction body. Here `r2` broadcasts the low word's
sign, and the two XORs apply the correction directly.

```text
r1_r0 = r1 * r0 (s)
r1_r0 >>>= 31
r2 = r0 >>> 31
r0 ^= r1
r0 ^= r2
rts
```
