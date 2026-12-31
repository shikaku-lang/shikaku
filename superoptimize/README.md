# Shikaku programs for superoptimize

[superoptimize](../rust/superoptimize/) searches for cheaper ways to
compute an integer result. Shikaku policies check proposed choices
during the build. Separate [binary patterns](../docs/BINARY.md)
check the machine instructions the compiler emits in our tests.

## What can a pattern tell us?

The [bootstrapping guide](../docs/BOOTSTRAPPING.md#a-shikaku-program-can-check-another-shikaku-program)
checks a proposed translation of a time window into Shikaku bytecode.
Here we apply the same idea to native instructions. In both cases
the host must supply the intended operation independently of the
code under review.

## Check the shift in a saturating negation

Negating the smallest signed 32-bit integer would put the result
one above the largest. A *saturating* negation returns that largest
integer instead. The correction must apply to exactly one input.

In the [AArch64 example](aarch64/negate.shk), W8 holds the wrapping
opposite of the input. W9 holds the bitwise AND of the input and W8.
Only the smallest integer and its wrapping opposite are both negative,
so the sign bit of W9 tells us exactly when to correct W8.

Look for `00 7d 89 4a` in the compiler output. It decodes as
`EOR W0, W8, W9, ASR #31`. Shifting W9 right by 31 copies its sign
bit into every position. XOR with that mask leaves W8 alone or flips
every bit, turning `0x80000000` into `0x7fffffff`.

Change `7d` to `79` and the shift drops to 30. For an input of
`0x40000000`, W9 holds `0x40000000`. Shifting by 30 gives 1, so the
XOR flips a bit even though the opposite fits. The pattern reads the
six-bit shift amount from the second byte and requires exactly 31.

## Where is each rule checked?

| Question | Shikaku source | Lean proof |
| --- | --- | --- |
| Does the candidate meet the cost and disclosure limits? | [`fits`](policy.shk) | [Decision and minimum](../lean/superoptimize/Policy.lean) |
| Can one shift replace two, preserving carry? | [Decoded fields](pi32v2/asr.shk) and [instruction bytes](pi32v2/asr-bytes.shk) | [Shift search](../lean/superoptimize/pi32v2/Shift.lean) |
| Do the instructions implement saturating addition and fixed-point scaling? | [All eleven targets](#how-do-the-targets-add-and-scale) | [Shared arithmetic](../lean/superoptimize/Saturation.lean) |
| Which signed fractional products overflow? | [Q15 and Q31 patterns](#how-do-the-targets-multiply-by-signed-fractions) | [Product bounds and correction](../lean/superoptimize/Product.lean) |

The [Rust macro](../rust/superoptimize/) calls two predicates that
Shikaku compiles to Rust ahead of time. Read the [cost decision](../rust/superoptimize-core/src/policy.rs)
and [decoded shift rule](../rust/superoptimize-core/src/checker.rs) in
the core crate. [The tests](../tests/superoptimize/vm.rs) run the same
policies in the VM and compare decisions. We run the binary patterns
separately against [compiler output](../tests/superoptimize/probes/).
The [compiler proof](../lean/superoptimize/Source.lean) connects the
decision of the Lean VM to the checked source of each pattern.
A pattern can recognize the intended instructions even if our model of
those instructions is wrong. See [how we check the proofs](../lean/superoptimize/)
and [what remains unproved](../rust/superoptimize/#what-have-we-proved).

## What does saturating negation look like?

The opposite of `i32::MIN` cannot fit in an `i32`. The caller wants
`i32::MAX` for that one input. On Armv7E-M a saturating subtraction
from zero does the job. On Armv7-M we check that a shifted XOR uses
the sign bit of the AND of the input and its wrapping opposite. Both
machines execute Thumb-2, but the programs differ.

| Target | Shikaku pattern | Bytes | Lean model |
| --- | --- | ---: | --- |
| `armv7a-none-eabi` | [arm/negate.shk](arm/negate.shk) | 20 | [A32](../lean/superoptimize/arm/Negate.lean) |
| `aarch64-unknown-none` | [aarch64/negate.shk](aarch64/negate.shk) | 16 | [A64](../lean/superoptimize/aarch64/Negate.lean) |
| `thumbv6m-none-eabi` | [thumbv6m/negate.shk](thumbv6m/negate.shk) | 14 | [Thumb-1](../lean/superoptimize/thumbv6m/Negate.lean) |
| `thumbv7m-none-eabi` | [thumbv7m/negate.shk](thumbv7m/negate.shk) | 14 | [Thumb-2](../lean/superoptimize/thumbv7m/Negate.lean) |
| `thumbv7em-none-eabihf` | [thumbv7em/negate.shk](thumbv7em/negate.shk) | 12 | [Thumb-2 with QSUB](../lean/superoptimize/thumbv7em/Negate.lean) |
| `i686-unknown-linux-gnu` | [x86/negate.shk](x86/negate.shk) | 16 | [i686 stack argument](../lean/superoptimize/x86/Negate.lean) |
| `x86_64-unknown-linux-gnu` | [x86_64/negate.shk](x86_64/negate.shk) | 12 | [x86-64 register argument](../lean/superoptimize/x86_64/Negate.lean) |
| `riscv32i-unknown-none-elf` | [rv32i/negate.shk](rv32i/negate.shk) | 20 | [RV32I](../lean/superoptimize/riscv/Negate.lean) |
| `riscv32imac-unknown-none-elf` | [rv32imac/negate.shk](rv32imac/negate.shk) | 12 | [RV32 with compressed instructions](../lean/superoptimize/riscv/Negate.lean) |
| `riscv64gc-unknown-none-elf` | [rv64gc/negate.shk](rv64gc/negate.shk) | 14 | [RV64 with compressed instructions](../lean/superoptimize/riscv/Negate.lean) |
| `pi32v2-unknown-none` | [pi32v2/negate.shk](pi32v2/negate.shk) | 12 | [pi32v2](../lean/superoptimize/pi32v2/Arithmetic.lean) |

Each pattern decodes the forms used by one complete function. It checks
opcodes, register assignments, immediates, and the return. For example,
the i686 pattern checks the stack displacement as well as the load.
The [driver](../lean/superoptimize/Images.lean) also requires the exact
bytes used in the proof. A different instruction selection needs review.

## How do the targets add and scale?

Saturating addition clips the exact sum of two signed integers to
the `i32` range. Fixed-point scaling computes `floor(x * factor / 128)`
and clips it to the same range. The unsigned byte `factor` represents
a multiplier of `factor / 128`. A factor of 128 preserves `x`. A factor
of 64 halves it, rounding down even when `x` is negative.

On RV32I the compiler calls a multiplication helper for the ordinary
scaling expression. For `constant_time`, the
[seven averages](../lean/superoptimize/riscv/Halving.lean) use no
multiply at all.

Each cell links to the pattern and the value proof for the complete
`add_ct`, `subtract_ct`, or `scale_ct` function. Sizes include the return.

| Profile | Saturating addition | Fixed-point scaling | Saturating subtraction |
| --- | --- | --- | --- |
| Armv7-A (A32) | [16 bytes](arm/add.shk) ([proof](../lean/superoptimize/arm/Add.lean)) | [56 bytes](arm/scale.shk) ([proof](../lean/superoptimize/arm/Scale.lean)) | [16 bytes](arm/subtract.shk) ([proof](../lean/superoptimize/arm/Subtract.lean)) |
| AArch64 | [20 bytes](aarch64/add.shk) ([proof](../lean/superoptimize/aarch64/Add.lean)) | [40 bytes](aarch64/scale.shk) ([proof](../lean/superoptimize/aarch64/Scale.lean)) | [20 bytes](aarch64/subtract.shk) ([proof](../lean/superoptimize/aarch64/Subtract.lean)) |
| Thumbv6-M | [30 bytes](thumbv6m/add.shk) ([proof](../lean/superoptimize/thumbv6m/Add.lean)) | [52 bytes](thumbv6m/scale.shk) ([proof](../lean/superoptimize/thumbv6m/Scale.lean)) | [30 bytes](thumbv6m/subtract.shk) ([proof](../lean/superoptimize/thumbv6m/Subtract.lean)) |
| Thumbv7-M | [30 bytes](thumbv7m/add.shk) ([proof](../lean/superoptimize/thumbv7m/Add.lean)) | [40 bytes](thumbv7m/scale.shk) ([proof](../lean/superoptimize/thumbv7m/Scale.lean)) | [30 bytes](thumbv7m/subtract.shk) ([proof](../lean/superoptimize/thumbv7m/Subtract.lean)) |
| Thumbv7E-M | [10 bytes](thumbv7em/add.shk) ([proof](../lean/superoptimize/thumbv7em/Add.lean)) | [40 bytes](thumbv7em/scale.shk) ([proof](../lean/superoptimize/thumbv7em/Scale.lean)) | [10 bytes](thumbv7em/subtract.shk) ([proof](../lean/superoptimize/thumbv7em/Subtract.lean)) |
| x86 | [26 bytes](x86/add.shk) ([proof](../lean/superoptimize/x86/Add.lean)) | [36 bytes](x86/scale.shk) ([proof](../lean/superoptimize/x86/Scale.lean)) | [27 bytes](x86/subtract.shk) ([proof](../lean/superoptimize/x86/Subtract.lean)) |
| x86-64 | [17 bytes](x86_64/add.shk) ([proof](../lean/superoptimize/x86_64/Add.lean)) | [41 bytes](x86_64/scale.shk) ([proof](../lean/superoptimize/x86_64/Scale.lean)) | [18 bytes](x86_64/subtract.shk) ([proof](../lean/superoptimize/x86_64/Subtract.lean)) |
| RV32I | [48 bytes](rv32i/add.shk) ([proof](../lean/superoptimize/riscv/Add.lean)) | [244 bytes](rv32i/scale.shk) ([proof](../lean/superoptimize/riscv/ScaleByte.lean)) | [48 bytes](rv32i/subtract.shk) ([proof](../lean/superoptimize/riscv/Subtract.lean)) |
| RV32IMAC | [30 bytes](rv32imac/add.shk) ([proof](../lean/superoptimize/riscv/Add.lean)) | [38 bytes](rv32imac/scale.shk) ([proof](../lean/superoptimize/riscv/Scale.lean)) | [30 bytes](rv32imac/subtract.shk) ([proof](../lean/superoptimize/riscv/Subtract.lean)) |
| RV64GC | [32 bytes](rv64gc/add.shk) ([proof](../lean/superoptimize/riscv/Add.lean)) | [30 bytes](rv64gc/scale.shk) ([proof](../lean/superoptimize/riscv/Scale.lean)) | [32 bytes](rv64gc/subtract.shk) ([proof](../lean/superoptimize/riscv/Subtract.lean)) |
| pi32v2 | [22 bytes](pi32v2/add.shk) ([proof](../lean/superoptimize/pi32v2/Arithmetic.lean)) | [26 bytes](pi32v2/scale.shk) ([proof](../lean/superoptimize/pi32v2/Arithmetic.lean)) | [22 bytes](pi32v2/subtract.shk) ([proof](../lean/superoptimize/pi32v2/Subtract.lean)) |

On two targets the [synthesized comparison](../tests/solvers/sat-window/)
also shortens a subtraction that exposes overflow. The
[24-byte RV32IMAC probe](rv32imac/subtract_size.shk) branches around
the correction. The [20-byte pi32v2 probe](pi32v2/subtract_size.shk)
predicates a move. Under `constant_time`, both inputs must be public
to use either sequence. The table above covers the fixed alternatives.

## How do the targets multiply by signed fractions?

The [Rust probes](../tests/superoptimize/probes/product.rs) multiply
a signed 32-bit word by a coefficient in the range [-1, 1). In Q15
the coefficient is an `i16` divided by 2^15. In Q31 it is an `i32`
divided by 2^31. Both probes round down and saturate to `i32`.
For example, multiplying -3 by one half gives -2 in both formats.

The [AArch64 Q31 pattern](aarch64/product31.shk) checks that `SMULL`
forms the signed product in X8 and `ASR` shifts it right by 31. Why
does the [correction](../lean/superoptimize/aarch64/Product.lean)
use two `EOR` instructions? The first combines the high and low
words. The second XORs in the replicated sign of the low word.
For a result that fits, the high word equals that replicated sign,
so the two cancel. At the only overflow, `i32::MIN` times -1,
the high word is zero and the low word is `0x80000000`. XOR with
its replicated sign gives `0x7fffffff`.

Each cell below links to the complete `product15_ct` or `product31_ct`
pattern for two secret operands. The [driver](../lean/superoptimize/Images.lean)
checks these 22 functions alongside the 44 fixed-trace probes and
two public subtractions. Sizes include the return and count each loop body once.

| Profile | Q15 | Q31 | Lean model |
| --- | --- | --- | --- |
| Armv7-A (A32) | [40 bytes](arm/product15.shk) | [32 bytes](arm/product31.shk) | [Long multiply](../lean/superoptimize/arm/Product.lean) |
| AArch64 | [28 bytes](aarch64/product15.shk) | [24 bytes](aarch64/product31.shk) | [Wide shift](../lean/superoptimize/aarch64/Product.lean) |
| Thumbv6-M | [90 bytes](thumbv6m/product15.shk) | [88 bytes](thumbv6m/product31.shk) | [Paired averages](../lean/superoptimize/thumbv6m/Product.lean) |
| Thumbv7-M | [28 bytes](thumbv7m/product15.shk) | [24 bytes](thumbv7m/product31.shk) | [Long multiply](../lean/superoptimize/thumbv7m/Product.lean) |
| Thumbv7E-M | [28 bytes](thumbv7em/product15.shk) | [24 bytes](thumbv7em/product31.shk) | [Shared Thumb-2 code](../lean/superoptimize/thumbv7em/Product.lean) |
| x86 | [24 bytes](x86/product15.shk) | [20 bytes](x86/product31.shk) | [i686](../lean/superoptimize/x86/Product.lean) |
| x86-64 | [30 bytes](x86_64/product15.shk) | [29 bytes](x86_64/product31.shk) | [x86-64](../lean/superoptimize/x86_64/Product.lean) |
| RV32I | [120 bytes](rv32i/product15.shk) | [116 bytes](rv32i/product31.shk) | [Single averages](../lean/superoptimize/riscv/ProductLoop.lean) |
| RV32IMAC | [26 bytes](rv32imac/product15.shk) | [24 bytes](rv32imac/product31.shk) | [Two multiply instructions](../lean/superoptimize/riscv/Product.lean) |
| RV64GC | [20 bytes](rv64gc/product15.shk) | [22 bytes](rv64gc/product31.shk) | [One multiply instruction](../lean/superoptimize/riscv/Product.lean) |
| pi32v2 | [18 bytes](pi32v2/product15.shk) | [16 bytes](pi32v2/product31.shk) | [Register pair](../lean/superoptimize/pi32v2/Product.lean) |

Two targets normally call a helper for the wide multiplication.
The trace model leaves these helpers unclassified. The constant-time
probes use 31 averages and a saturating subtraction instead. Look at
the [RV32I branch](rv32i/product31.shk) after each average and the
[Thumb-1 branch](thumbv6m/product31.shk) between two averages. The
[loop proofs](../lean/superoptimize/#why-do-the-loops-take-different-numbers-of-passes)
explain how both branches can depend solely on a public counter even
when the operands are secret.

## Where should a new pattern go?

Keep shared predicates here. Put instruction patterns under the
architecture name and use the operation as the filename. For example,
pair `aarch64/negate.shk` with its model in `lean/superoptimize/aarch64/`.
