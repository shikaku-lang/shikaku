# Shikaku programs for superoptimize

A compiler emits `88 bf` on pi32v2. Is that the instruction we wanted?
It shifts register `r0` right by 31, copying the sign bit. In
[saturating addition](pi32v2/add.shk), that turns an overflow bit
into a mask. Changing just the last byte to `be` would copy a second
bit into the mask. The instruction would still decode, but the
function could return the wrong sum.

The [bootstrapping guide](../docs/BOOTSTRAPPING.md#a-shikaku-program-can-check-another-shikaku-program)
checks a proposed translation of a time window into Shikaku bytecode.
Here we apply the same idea to native instructions. In both cases
the host must supply the intended operation independently of the
code under review.

| Question | Shikaku source | Lean proof |
| --- | --- | --- |
| Does the candidate meet the cost and disclosure limits? | [`fits`](policy.shk) | [Decision and minimum](../lean/superoptimize/Policy.lean) |
| Can one shift replace two, preserving carry? | [Decoded fields](pi32v2/asr.shk) and [instruction bytes](pi32v2/asr-bytes.shk) | [Shift search](../lean/superoptimize/pi32v2/Shift.lean) |
| Do the instructions implement saturating addition and fixed-point scaling? | [All eleven targets](#how-do-the-targets-add-and-scale) | [Shared arithmetic](../lean/superoptimize/Saturation.lean) |

The [Rust macro](../rust/superoptimize/) runs `fits` on the build host
and uses a generated evaluator for the decoded shift rule. We run the
binary patterns separately against [compiler output](../tests/superoptimize/probes/).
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
| pi32v2 | [22 bytes](pi32v2/add.shk) ([proof](../lean/superoptimize/pi32v2/Arithmetic.lean)) | [26 bytes](pi32v2/scale.shk) ([proof](../lean/superoptimize/pi32v2/Arithmetic.lean)) | [24 bytes](pi32v2/subtract.shk) ([proof](../lean/superoptimize/pi32v2/Subtract.lean)) |

Keep shared predicates here. Put instruction patterns under the
architecture name and use the operation as the filename. For example,
pair `aarch64/negate.shk` with its model in `lean/superoptimize/aarch64/`.
