# Shikaku programs for superoptimize

A compiler emits `88 bf` on pi32v2. Is that the instruction we wanted?
It shifts register `r0` right by 31, copying the sign bit. In a
[saturating mixer](pi32v2/mix.shk), that turns an overflow bit into
a mask. Changing just the last byte to `be` would copy a second bit
into the mask. The instruction would still decode, but the mixer could
return the wrong count.

The [bootstrapping guide](../docs/BOOTSTRAPPING.md#a-shikaku-program-can-check-another-shikaku-program)
checks a proposed translation of a time window into Shikaku bytecode.
Here we apply the same idea to native instructions. In both cases
the host must supply the intended operation independently of the
code under review.

| Question | Shikaku source | Lean proof |
| --- | --- | --- |
| Does the candidate meet the cost and disclosure limits? | [`fits`](policy.shk) | [Decision and minimum](../lean/superoptimize/Policy.lean) |
| Can one shift replace two, preserving carry? | [Decoded fields](pi32v2/asr.shk) and [instruction bytes](pi32v2/asr-bytes.shk) | [Shift search](../lean/superoptimize/pi32v2/Shift.lean) |
| Did it emit the reviewed Thumbv7-M mix? | [`mix`](thumbv7m/mix.shk) | [Adding with carry](../lean/superoptimize/thumbv7m/Mix.lean) |
| Did it emit the reviewed pi32v2 gain and mix? | [`gain`](pi32v2/gain.shk) and [`mix`](pi32v2/mix.shk) | [Scaling and addition](../lean/superoptimize/pi32v2/Arithmetic.lean) |

The [Rust macro](../rust/superoptimize/) runs `fits` on the build host
and uses a generated evaluator for the decoded shift rule. We run the
binary patterns separately against [compiler output](../tests/superoptimize/probes/).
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
| `thumbv7em-none-eabihf` | [thumbv7em/negate.shk](thumbv7em/negate.shk) | 12 | [Thumb-2 with DSP](../lean/superoptimize/thumbv7em/Negate.lean) |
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

Keep shared predicates here. Put instruction patterns under the
architecture name and use the operation as the filename. For example,
pair `aarch64/negate.shk` with its model in `lean/superoptimize/aarch64/`.
