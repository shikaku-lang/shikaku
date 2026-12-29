# Where does saturation get smaller?

In [magnitude.rs](magnitude.rs), `baseline` and `optimized` have the same
body, `x.saturating_abs()`. The first uses `#[superoptimize(none)]` to
leave LLVM the ordinary Rust expression. The second uses
`#[superoptimize(size)]`. The functions `xor` and `add` let us measure
both candidates independently of the search.

## Measure the object

Run these commands from [tests/superoptimize](../). Use Rust 1.101.0
(`4fe83d837`) with the target installed and LLVM tools that support it.
Replace the triple below to inspect another standard Rust target. Keep
uncalled functions for inspection with `-Clink-dead-code`.

```sh
triple=x86_64-unknown-linux-gnu
cargo rustc --release --locked --lib --target "$triple" -- \
  -Copt-level=3 -Cpanic=abort -Ccodegen-units=1 -Clink-dead-code=yes \
  --emit=obj=target/"$triple".o,asm=target/"$triple".s
llvm-nm -S --radix=d --demangle target/"$triple".o
llvm-objdump -Cd target/"$triple".o
```

Each cell gives **bytes / static instructions** for a single function.
Use the second column of `llvm-nm` for size. Count instructions on all
paths, including every return. On Thumbv6-M the baseline also contains
two bytes of padding and a four-byte literal. These count only toward
size. LLVM can give identical functions multiple names at one address.

| Target | Baseline | Optimized | XOR | Add | Either shift by 23 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `x86_64-unknown-linux-gnu` | 28 / 12 | 15 / 7 | 15 / 7 | 15 / 7 | 6 / 3 |
| `aarch64-unknown-none` | 24 / 6 | 16 / 4 | 16 / 4 | 16 / 4 | 8 / 2 |
| `thumbv6m-none-eabi` | 36 / 15 | 16 / 8 | 16 / 8 | 16 / 8 | 8 / 4 |
| `thumbv7em-none-eabihf` | 16 / 7 | 16 / 7 | 16 / 7 | 16 / 7 | 8 / 4 |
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
instruction count). Both searches select the same code on each target.
As above, each cell gives bytes / static instructions.

| Target | Baseline | XOR | Add | Selected | Winner |
| --- | ---: | ---: | ---: | ---: | --- |
| `x86_64-unknown-linux-gnu` | 20 / 8 | 12 / 6 | 12 / 6 | 12 / 6 | XOR |
| `aarch64-unknown-none` | 16 / 4 | 16 / 4 | 20 / 5 | 16 / 4 | XOR |
| `thumbv6m-none-eabi` | 24 / 9 | 14 / 7 | 14 / 7 | 14 / 7 | XOR |
| `thumbv7em-none-eabihf` | 12 / 5 | 14 / 6 | 14 / 6 | 12 / 5 | Original |
| `riscv32imac-unknown-none-elf` | 26 / 8 | 12 / 5 | 14 / 5 | 12 / 5 | XOR |
| `riscv64gc-unknown-none-elf` | 20 / 6 | 14 / 5 | 16 / 5 | 14 / 5 | XOR |
| `pi32v2-unknown-none` | 34 / 12 | 12 / 5 | 12 / 5 | 12 / 5 | XOR |

The baseline branches on Thumbv6-M, both RISC-V targets, and pi32v2.
On Thumbv7E-M it subtracts from zero with an unconditional `qsub`,
saving one instruction over either correction. AArch64 folds the sign
shift into `eor`, tying the original. The search visits XOR first and
keeps it on a tie.

## What does the secret input change?

On x86-64 and AArch64, `magnitude_ct` treats the input as secret and
`magnitude_public` declares it public with `#[public]`. The x86-64
baseline branches on the sign of the input. Declaring the input public
admits that branch, but the XOR candidate still wins on instruction
count. LLVM emits the same code for both functions on each target,
using a conditional move on x86-64 and a conditional negation on AArch64.
[The BINSEC checks](../binsec/) test the compiled `magnitude_ct` and
`negate_ct` for secret-dependent control flow and memory addresses on
both targets.

Thumbv7E-M shows why the distinction matters. Both the baseline and
the corrections use `it mi` to execute an instruction only for negative
inputs. The [cost model](../../../rust/superoptimize/src/search.rs)
treats this predication as observable. It admits a public magnitude
and rejects a secret one.

## Inspect pi32v2

Use [pi32v2 Rust](https://github.com/tidelands/pi32v2-rust) 1.100.1-3
(`41f5fa6bd`) and the matching pi32v2 LLVM tools. Both Rust compilers
use LLVM 23.1.8. Set `RUSTC` for the whole Cargo invocation so the host
macro and target use the same compiler.

```sh
RUSTC=/path/to/pi32v2/bin/rustc cargo rustc --release --locked --lib \
  --target pi32v2-unknown-none -- -Copt-level=3 -Cpanic=abort \
  -Ccodegen-units=1 -Clink-dead-code=yes \
  --emit=obj=target/pi32v2.o,asm=target/pi32v2.s
llvm-nm -S --radix=d --demangle target/pi32v2.o
llvm-objdump -Cd target/pi32v2.o
```

On pi32v2, `optimized` takes 14 bytes instead of 40, a 65% reduction.
The first two instructions compute the wrapping magnitude in `r0`.
Only `i32::MIN` stays negative. Its sign extends to an all-ones mask,
so XOR turns `0x8000_0000` into `0x7fff_ffff`. Every other magnitude
gets a zero mask. [Abs.lean](../Abs.lean) proves both corrections for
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
