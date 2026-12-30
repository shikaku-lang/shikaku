# Can the compiled code reveal which input needs saturation?

Both saturating absolute value and saturating negation need a correction
at `i32::MIN`. A compiler could return the [proved value](../../../lean/superoptimize/Abs.lean)
for every input and still branch on that one case. Use BINSEC's
`checkct` plugin to check the control flow and data addresses of the
[compiled functions](../probes/magnitude.rs). Saturating addition,
subtraction, and fixed-point scaling with unsigned or signed coefficients
also depend on a second input. Can either argument change the trace?

Run from `tests/superoptimize` with Rust, GNU `nm`, and
[BINSEC](https://github.com/binsec/binsec/releases/tag/0.11.2) with `checkct` enabled.
Check that `binsec -checkct-help` lists `-checkct-features`. Select one
target with its Rust standard library installed, then repeat for the other.

```sh
target=x86_64-unknown-linux-gnu
# target=aarch64-unknown-none
arch=${target%%-*}
work=$(mktemp -d)
cargo rustc --release --locked --lib --target "$target" -- \
  -Copt-level=3 -Cpanic=abort -Ccodegen-units=1 -Clink-dead-code=yes \
  --emit=obj="$work/probes.o"
rustc --target "$target" --edition=2024 --crate-type=lib \
  -Copt-level=3 -Cpanic=abort -Ccodegen-units=1 -Clink-dead-code=yes \
  --emit=obj="$work/control.o" binsec/control.rs
lld="$(rustc --print target-libdir)/../bin/rust-lld"
```

Link each function separately under the name `probe` so the check follows
any aliases LLVM created for identical functions. The digit before the
name in a Rust symbol ends its length prefix. Match that digit so that
`baseline` won't also select `negate_baseline`.

The [x86-64](x86_64.binsec) and [AArch64](aarch64.binsec) entry states
mark both argument registers (`edi` and `esi`, or `w0` and `w1`) as
independent secrets. Addition and subtraction use both 32-bit words.
The three product probes multiply the signed first word by a fraction
encoded in the second word.

| Probe | Coefficient | Divisor |
| --- | --- | ---: |
| `scale_ct` | Unsigned low byte | 128 |
| `product15_ct` | Signed low 16 bits | 32768 |
| `product31_ct` | Signed 32-bit word | 2147483648 |

Varying all 32 bits includes every valid coefficient and checks for
trace dependence on the unused upper bits as well. Each
[signed product](../probes/product.rs) saturates only when both
arguments take their minimum values. A special branch for this pair
could preserve every answer and still disclose the exceptional case.
Unary functions ignore the second register. Exploration stops on
return to a fixed address.

## Would the same check catch a leak?

The [negative controls](control.rs) each branch on one argument.
`branch` uses the first word's minimum value. `factor_branch` returns
`x` for every factor but takes a different path when the factor is zero.
Both use `black_box` to encourage LLVM to keep the branch. Check for
both leaks because a compiler change could remove either one.

```sh
for entry in magnitude_ct negate_ct add_ct scale_ct subtract_ct product15_ct product31_ct \
             sum_xor sum_blend difference_xor difference_blend branch factor_branch; do
  case "$entry" in
    branch|factor_branch) object="$work/control.o" ;;
    *) object="$work/probes.o" ;;
  esac
  symbol=$(nm -jg --defined-only "$object" | grep "[0-9]$entry")
  "$lld" -flavor gnu --gc-sections --defsym="probe=$symbol" -e probe \
    "$object" -o "$work/$entry"
  binsec -sse -checkct -checkct-features control-flow,memory-access \
    -sse-script "binsec/$arch.binsec" -sse-depth 64 -sse-timeout 30 \
    "$work/$entry" > "$work/$entry.log" 2>&1
  grep -F 'reached address 0xffff0000' "$work/$entry.log"
  grep -F '[checkct:result]' "$work/$entry.log"
done
```

CI requires a single secure path for each attributed probe on both
targets. Both profiles keep LLVM's original sum and difference, so also
check the XOR and blend candidates separately. The negative controls
must still reveal each argument independently.

## Results

These runs used rustc 1.101.0, LLVM 23.1.8, and BINSEC 0.11.2
(`dfe4739`). These measurements predate the retained pointers.
The probes now force each synthesized mask through the same
[emitter](../../../rust/superoptimize-derive/src/emit.rs) as the
attribute. CI repeats the trace checks on the resulting binaries.
To check the four original Rust expressions too, include
`baseline negate_baseline add_baseline scale_baseline` in the loop.

| Probe | x86-64 | AArch64 |
| --- | --- | --- |
| `magnitude_ct` | Secure, 1 path | Secure, 1 path |
| `negate_ct` | Secure, 1 path | Secure, 1 path |
| `add_ct` | Secure, 1 path | Secure, 1 path |
| `subtract_ct` | Secure, 1 path | Secure, 1 path |
| `sum_xor` and `sum_blend` | Secure, 1 path each | Secure, 1 path each |
| `difference_xor` and `difference_blend` | Secure, 1 path each | Secure, 1 path each |
| `product15_ct` and `product31_ct` | Secure, 1 path each | Secure, 1 path each |
| `scale_ct` | Secure, 1 path | Secure, 1 path |
| `branch` | Branch leak, 2 paths | Branch leak, 2 paths |
| `factor_branch` | Branch leak, 2 paths | Branch leak, 2 paths |
| `baseline` | Branch leak, 2 paths | Secure, 1 path |
| `negate_baseline` | Secure, 1 path | Secure, 1 path |
| `add_baseline` | Secure, 1 path | Secure, 1 path |
| `scale_baseline` | Secure, 1 path | Secure, 1 path |

The x86-64 magnitude rewrite eliminates a secret-dependent branch.
The other three baselines already passed on both targets. For example,
the negation rewrite [uses fewer bytes on x86-64](../probes/) while
preserving that verdict.

BINSEC can exit successfully when it finds a leak. [CI](../../../.github/workflows/superoptimize.yml)
requires a secure verdict for each attributed function, a reported control
flow leak in each negative control, and a return on every path. Baselines
are optional comparisons. These results cover control flow and data addresses
in these linked functions. Instruction latencies, including multiply
latency, speculative execution, callers, and other builds remain outside
the scope of this check.
