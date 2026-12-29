# Does the compiled magnitude branch on a secret?

[The Lean proof](../Abs.lean) checks the result of the rewrite. A compiler
could preserve that result and still branch on the input. Use BINSEC's
`checkct` plugin to check the control flow and data addresses of the
compiled [`magnitude_ct`](../probes/magnitude.rs) independently.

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
  --emit=obj="$work/magnitude.o"
lld="$(rustc --print target-libdir)/../bin/rust-lld"
```

Link the selected symbol under the name `probe` so the check follows
any aliases LLVM created for identical functions. The [x86-64](x86_64.binsec)
and [AArch64](aarch64.binsec) entry states mark the 32-bit argument
(`edi` or `w0`) secret and supply a fixed return address. Exploration
stops on return to that address.

```sh
entry=magnitude_ct
symbol=$(nm -jg --defined-only "$work/magnitude.o" | grep "$entry")
"$lld" -flavor gnu --gc-sections --defsym="probe=$symbol" -e probe \
  "$work/magnitude.o" -o "$work/$entry"
binsec -sse -checkct -checkct-features control-flow,memory-access \
  -sse-script "binsec/$arch.binsec" -sse-depth 64 -sse-timeout 30 \
  "$work/$entry" > "$work/$entry.log" 2>&1
grep -F 'reached address 0xffff0000' "$work/$entry.log"
grep -F '[checkct:result]' "$work/$entry.log"
```

## Would the same check catch a leak?

The [negative control](control.rs) also computes the saturating magnitude.
It passes the result through `black_box` only when the input is `i32::MIN`.
That encourages LLVM to retain a secret-dependent branch. Check for that
branch on every run because compiler changes can remove it.

```sh
rustc --target "$target" --edition=2024 --crate-type=lib \
  -Copt-level=3 -Cpanic=abort -Ccodegen-units=1 -Clink-dead-code=yes \
  --emit=obj="$work/control.o" binsec/control.rs
symbol=$(nm -jg --defined-only "$work/control.o" | grep branch)
"$lld" -flavor gnu --gc-sections --defsym="probe=$symbol" -e probe \
  "$work/control.o" -o "$work/control"
binsec -sse -checkct -checkct-features control-flow,memory-access \
  -sse-script "binsec/$arch.binsec" -sse-depth 64 -sse-timeout 30 \
  "$work/control" > "$work/control.log" 2>&1
grep -F 'reached address 0xffff0000' "$work/control.log"
grep -F 'has control flow leak' "$work/control.log"
grep -F '[checkct:result] Program status is : insecure' "$work/control.log"
```

## Results

These runs used rustc 1.101.0, LLVM 23.1.8, and BINSEC 0.11.2
(`dfe4739`). To check the ordinary Rust expression too, repeat the first
link and analysis with `entry=baseline`.

| Target | `magnitude_ct` | Negative control | `baseline` |
| --- | --- | --- | --- |
| x86-64 | Secure, 1 path | Branch leak, 2 paths | Branch leak, 2 paths |
| AArch64 | Secure, 1 path | Branch leak, 2 paths | Secure, 1 path |

BINSEC can exit successfully when it finds a leak. [CI](../../../.github/workflows/superoptimize.yml)
requires a secure verdict for `magnitude_ct`, a reported control flow leak
in the negative control, and a return on every path. The baseline is an
optional comparison. These results cover control flow and data addresses
in these linked functions. Instruction latencies, speculative execution,
callers, and other builds remain outside the scope of this check.
