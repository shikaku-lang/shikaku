# Rust VM proof boundary

## What is checked?

[VmProof.finish](VmProof.lean) uses the Aeneas translation of
[`finish`](../../rust/src/lib.rs), including `Stack::flag` and
`Stack::pop`. For every possible array and every `usize` length,
the outer Aeneas result must be `ok`. The inner
Rust result must match the following cases.

| Live stack | Rust result |
| --- | --- |
| One flag `b` | `Ok(b)`, including `Ok(false)` |
| One word, identifier, or byte-view index | `Err(TypeMismatch)` |
| Any other length | `Err(InvalidResult)` |

[VmProof.agrees](VmProof.lean) connects that result to
[`executeFinite`](../../lean/Shikaku/Preparation.lean). Its premises
require successful decoding, resource checks, sufficient input tables,
a completed Lean run, and corresponding final stacks. We reverse the
live prefix of the Rust array to put the newest value first. For each
slot we compare the flag value, treating all non-flags alike. A length
larger than the array selects all 32 slots, so it still fails the
singleton check. A proof of word arithmetic would need a stronger
relation.

Neither theorem proves that Rust reaches the corresponding stack.
The decoder, validation, scalar transitions, dispatch loop, byte and
pattern operations, and FFI remain outside the claim.

## Which operations need models?

No project-local Rust models are used. Charon extracts
`Option<&T>::copied` from Rust's standard library. The proof relies on
the pinned Aeneas backend for checked subtraction, slices, `Option`,
`Result`, and the implementation of `?`, as well as on rustc, Charon,
and Aeneas for translation. The guarded `#print axioms` commands check
that each theorem depends only on `propext`, `Classical.choice`, and
`Quot.sound`. They cannot detect an incorrect library definition.

If an operation lacks a translation, first try including its Rust
definition or using an equivalent supported construct. Record any
necessary handwritten models here, keep them together, and compare
them against the Rust test cases. State any assumed behavior in the
theorem's hypotheses.

## How do I reproduce the work list?

From `tests/aeneas`, follow the [pinned setup](README.md) through
translation. Generate split files in fresh directories so an old
template cannot appear in a new run.

```sh
out=$(mktemp -d)
mkdir -p "$out/finish" "$out/step"
aeneas -backend lean -split-files -warnings-as-errors -checks -strict-joins \
  -dest "$out/finish" .lake/vm.llbc
charon rustc --preset=aeneas --sysroot=default --error-on-warnings \
  --start-from crate::step --include 'core::option::_::copied' \
  --dest-file="$out/step/vm.llbc" -- --crate-name vm --edition=2024 \
  --crate-type=lib ../../rust/src/lib.rs
aeneas -backend lean -split-files -warnings-as-errors \
  -dest "$out/step" "$out/step/vm.llbc"
find "$out" -name '*_Template.lean'
cat "$out/step/FunsExternal_Template.lean"
```

Only the checked `finish` translation enters the proof. Its split form
emits `Types.lean` and `Funs.lean` without an external template. The
exploratory `step` translation emits one external declaration,
`core.slice.Slice.split_first_chunk`, for the eight-byte literal.
`Option::is_some_and` already has a backend definition.

Replacing `--start-from crate::step` with
`--exclude 'crate::bytes' --exclude 'crate::patterns'` expands the
inventory to six declarations.

| External declaration | Use |
| --- | --- |
| `core.slice.Slice.split_first_chunk` | Two-byte instruction and eight-byte literal reads |
| `core.slice.Slice.strip_prefix` | Header recognition |
| `Array.Insts.CoreSliceSlicePattern.as_slice` | Header pattern |
| `Shared0Slice.Insts.CoreDefaultDefault.default` | Default input tables |
| `core.fmt.Formatter.debug_c_like_enum_write_str` | Enum formatting |
| `Slice.Insts.CoreFmtDebug.fmt` | Slice formatting |

The broader translation also encounters errors in formatting
implementations under `-checks -strict-joins`. These inventories
identify work for future proofs. No template is imported here.
