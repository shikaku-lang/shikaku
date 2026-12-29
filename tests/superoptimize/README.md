# Check a proposed optimization

## Can we compute a saturated result more cheaply?

The [Rust caller](probes/magnitude.rs) asks for the same result on
x86-64, AArch64, Thumbv6-M, Thumbv7E-M, RV32IMAC, RV64GC, and pi32v2.
Start with three separate questions.

1. Does each correction return the right value for every input?
   [Abs.lean](Abs.lean) proves the XOR and addition corrections for
   magnitude and negation. [Saturation.lean](Saturation.lean) proves
   the sum and rescaled product fit in 33 signed bits, then checks
   how to clip them to the signed 32-bit range.
2. Which candidate has the lowest cost for this request?
   [The host](../../rust/superoptimize/src/search.rs) supplies measured
   costs and trace classifications. The published Shikaku VM checks
   [`fits`](../../examples/superoptimize.shk). Each success lowers the
   next limit to one less than the winning cost. A tie keeps the first
   choice. If no candidate qualifies, the request fails.
3. Does the build support the model? [Measure the object](probes/)
   and [check the four operations with BINSEC](binsec/) on x86-64 and
   AArch64. Changing the compiler or its flags can change both cost
   and observable behavior.

The published VM can check `fits`. The shift rule below also uses
bounded sums, and the binary version needs pattern matching. To keep
the macro independently publishable it runs the generated scalar
evaluator for shifts. The repository checks both forms on the newer
interpreter in [rust/](../../rust/).

## Find a pi32v2 instruction with Shikaku

Which instruction can replace two arithmetic right shifts for every
input? Start with the [fixed-point example](../../rust/superoptimize/).
Shift register `r0` right by 15 bits and then by 8. Leave the replacement
blank. From this directory, use the same Lean toolchain as
[Shikaku](../../lean/lean-toolchain).

```sh
lake build
lake env lean --run Check.lean 88 af 88 a8
```

The answer is `88 b7`, an arithmetic right shift by 23. Each pair of
hexadecimal bytes is one instruction in memory order. Append two bytes
to check a proposed replacement directly.

```sh
lake env lean --run Check.lean 88 af 88 a8 88 b7
```

## What must the replacement preserve?

Try the sign mask from the crate documentation. Shifting by 31 already fills
the word with copies of the sign bit. Why keep the final shift by one?

```sh
lake env lean --run Check.lean 88 bf 88 a1
```

The answer is `88 a0`. The five-bit count field zero encodes a shift by
32. The [`carry_matters` theorem](Superoptimize.lean) shows why the
checker rejects `88 bf` even though it gives the right word for every
input. Start with `r0 = 0x4000_0000`. Carry records the last bit lost.

| Program | Final r0 | Carry | Bit copied to carry |
| --- | ---: | ---: | --- |
| Shift by 31, then by 1 | 0 | 0 | Original bit 31 |
| Shift by 31 | 0 | 1 | Original bit 30 |
| Shift by 32 | 0 | 0 | Original bit 31 |

A later instruction can branch on the difference. The corresponding
Rust function exposes only the word, so a shift by 31 suffices there.

## What does the checker know?

1. The [pi32v2 model](https://github.com/fm1-rust/pi32v2-lean) decodes
   each instruction into its source, destination, and effective shift
   count. [Check.lean](Check.lean) rejects other opcodes. Only the
   decoder or the bounded builder should populate the nine input words.
2. [The rule](../../examples/asr.shk) requires the second instruction
   to read and overwrite the first destination. Keeping a second live
   destination would make the first register write observable at exit.
   The replacement reads the original source and writes that destination.
3. [The builder](Superoptimize.lean) tries the 32 count fields. The
   `complete` theorem shows that fixing both registers cannot miss an
   accepted witness. The `feasible` theorem guarantees one for every pair
   with this data flow. The `vm` theorem connects each decision to the
   Shikaku bytecode interpreter with a budget of 30 instructions.
4. [Fold.lean](Fold.lean) traces each result bit and the last bit shifted
   out. The `fetched` theorem compares every register and flag after two
   steps versus one. Each image preserves its own memory and advances its
   program counter by four or two bytes respectively. The caller must map
   the exits and exclude jumps into, or observations inside, the pair.
5. The `optimal` theorem rules out every cheaper sequence of immediate
   arithmetic right shifts. Each costs two bytes. The only cheaper
   sequence is empty, and it cannot set the zero flag on a zero input.

The [Rust attribute](../../rust/superoptimize/src/lib.rs) runs its own scan
using [generated bindings](../../rust/superoptimize/src/checker.rs). It works
on logical registers before register allocation. The `result` theorem
justifies using a shift by 31 for sign fill when only the word escapes.
[The Rust test](vm.rs) compares the generated predicate with the
in-tree interpreter on all 32 x 32 x 32 count triples. It supplies the
same request as nine decoded words and as [two byte slices](../../examples/pi32v2-asr.shk)
of four and two bytes. The binary program has 82 instructions and a
budget of 18 byte reads. `Raw.accepts_iff` and `Raw.minimum` relate the
rule on extracted fields to the scalar checker and its minimum. The
recognizer, macro parser, and Rust compiler are outside that proof.

## Change the rule

The [Lake manifest](lake-manifest.json) pins the ISA model and uses the
local Shikaku compiler. [Check.lean](Check.lean) compares both compiled
policies with their assembled Lean trees in memory and checks the
generated scalar Rust bindings byte for byte.

The [binary pattern checks](../../lean/CheckPatterns.lean) generate
`pi32v2-asr.shkc` at the repository root. Both the [interpreter
tests](../../rust/tests/binary_patterns.rs) and the raw comparison in
[vm.rs](vm.rs) read that same file. The Lean CI job runs them after
generation. From this directory, reproduce the checks with the following
commands.

```sh
lake build
lake env lean --run Check.lean
(cd ../../lean && lake env lean --run CheckPatterns.lean)
cargo test --locked -- --include-ignored
cargo test --locked --manifest-path ../../rust/superoptimize/Cargo.toml
lake build Shikaku.Interface Shikaku.Wasm
lake env lean --run ../../lean/Main.lean bindings ../../examples/superoptimize.shk .lake/policy.rs
cmp .lake/policy.rs ../../rust/superoptimize/src/policy.rs
```

Without Lean, `cargo test --locked` runs the scalar comparison and the
Rust probes. It reports the raw comparison as ignored. The command above
explicitly enables that test, which fails if the file is missing.

If you intended to change the bindings, run
`lake env lean --run Check.lean --write`, review the diff, and rerun
the checks. [CI](../../.github/workflows/ci.yml) replays the proofs
with Lean and checks the exported declarations with Nanoda. Cargo
consumers need neither this checkout nor a Lean installation.
