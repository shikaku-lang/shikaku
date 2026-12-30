# Check a proposed optimization

## Does the host evaluate the proved rules?

[The Aeneas proofs](../../tests/aeneas/README.md) check the actual Rust
methods compiled into the optimizer. The [cost rule](Policy.lean)
takes five flags and three words. The [shift rule](ShiftRule.lean)
takes nine words. In each case Lean proves that the translated
method returns normally and agrees with the finite VM for every
assignment to those fields. The separate [ISA proof](pi32v2/Shift.lean)
adds the bounds guaranteed by the decoder.

## Can we compute a saturated result more cheaply?

The [Rust caller](../../tests/superoptimize/probes/magnitude.rs) asks for the same result on
[eleven target profiles](../../superoptimize/#what-does-saturating-negation-look-like).
Start with three separate questions.

1. Does each correction return the right value for every input?
   [Abs.lean](Abs.lean) proves the XOR and addition corrections for
   magnitude and negation. [Saturation.lean](Saturation.lean) and
   [Subtract.lean](Subtract.lean) check how to clip a sum, difference,
   or rescaled product to the signed 32-bit range. [Product.lean](Product.lean)
   shows why signed fractional multiplication needs a correction
   for just one input pair.
2. Which candidate has the lowest cost for this request?
   [The host](../../rust/superoptimize-core/src/search.rs) supplies measured
   costs and trace classifications. It checks [`fits`](../../superoptimize/policy.shk)
   using [generated Rust](../../rust/superoptimize-core/src/policy.rs).
   Each success lowers the next limit to one less than the winning
   cost. A tie keeps the first choice. If no candidate qualifies,
   the request fails.
3. Does the build support the model? [Measure the object](../../tests/superoptimize/probes/)
   and [check the compiled traces with BINSEC](../../tests/superoptimize/binsec/) on x86-64 and
   AArch64. Changing the compiler or its flags can change both cost
   and observable behavior.

Shikaku compiles both scalar rules to Rust ahead of time. Read the
named fields directly in `Inputs::fits` and [`Inputs::replaces`](../../rust/superoptimize-core/src/checker.rs).
The optimizer ships those functions. [The tests](../../tests/superoptimize/vm.rs)
run the bytecode in the [Rust interpreter](../../rust/) and compare its
decisions with the same files the optimizer compiles.

## Does the cheapest candidate qualify?

On pi32v2 a 20-byte saturating add can execute conditionally on the
sum's overflow. The 22-byte alternative uses a mask. If either operand
is secret, the host forbids disclosing the overflow test. How do we
know the cheaper implementation cannot win a constant-time request?

[Policy.lean](Policy.lean) proves four results.

1. `decision` executes the serialized [policy](../../superoptimize/policy.shk)
   in the finite VM model. For all five flags and three 64-bit words,
   the VM returns a decision within 25 steps. It checks the selected
   cost against an inclusive bound. For a constant-time request the
   trace must be known, and any input it observes must be public.
2. `improves_iff` shows why lowering the next limit by one keeps the
   first winner on ties. Zero has no predecessor, so a zero-cost
   winner can never lose to a later candidate.
3. `optimal` proves by induction on the scan that the winner belongs to
   the supplied list and costs no more than any permitted member. An
   empty result means the list contains no permitted candidate.
4. `certificate_sound` splits that list at a proposed winner. If the
   fixed-bound check accepts it, the scan must select that very entry.
   This includes ties and a winning score of zero.

[Check.lean](Check.lean) compiles the named predicate and compares
its bytes to the program in `decision`. CI also regenerates the Rust
predicate and checks it against the committed file. The VM comparison
exercises all 32 flag assignments and 125 combinations of the two costs
and the inclusive limit, including zero and the largest 64-bit word.
We still rely on the host to enumerate equivalent candidates,
supply accurate costs, classify traces, and perform the modeled search.
A missing candidate or a wrong classification can change the answer.

The [Rust macro](../../rust/superoptimize-derive/src/certificate.rs)
emits the request, target, and proposed recipe in a `const` assertion
alongside the selected expression. The [core checker](../../rust/superoptimize-core/src/search.rs)
looks up the proposal's score and checks the entire table with that
fixed bound. Any eligible cheaper recipe or earlier equal-cost recipe
invalidates the certificate. The scan and the constant checker share
the table and generated predicate, so a mistake in that predicate could
affect both. The VM comparison builds the input tables independently.
Rust checks the decision at each expansion. The host still has to emit
the arithmetic it named.

## Can any two gates detect signed overflow?

Let `x` and `y` be the signs of two signed 32-bit operands and `z` the
sign of their wrapping sum. The two XORs and the AND in
`(z ^ x) & (z ^ y)` detect both changes of sign. Do we need all three
gates? [Overflow.lean](Overflow.lean) gives a circuit access to the
three sign bits and lets each gate compute **any** Boolean function of
two wires, including a previous result. All eight sign triples occur
in actual additions.

One of the three inputs must bypass the first gate. Call it the
column bit. Use `x`, `y`, and `!z` to label the table so overflow means
all three bits are equal. Negating a label only reorders the cases.

| Other two bits | Column 0 | Column 1 |
| --- | --- | --- |
| 00 | 1 | 0 |
| 01 | 0 | 0 |
| 11 | 0 | 1 |

The second gate needs the column bit directly, since the first row
changes with the column. Its other input must distinguish all three
rows. Give each row one SAT variable for that intermediate bit. For
each pair of variables, exclude both 00 and 11. These six clauses
would require three pairwise distinct Boolean values.

`shikaku-sat` refutes the clauses offline. Lean's kernel checks the
[four LRAT steps](overflow.lrat) against the formula computed in Lean.
`minimal` uses the contradiction to rule out every smaller circuit,
including repeated inputs, unused gates, and shared wires. The
`mask` theorem ties the winning circuit to the full-word mask in
[Saturation.lean](Saturation.lean). This cost counts neither the add
nor the work of extracting or broadcasting a sign bit.

### How does the winning circuit reach the macro?

The [offline generator](../../tests/solvers/sat-window/) asks
`shikaku-sat` to choose each operation, destination, and source.
It emits Rust for the selected expressions and the corresponding
pi32v2 instruction bytes. The same run reproduces the circuit proof
above and refutes lengths zero through two for each operation.

[Window.lean](pi32v2/Window.lean) checks the ordered clauses and replays
all six length refutations. Its value proofs cover all pairs of input
words. Its lower bounds translate each destructive update into a single
binary gate, so they use the stronger circuit theorem even if the new
length encodings contain a mistake. The pi32v2 decoder proofs use the
same witnesses. The minimum excludes the wrapping arithmetic, the
final correction, and instructions outside the search grammar.

After `lake build`, run the following from this directory. The checks
compare the circuit proof with the kernel-checked copy, match the two
binary witnesses to their Shikaku patterns, and compare the generated
Rust with the source shipped in the proc macro.

```sh
output="$(mktemp -d)/synthesis"
cargo run --locked --manifest-path ../../tests/solvers/sat-window/Cargo.toml -- "$output"
lake env lean --run Images.lean --synthesis "$output"
diff -u ../../rust/superoptimize-derive/src/overflow.rs "$output/overflow.rs"
```

### Can a smaller circuit detect subtraction overflow?

[Subtract.lean](Subtract.lean) detects overflow when the operands have
opposite signs and the wrapped difference changes the first sign.
Suppose a smaller circuit could compute that predicate. For any wrapping
sum `z = x + y`, give it the signs of `z`, `y`, and `x`. These are the
actual inputs and result of `z - y` modulo 2^32. Its overflow bit reports
exactly the overflow of the original addition. [The relabeling proof](Overflow.lean)
preserves the number of gates and reuses the checked refutation above.

## Why do the loops take different numbers of passes?

On RV32I and Thumbv6-M a wide multiply can call a helper whose trace
we have not classified. The [fractional product probes](../../tests/superoptimize/probes/product.rs)
can use 31 averages instead. Let `x` be a signed 32-bit word and
`y` a signed Q31 coefficient representing `y / 2^31`. For Q15, shift
the signed halfword left by 16 first. This preserves the ratio since
`2^16 / 2^31 = 1 / 2^15`.

Start `part` at zero. Each low bit of `y` selects `x` or zero as
the next `term`. In their sum, the bits shared by `term` and `part`
count twice and the differing bits count once. Halving the latter
gives the rounded-down average without overflowing a signed word.

```rust
let term = x & -(y & 1);
part = (term & part).wrapping_add((term ^ part) >> 1);
y >>= 1;
```

Each average halves the weight of every earlier term. After 31
averages, a set bit at position `i` contributes `x * 2^i / 2^31`
before rounding. Rounding down at each step gives the same result
as rounding down once. For any integer `t` and real `p`,
`floor((t + floor(p)) / 2) = floor((t + p) / 2)`. The sign bit has
weight -1, so a final [saturating subtraction](Subtract.lean) takes
away `x` for negative coefficients and zero otherwise. The shared
[halving proof](riscv/Halving.lean) establishes both formulas.

The two compiled loops test a counter that starts at 1, independently
of both operands. They differ in where they test it.

* [RV32I](riscv/ProductLoop.lean) computes one average per pass.
  The counter advances one bit left. `BNE` branches back until the
  saved counter equals `2^30`, on pass 31.
* [Thumbv6-M](thumbv6m/Product.lean) tests after the first of two
  averages. Rotating right by 30 advances the counter two bits left.
  On pass 16, `BEQ` skips the second average, giving `15 * 2 + 1 = 31`.

Both models check the pass count and the returned value for all
inputs. Neither measures hardware timing.

## What do the measured instructions compute?

The A32 addition and AArch64 negation functions both occupy 16 bytes.
Give the [addition pattern](../../superoptimize/arm/add.shk) the A32 bytes
and it accepts. Pair those same bytes with the AArch64 negation proof
and the check must fail. Give it the AArch64 bytes instead and the
proof applies, but the pattern rejects them. [Images.lean](Images.lean)
checks both mistakes.

[Source.lean](Source.lean) connects the two checks. First,
`CompiledPattern.agrees` applies the [byte compiler theorem](../Shikaku/ByteCorrect.lean)
to the named pattern and its independently validated bytecode. Each
probe supplies one byte string, no scalar facts, and the exact budgets
the validator computed. For **every** byte string, the Lean VM gives
the same outcome as the checked source entry, including length errors,
recognition failures, and denials.

Next, `Probe.certified_iff` combines that agreement with
[the value proof](Probe.lean). It proves that the executable check
succeeds exactly when the source entry accepts, the bytes equal the
reviewed function, and the modeled result is correct for every input.
`Probe.certify` uses this equivalence to decide the claim by running
the VM and comparing the bytes. Lean erases the proof. The test driver
also evaluates the source independently on each positive example.

This argument starts at the checked entry. It assumes the parser and
type checker captured the intended policy. It covers the Lean VM.
The separate Rust VM tests below check agreement on concrete examples.

Each of the eleven [profiles](Images.lean) supplies six probes.
Two more cover the shorter public subtraction paths on RV32IMAC
and pi32v2. Each checks the signed `i32` that the caller receives.

| Function | Required result | Shikaku patterns and Lean proofs |
| --- | --- | --- |
| `negate_ct(x)` | Clip the opposite of x to the signed word range. | [Negation](../../superoptimize/#what-does-saturating-negation-look-like) |
| `add_ct(x, y)` | Clip the exact sum of the two signed integers. | [Saturating addition](../../superoptimize/#how-do-the-targets-add-and-scale) |
| `subtract_ct(x, y)` | Clip the exact difference of two signed words. | [Saturating subtraction](../../superoptimize/#how-do-the-targets-add-and-scale) |
| `scale_ct(x, factor)` | Multiply `x` by the unsigned byte `factor`, divide by 128, round down, then clip. | [Fixed-point scaling](../../superoptimize/#how-do-the-targets-add-and-scale) |
| `product15_ct(x, y)` | Multiply `x` by the signed halfword `y`, divide by 2^15, round down, then clip. | [Q15](../../superoptimize/#how-do-the-targets-multiply-by-signed-fractions) |
| `product31_ct(x, y)` | Multiply `x` by the signed word `y`, divide by 2^31, round down, then clip. | [Q31](../../superoptimize/#how-do-the-targets-multiply-by-signed-fractions) |

The input model matters. On [i686](x86/Scale.lean) the two arguments
occupy stack slots at ESP + 4 and ESP + 8. On [RISC-V](riscv/Scale.lean)
the caller sign-extends `x` and zero-extends `factor`. The
RV64 scaling proof observes the low word of a0. Its upper bits need not
sign-extend that result. The [pi32v2 model](pi32v2/Arithmetic.lean)
delegates scalar shift decoding to `pi32v2-lean` and models the
adjacent multiply and wide shift as one operation.

The theorems assume normal execution, valid stack and return accesses,
and the modeled instruction meanings. They leave instruction fetch,
final flags, the full calling convention, and timing open. A flag can
still matter internally. On [Thumb-1](thumbv6m/Scale.lean), ADCS needs
the carry from ADDS. The [shift rewrite](#what-must-the-replacement-preserve)
below also preserves the carry a later instruction can read.

Run the following commands from this directory. The first check tries
every single-bit change to each body, as well as a truncation and an
extra byte. Use `--targets` to list the triples and their negation probes.
The remaining commands check a fresh AArch64 build with Rust 1.101.0,
the `aarch64-unknown-none` target, and GNU `nm`. Linking with one entry
point discards unrelated functions. Extract just the text section to
exclude unwind data.

```sh
lake build
lake env lean --run Images.lean
lake env lean --run Images.lean --targets
cargo rustc --release --locked --manifest-path ../../tests/superoptimize/Cargo.toml \
  --lib --target aarch64-unknown-none -- \
  -Copt-level=3 -Cpanic=abort -Ccodegen-units=1 -Clink-dead-code=yes \
  --emit=obj="$PWD/.lake/probes.o"
bin="$(rustc --print target-libdir)/../bin"
symbol=$(nm -jg --defined-only .lake/probes.o | grep '[0-9]negate_ct')
"$bin/rust-lld" -flavor gnu --gc-sections -e "$symbol" .lake/probes.o -o .lake/negate.elf
"$bin/rust-objcopy" --dump-section .text=.lake/negate.bin .lake/negate.elf /dev/null
lake env lean --run Images.lean aarch64/negate .lake/negate.bin
```

CI rebuilds all six operations on the ten standard targets. It
compares negation across the ordinary, public, and secret builds.
For addition, subtraction, and both signed fractional products, it
compares each build with one public input to the build with two secret
inputs. A public sum can take a different path, as on Thumbv7-M.
For scaling all four disclosure policies currently produce the same code.

With the six isolated functions in one directory, use
`lake env lean --run Images.lean --target TRIPLE DIRECTORY`. The checker
expects `negate_ct.bin`, `add_ct.bin`, `subtract_ct.bin`, `scale_ct.bin`,
`product15_ct.bin`, and `product31_ct.bin`. CI exercises the recorded
pi32v2 functions too. To rebuild those locally, use [the measured pi32v2 toolchain](../../tests/superoptimize/probes/#inspect-pi32v2).
Set `RUSTC` to its Rust compiler and put its `ld.lld` on `PATH`.

```sh
cargo rustc --release --locked --manifest-path ../../tests/superoptimize/Cargo.toml \
  --lib --target pi32v2-unknown-none -- \
  -Copt-level=3 -Cpanic=abort -Ccodegen-units=1 -Clink-dead-code=yes \
  --emit=obj="$PWD/.lake/pi.o"
negate=$(nm -jg --defined-only .lake/pi.o | grep '[0-9]negate_ct')
add=$(nm -jg --defined-only .lake/pi.o | grep '[0-9]add_ct')
subtract=$(nm -jg --defined-only .lake/pi.o | grep '[0-9]subtract_ct')
scale=$(nm -jg --defined-only .lake/pi.o | grep '[0-9]scale_ct')
product15=$(nm -jg --defined-only .lake/pi.o | grep '[0-9]product15_ct')
product31=$(nm -jg --defined-only .lake/pi.o | grep '[0-9]product31_ct')
ld.lld --gc-sections -e "$negate" --oformat=binary .lake/pi.o -o .lake/negate_ct.bin
ld.lld --gc-sections -e "$add" --oformat=binary .lake/pi.o -o .lake/add_ct.bin
ld.lld --gc-sections -e "$subtract" --oformat=binary .lake/pi.o -o .lake/subtract_ct.bin
ld.lld --gc-sections -e "$scale" --oformat=binary .lake/pi.o -o .lake/scale_ct.bin
ld.lld --gc-sections -e "$product15" --oformat=binary .lake/pi.o -o .lake/product15_ct.bin
ld.lld --gc-sections -e "$product31" --oformat=binary .lake/pi.o -o .lake/product31_ct.bin
lake env lean --run Images.lean --target pi32v2-unknown-none .lake
```

When a compiler changes an encoding, disassemble the new body before
updating the pattern. Each registered [probe](Probe.lean) must supply
its interpreter, its expected result, and a proof for the same bytes.
Keep the Shikaku source under `superoptimize/<architecture>/`, add the
model under `lean/superoptimize/<architecture>/`, and include the new
theorem in the independent replay in [CI](../../.github/workflows/ci.yml).

## Find a pi32v2 instruction with Shikaku

Which instruction can replace two arithmetic right shifts for every
input? Start with the [fixed-point example](../../rust/superoptimize/).
Shift register `r0` right by 15 bits and then by 8. Leave the replacement
blank. From this directory, use the same Lean toolchain as
[Shikaku](../lean-toolchain).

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
32. The [`carry_matters` theorem](pi32v2/Shift.lean) shows why the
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
2. [The rule](../../superoptimize/pi32v2/asr.shk) requires the second instruction
   to read and overwrite the first destination. Keeping a second live
   destination would make the first register write observable at exit.
   The replacement reads the original source and writes that destination.
3. [The builder](pi32v2/Shift.lean) tries the 32 count fields. The
   `complete` theorem shows that fixing both registers cannot miss an
   accepted witness. The `feasible` theorem guarantees one for every pair
   with this data flow. The `vm` theorem connects each decision to the
   Shikaku bytecode interpreter with a budget of 30 instructions.
4. [Fold.lean](pi32v2/Fold.lean) traces each result bit and the last bit shifted
   out. The `fetched` theorem compares every register and flag after two
   steps versus one. Each image preserves its own memory and advances its
   program counter by four or two bytes respectively. The caller must map
   the exits and exclude jumps into, or observations inside, the pair.
5. The `optimal` theorem rules out every cheaper sequence of immediate
   arithmetic right shifts. Each costs two bytes. The only cheaper
   sequence is empty, and it cannot set the zero flag on a zero input.

The [Rust optimizer](../../rust/superoptimize-core/src/search.rs) runs its own scan
using [generated bindings](../../rust/superoptimize-core/src/checker.rs). It works
on logical registers before register allocation. The `result` theorem
justifies using a shift by 31 for sign fill when only the word escapes.
[The Rust test](../../tests/superoptimize/vm.rs) compares the generated predicate with the
in-tree interpreter on all 32 x 32 x 32 count triples. It supplies the
same request as nine decoded words and as [two byte slices](../../superoptimize/pi32v2/asr-bytes.shk)
of four and two bytes. The binary program has 82 instructions and a
budget of 18 byte reads. `Raw.accepts_iff` and `Raw.minimum` relate the
rule on extracted fields to the scalar checker and its minimum. The
recognizer, macro parser, and Rust compiler are outside that proof.

## Change the rule

The [Lake manifest](lake-manifest.json) pins the ISA model and uses the
local Shikaku compiler. [Check.lean](Check.lean) compares the compiled
cost and shift policies with their Lean definitions. It also checks
both generated Rust predicates and the separate test listings.

The [binary pattern checks](../CheckPatterns.lean) generate
`pi32v2-asr.shkc` at the repository root. Both the [interpreter
tests](../../rust/tests/binary_patterns.rs) and the raw comparison in
[vm.rs](../../tests/superoptimize/vm.rs) read that same file. The Lean CI
job runs them after generation.

[Images.lean](Images.lean) writes the compiled patterns, machine code,
and expected outcomes to `.lake/images/`. For each byte, a mask marks
the bits whose reversal prevents recognition. Changing any other bit
must reach a false decision. The Rust VM repeats the checks, including
the two length errors, on these same inputs. Run these commands from
this directory.

```sh
lake build
lake env lean --run Check.lean
lake env lean --run Images.lean
(cd .. && lake env lean --run CheckPatterns.lean)
cargo test --locked --manifest-path ../../tests/superoptimize/Cargo.toml -- --include-ignored
cargo test --locked --manifest-path ../../rust/Cargo.toml -p superoptimize-core -p superoptimize-derive -p superoptimize
```

Without Lean, run `cargo test --locked` from `tests/superoptimize/`
for both scalar comparisons and the Rust probes. Cargo skips the raw
comparisons by default. With `--include-ignored` the tests fail if
their inputs are missing.

Run `lake env lean --run Check.lean --write` to regenerate both predicates
and the [shift](../../tests/superoptimize/checker_program.rs) and
[cost](../../tests/superoptimize/policy_program.rs) listings.
Each line lists an opcode and its operands. Load comments give the
field names from the entry's slot map. Only the comparison tests
compile these listings. Rerun the checks after a change.
[CI](../../.github/workflows/ci.yml) replays the proofs with Lean
and checks the exported declarations with Nanoda. Cargo consumers need
neither this checkout nor a Lean installation.
