# Check a proposed optimization

An optimizer proposes a cheaper way to compute a result. We have
to show that the replacement computes the right value and that
the optimizer chose it under the caller's cost and disclosure rules.
These are different claims about different programs.

## Does the host evaluate the proved rules?

The [Rust optimizer](../../rust/superoptimize-core/) runs on the
build host. It checks candidates with Rust methods generated from
[Shikaku policies](../../superoptimize/). How do we know that a
method the host calls gives the same answer as its policy?

[Aeneas](../../tests/aeneas/README.md) translates those Rust methods
into Lean so we can compare them with the Shikaku virtual machine
(VM) on the same inputs. The [cost rule](Policy.lean)
takes five flags and three words. The [shift rule](ShiftRule.lean)
takes nine words. In each case Lean proves that the translated
method returns normally and agrees with the finite VM for every
assignment to those fields.

For example, the [RV32IMAC subtraction](../../superoptimize/rv32imac/subtract_size.shk)
branches on overflow. Even when its 24 bytes fit the size limit,
[`OptimizerProof.fits`](../../tests/aeneas/OptimizerProof.lean) tells us
the checker must reject it for a constant-time request if the host
marks the branch as observing a secret. Establishing which inputs
the branch observes requires inspecting the actual instructions.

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

On RV32IMAC the [measured subtraction probes](../../tests/superoptimize/probes/#can-subtraction-reuse-the-same-three-gates)
give different winners for two public inputs. The 24-byte blend
uses ten instructions. The original takes 26 bytes but only nine
instructions. If either input is secret, a constant-time request
excludes both. How do we know the 30-byte XOR correction wins?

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

## Can we justify a trace label from the instructions?

Consider just conditional branches in the two RV32IMAC subtraction
corrections. The [blend decoder](riscv/Subtract.lean) records the
direction of the branch that selects the path as well as the result.
The branch skips the saturation correction when subtraction fits.

| Left | Right | Branch |
| --- | --- | --- |
| MIN | 1 | Fall through |
| MIN | 0 | Taken |
| 0 | 1 | Taken |

Hold either operand fixed and vary the other. The branch can change,
so disclosing only one operand cannot justify the `Input` recipe.
When both are public, the signed overflow predicate determines the
branch for every incoming register file. The `Fixed` XOR correction
uses only straight-line arithmetic and a return.

[`rv32imac_subtract_decision`](riscv/Disclosure.lean) applies the
[same dependency theorem](Dependency.lean) as the Boolean prefix proof.
For a constant-time request the policy VM admits either of these
candidates exactly when its conditional branch trace is a function
of the public operands and its requested cost fits the limit. The
theorem covers both goals, all four disclosure choices, and arbitrary
costs. A [Rust regression test](../../rust/superoptimize-core/src/search.rs)
checks the profile's two trace flags at the policy boundary.

This proves a statement about the named instruction bodies and this
observation model. It excludes the original compiler implementation,
the return target, the surrounding caller, and hardware timing.

## Is every program in the Boolean table shortest?

Suppose X and Y contain words and Z selects one bit from each pair.
For each bit, row `x + 2*y + 4*z` records the three inputs. Taking X
on rows 0 through 3 and Y on the other four gives the byte `0xca`.
Each AND, OR, or XOR updates either X or Y. Z is read-only. The
result is the final X. Each update costs one unit.

[Boolean.lean](Boolean.lean) reads the [128 packed Rust words](../../rust/superoptimize-core/src/boolean/table.rs)
at elaboration time. The kernel checks the length, instruction codes,
unused bits, result, and cost of each decoded program. The `Check.lean`
driver renders the proved words back into Rust and requires an exact
match, even when an old Lean build is still present.

[BooleanLower.lean](BooleanLower.lean) proves that evaluating all eight
rows in a byte agrees with evaluating each row independently. It also
proves that three zero inputs stay zero, so no program can compute an
odd mask. For lower bounds, the kernel checks all 111,151 programs of
length zero through four. Every stored witness uses at most five
updates. A longer competitor therefore cannot improve any result.

`Superoptimize.Boolean.optimal` combines these facts. A successful
lookup computes the specified function at minimum cost. Failure rules
out all programs in the grammar. The theorem covers arbitrary competitors
without assuming that the generator's pruning or tie order is correct.
It does not establish minimum code size after instruction selection.

The two overflow masks and the selector each take three steps. The
two-step blend uses an input already masked by the caller. Its bound
excludes that preprocessing. The separate theorems `addition`,
`subtraction`, `selection`, and `blend` state the operand bindings.

## What if some register states are unreachable?

After clearing the word under the mask, X holds the retained bits,
Y the mask, and Z the endpoint. X and Y cannot both be set. On those
two missing rows we can change the answer without changing any result
the caller can observe. [Four different tables](../../docs/SUPEROPTIMIZATION.md#which-rows-can-the-caller-supply)
therefore implement the same selection for this caller.

- [`optimalCare`](BooleanCare.lean) proves that comparing the shortest
  witness for each matching table suffices. Any competing program
  computes a complete table of its own, including on ignored rows.
- [`optimalFrom`](BooleanPrefix.lean) derives the required rows from
  the three columns left by an arbitrary prefix. If two original inputs
  now need different outputs from the same registers, no suffix works.
  Otherwise the completion search gives a shortest suffix or rules
  out every program in the grammar.
- `blendFrom` connects the macro's columns to the required rows.
  `blendOptimal` proves that the selected two steps are minimal even
  among all programs free to disagree on the missing rows.

The [general dependency theorem](Dependency.lean) characterizes when
the requested result is a function of the live state. It gives no
instruction bound on its own. For the Boolean grammar, `finish_iff`
adds one restriction. If the live registers are all zero, the required
answer must be zero. We can fill every unreachable row with zero and
use a complete table entry of length at most five. For a prefix in
this grammar and a zero-preserving target, `prefix_complete` shows
that agreement on equal states already enforces the restriction.
The [overflow example](../../docs/SUPEROPTIMIZATION.md#when-is-preserving-information-enough)
shows why a tighter budget still needs the shortest suffix.

These theorems cover the Lean search model. The Rust tests compare
all 65,536 target and care pairs against direct execution of the table.
The [macro](../../rust/superoptimize-derive/src/window.rs) checks its
suffix on all eight original rows and emits separate constant checks
of the generated expression. A proof connecting the Rust search
implementation to the model remains open.

The [information loss experiment](../../docs/SUPEROPTIMIZATION.md#what-changes-when-we-add-not)
adds NOT and then a fourth input. Its Rust search checks a different
instruction set. In particular, `preserves_zero` would fail with NOT.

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
It emits three typed register updates. A test compares them in order
with the program the Rust macro gets from the Boolean table.
The macro checks the sign of the resulting `i32` for all eight sign
triples at compile time. The same run reproduces the circuit proof
above and refutes lengths zero through two for each operation.

### What does the pi32v2 encoding establish?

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
the `aarch64-unknown-none` target, the `llvm-tools-preview` component,
Bash, and GNU `nm` and `dd`. Each `constant_time` function has a
retained pointer. Several functions can therefore survive linking.
Use the symbol's address and size to extract only the intended range.
Two names can identify the same bytes.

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
"$bin/rust-objcopy" --dump-section .text=.lake/text.bin .lake/negate.elf /dev/null
read -r _ _ extent base _ <<< "$("$bin/llvm-objdump" -h .lake/negate.elf | grep ' \.text ')"
read -r start _ _ section size _ <<< "$("$bin/llvm-objdump" -t .lake/negate.elf | grep -E "[[:space:]]${symbol}$")"
test "$section" = .text
offset=$((16#$start - 16#$base))
count=$((16#$size))
test "$offset" -ge 0
test "$count" -gt 0
test "$((offset + count))" -le "$((16#$extent))"
dd if=.lake/text.bin of=".lake/negate.bin" bs=1 skip="$offset" count="$count" status=none
test "$(wc -c < ".lake/negate.bin")" -eq "$count"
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
pi32v2 functions too. The [machine-code workflow](../../.github/workflows/superoptimize.yml)
also rebuilds pi32v2 to remeasure the costs and [force every recipe](../../tests/superoptimize/probes/#does-the-attribute-emit-the-recipe-we-measured).
To inspect the functions locally, use [the measured pi32v2 toolchain](../../tests/superoptimize/probes/#inspect-pi32v2).
Set `RUSTC` to its Rust compiler and put its LLVM tools on `PATH`.

```sh
cargo rustc --release --locked --manifest-path ../../tests/superoptimize/Cargo.toml \
  --lib --target pi32v2-unknown-none -- \
  -Copt-level=3 -Cpanic=abort -Ccodegen-units=1 -Clink-dead-code=yes \
  --emit=obj="$PWD/.lake/pi.o"
for entry in negate_ct add_ct subtract_ct scale_ct product15_ct product31_ct; do
  symbol=$(llvm-nm -jg --defined-only .lake/pi.o | grep "[0-9]$entry")
  ld.lld --gc-sections -e "$symbol" .lake/pi.o -o .lake/probe.elf
  llvm-objcopy --dump-section .text=.lake/text.bin .lake/probe.elf /dev/null
  read -r _ _ extent base _ <<< "$(llvm-objdump -h .lake/probe.elf | grep ' \.text ')"
  read -r start _ _ section size _ <<< "$(llvm-objdump -t .lake/probe.elf | grep -E "[[:space:]]${symbol}$")"
  test "$section" = .text
  offset=$((16#$start - 16#$base))
  count=$((16#$size))
  test "$offset" -ge 0
  test "$count" -gt 0
  test "$((offset + count))" -le "$((16#$extent))"
  dd if=.lake/text.bin of=".lake/$entry.bin" bs=1 skip="$offset" count="$count" status=none
  test "$(wc -c < ".lake/$entry.bin")" -eq "$count"
done
lake env lean --run Images.lean --target pi32v2-unknown-none .lake
```

When a compiler changes an encoding, disassemble the new body before
updating the pattern. Each registered [probe](Probe.lean) must supply
its interpreter, its expected result, and a proof for the same bytes.
Keep the Shikaku source under `superoptimize/<architecture>/`, add the
model under `lean/superoptimize/<architecture>/`, and include the new
theorem in the independent replay in [CI](../../.github/workflows/ci.yml).

## What must the replacement preserve?

Try shifting `0x4000_0000` right arithmetically by 31 bits, then
by one more. The result is already zero after the first shift. A
Rust function returning just that word can drop the last operation.
If each shift also records the last bit shifted out, the first shift
sets carry to one and the second clears it. A later branch on carry
can distinguish the two versions.

On [Thumb-1](thumbv6m/Scale.lean), for example, a carry can affect
the next addition. The [shift checker](ShiftRule.lean) asks for a
witness preserving carry as well as the word. The
[architecture-specific proof](pi32v2/) connects the decoded fields
checked by `OptimizerProof.replaces` to `ShiftRule.run_sound`. It also
shows how to try a proposed replacement against the actual bytes.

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
