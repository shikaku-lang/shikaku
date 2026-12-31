# Synthesize the overflow checks in superoptimize

For `z = x.wrapping_sub(y)`, how can we tell whether subtraction overflowed? Try `x = i32::MIN` and `y = 1`. The operands have opposite signs and the wrapped difference is positive. Both sign changes matter. The solver receives the sign triples where overflow occurs and chooses the instructions that detect them.

## What changed on RISC-V?

The [RV32IMAC size probe](../../../superoptimize/rv32imac/subtract_size.shk) saves x in a2 and computes z in a0. The second argument y is still in a1. Three compressed instructions test both sign changes.

```asm
c.xor a1, a2
c.xor a2, a0
c.and a1, a2
```

Register a1 now holds `(y ^ x) & (x ^ z)`. A branch skips the correction when its sign bit is clear. The [measured probes](../../superoptimize/probes/#can-subtraction-reuse-the-same-three-gates) show why the objective and the disclosure policy both matter.

| RV32IMAC signed subtraction | Bytes | Static instructions including return | Selected for |
| --- | ---: | ---: | --- |
| Original | 26 | 9 | Public inputs, speed |
| Blend | 24 | 10 | Public inputs, size |
| XOR correction | 30 | 12 | Either input secret under `constant_time` |

The [offline solver](src/main.rs) emits [three typed register updates](../../../rust/superoptimize-derive/src/overflow.rs) and the evidence used to check them. A test compares both sequences with the independently generated table the macro uses on all eleven profiles. Rustc chooses the actual registers and instructions. The solver runs during regeneration and CI, with no new dependency for users of the attribute.

## Can one search answer every three-input query?

The [table generator](src/bin/boolean.rs) performs a breadth-first search over pairs of register values. The [guide to superoptimization](../../../docs/SUPEROPTIMIZATION.md#a-search-we-can-do-once) derives the input columns, explains why we keep both registers, and compares the costs with and without NOT.

In the current table, AND, OR, and XOR preserve the all-zero row, so `mask >> 1` indexes every reachable mask. Place the length in the low three bits of a word. Append each instruction in five bits, in execution order, using `6*gate + 3*destination + source`. With gate order AND, OR, XOR and register order X, Y, Z, the largest legal code is 17. Five updates fit with four bits to spare. The resulting 128 words occupy 512 bytes.

[Lean checks all 128 entries](../../../lean/superoptimize/Boolean.lean) independently. A [partially specified function](../../../docs/SUPEROPTIMIZATION.md#which-rows-can-the-caller-supply) can reuse those entries by comparing only completions that agree on the required rows. The SAT experiment below provides a second route to the overflow witnesses and a lower bound for a larger circuit grammar.

The [separate experiment](src/bin/structure.rs) adds NOT and a fourth input. It prints costs and checks which input distinctions must survive. It never writes the table. See [how to reproduce it](../../../docs/SUPEROPTIMIZATION.md#reproduce-the-experiment) before running the memory-intensive comparison.

## How the search works

The solver works with three logical registers. Initially r0 holds x, r1 holds y, and r2 holds the wrapped result z. The [Rust emitter](../../../rust/superoptimize-derive/src/window.rs) calls these registers X, Y, and Z. In the RISC-V example above they start in a2, a1, and a0. The final AND writes a1 instead of a2 because rustc can exchange its operands and choose either destination.

1. Fix the wrapping add or subtract, the saturation correction, and the register interface. Preserve every bit of r2. Only the top bit of r0 matters at the end of the window. The correction overwrites r1 before reading it.
2. Give each slot 18 choices. Choose AND, OR, or XOR, a destination in r0 or r1, and a source in r0, r1, or r2. Both operands are read before the write. Self-aliasing is legal.
3. Allocate one set of instruction selectors for the entire program. Each input gets its own register values. Require precisely one selector per slot and constrain both the updated and untouched registers. Sharing the selectors forces one program to work on all inputs.
4. Each operation acts on each bit independently. All eight triples of sign bits therefore suffice. For addition, require equal operand signs and a changed result sign to signal overflow. For subtraction, require opposite operand signs and a changed sign relative to x.
5. Ask the CDCL solver about zero, one, two, and three slots. A satisfying assignment names a concrete sequence. Check every original clause and replay the instructions against a packed truth table. Save an LRAT refutation for each impossible length. An interrupted solve stops the experiment without a conclusion.

Each operation first succeeds with 126 variables and 3,086 clauses. The solver never receives a list of whole programs. The three-slot search space has only 18^3 = 5,832 possibilities, so a direct loop would also be practical.

The macro checks the sign of the actual `i32` result at compile time for all eight sign triples. Each register update is a bitwise AND, OR, or XOR. No lower bit can affect the sign, so one representative per triple suffices. This checks the overflow test. The correction and the instructions rustc emits need separate checks.

## What is minimal?

Both overflow checks meet the three-gate lower bound. In the [compact pi32v2 grammar](#compact-instructions-on-pi32v2), each update occupies two bytes. Lean proves the encoded six-byte witnesses have minimum length among windows computing the specified bit. The proof leaves open whether a processor with an overflow flag or another correction could shorten the whole function.

Separately, the compilation certificate compares the eligible implementations in one target profile. A new implementation can improve on yesterday's winner. The measurements must then change with the code.

## Reproduce offline

Start in `tests/solvers/sat-window`. The only dependency is the local solver. Use an edition 2024 Rust toolchain. The program creates a new output directory and refuses to overwrite one.

```sh
cargo test --offline --locked
cargo run --offline --locked --bin boolean > table.rs
diff -u ../../../rust/superoptimize-core/src/boolean/table.rs table.rs
cargo run --release --offline --locked -- found
```

Compare the generated SAT module with the macro's test fixture. If it changes, review the register updates and remeasure the affected probes before updating the shipped file.

```sh
diff -u ../../../rust/superoptimize-derive/src/overflow.rs found/overflow.rs
```

The same invocation generates the six length refutations, the stronger circuit refutation, their ordered DIMACS instances, and the two witnesses as assembly, binary code, and Rust. No cross compiler or Lean installation is needed to run the search.

## Check the proof

From the same crate directory, run the following with Lean 4.37.1. Use a subshell to keep the working directory for the next section.

```sh
(
  set -e
  cd ../../../lean/superoptimize
  lake build
  lake env lean --run Check.lean
  lake env lean --run Images.lean --synthesis ../../tests/solvers/sat-window/found
  lake env leanchecker --verbose BooleanLower Boolean BooleanCare BooleanPrefix Overflow pi32v2.Window pi32v2.Arithmetic pi32v2.Subtract
)
```

[Window.lean](../../../lean/superoptimize/pi32v2/Window.lean) proves that each recovered sequence computes the correct overflow bit and that the modeled routine returns the clamped mathematical sum or difference for every pair of signed 32-bit words. It maps every destructive update to one binary gate and applies Shikaku's existing circuit lower bounds. Thus every window in this grammar that computes the overflow bit needs at least three instructions. Each costs two bytes. The proof leaves open whether a different ISA subset, a flag, or a different correction could improve the whole routine.

[`Check.lean`](../../../lean/superoptimize/Check.lean) compares the exact Rust table with the words used in the Boolean proof. For SAT, [`Replay.checkFiles`](../../../lean/superoptimize/pi32v2/Window.lean) reconstructs the eight ordered clause lists for the register searches, checks the six length refutations, rejects truncated refutations, and compares both binary images with the encoded witnesses. It also compares the separate circuit clauses and LRAT file with the formula and refutation used in the [kernel proof](../../../lean/superoptimize/Overflow.lean). Another equally good solver result requires a fresh witness check.

## Check the machine code

### Compact instructions on pi32v2

The old subtraction window used a fourth register. Its first instruction needs four bytes to name three distinct registers.

```asm
r3 = r2 ^ r0
r0 ^= r1
r0 &= r3
```

Here r0 holds x, r1 holds y, and r2 holds z. The correction overwrites r1 before using its old value, so the solver can reuse it as scratch. Each update then fits in two bytes.

```asm
r1 ^= r0
r0 ^= r2
r0 &= r1
```

| Isolated signed subtraction on pi32v2 | Bytes | Static instructions including return |
| --- | ---: | ---: |
| Rust i32::saturating_sub | 28 | 12 |
| Previous XOR expression | 24 | 11 |
| Generated Rust | 22 | 11 |
| Reordered XOR expression | 22 | 11 |

Using the mask in the blend also saves two bytes on pi32v2, from 22 to 20. The blend predicates a move on overflow. Either secret operand excludes it under the fixed-trace policy. Addition ties its earlier fixed counterpart at 22 bytes and 11 instructions. The [full measurements](../../superoptimize/probes/#can-subtraction-reuse-the-same-three-gates) include the separate RV32IMAC size and speed winners.

These are separate compilations of isolated functions. The order of two commutative operands can affect register allocation. Inlining, compiler flags, and compiler versions can change the bytes. No device timings were taken.

Use the pi32v2 LLVM tools on PATH and set XRUSTC to the pi32v2 rustc executable. The measurements used pi32v2-rust 1.101.0-1 (b06238ccd), with pi32v2 LLVM 23.1.8 for assembly. From the crate directory, compare the independent assembler output with the synthesized bytes.

```sh
mkdir -p target
llvm-mc -triple=pi32v2 -filetype=obj found/subtract.s -o target/asm-sub.o
llvm-objcopy -O binary --only-section=.text target/asm-sub.o target/asm-sub.bin
cmp found/subtract.bin target/asm-sub.bin
llvm-mc -triple=pi32v2 -filetype=obj found/add.s -o target/asm-add.o
llvm-objcopy -O binary --only-section=.text target/asm-add.o target/asm-add.bin
cmp found/add.bin target/asm-add.bin
```

Compile the Rust functions separately to prevent merging. The flags follow the repository's probes.

```sh
flags="--edition=2024 --crate-type=lib --target pi32v2-unknown-none"
flags="$flags -Copt-level=3 -Cpanic=abort -Ccodegen-units=1 -Clink-dead-code=yes"
"$XRUSTC" $flags --emit=obj=target/baseline.o probes/baseline.rs
"$XRUSTC" $flags --emit=obj=target/recipe.o probes/recipe.rs
"$XRUSTC" $flags --emit=obj=target/reordered.o probes/reordered.rs
"$XRUSTC" $flags --emit=obj=target/subtract.o found/subtract.rs
"$XRUSTC" $flags --emit=obj=target/add.o found/add.rs
llvm-nm -S --radix=d target/baseline.o target/recipe.o target/reordered.o target/subtract.o target/add.o
llvm-objdump -d target/baseline.o target/recipe.o target/subtract.o
llvm-objcopy -O binary --only-section=.text.subtract target/subtract.o target/subtract.bin
llvm-objcopy -O binary --only-section=.text.reordered target/reordered.o target/reordered.bin
llvm-objcopy -O binary --only-section=.text.add target/add.o target/add.bin
cmp found/subtract.bin target/subtract.bin
cmp found/subtract.bin target/reordered.bin
cmp found/add.bin target/add.bin
```

The observed windows contain register operations only. The arithmetic proof models the return value and excludes flags, interrupts, the return instruction, and timing. The [Shikaku subtraction predicate](../../../superoptimize/pi32v2/subtract.shk) checks the 22-byte fixed sequence. Check the [attributed probes](../../superoptimize/probes/) separately. These results do not verify the compiler, the ISA implementation, or hardware constant time.
