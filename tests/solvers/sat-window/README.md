# Synthesize the overflow checks in superoptimize

What should replace the three lines between the wrapping subtraction and the saturation correction? Give the solver the registers and the desired result. Let it choose the instructions.

The [offline generator](src/main.rs) emits [the proc macro's Rust expressions](../../../rust/superoptimize-derive/src/overflow.rs) and the evidence used to check them. All eleven profiles can use the expressions. The register choices model the compact pi32v2 instructions. Other targets use rustc's register allocation. The solver runs during regeneration and CI, with no new dependency for users of the attribute.

## What changed?

For signed subtraction the old code saves a value in a fourth register. The first instruction needs four bytes to name three distinct registers.

```asm
r3 = r2 ^ r0
r0 ^= r1
r0 &= r3
```

The next instruction after the window overwrites r1, so the search can use it as scratch. The solver chose to overwrite r1 with the first XOR while r0 still held x. Each update now fits in two bytes.

```asm
r1 ^= r0
r0 ^= r2
r0 &= r1
```

Here r0 initially holds x, r1 holds y, and r2 holds z, the wrapped difference. The sign bit of (y XOR x) AND (x XOR z) is set exactly when the operands have opposite signs and the result has the wrong sign. The solver was given the signs where overflow occurs. It chose both XORs, the AND, and all their registers.

| Isolated signed subtraction on pi32v2 | Bytes | Static instructions including return |
| --- | ---: | ---: |
| Rust i32::saturating_sub | 28 | 12 |
| Previous XOR expression | 24 | 11 |
| Generated Rust | 22 | 11 |
| Reordered XOR expression | 22 | 11 |

Using the mask in the blend also saves two bytes on pi32v2, from 22 to 20. The blend predicates a move on overflow. Either secret operand excludes it under the fixed-trace policy. Addition ties its earlier fixed counterpart at 22 bytes and 11 instructions. The [full measurements](../../superoptimize/probes/#can-subtraction-reuse-the-same-three-gates) include the separate RV32IMAC size and speed winners.

In the subtraction probes, the only expression that needs changing to reproduce the result is the overflow mask. The tuple x holds (z, original x).

```diff
-    let y = ((x.1 ^ x.0) & (x.1 ^ y)) >> 31;
+    let y = ((y ^ x.1) & (x.1 ^ x.0)) >> 31;
```

These are separate compilations of isolated functions. The order of two commutative operands can affect register allocation. The same bytes are not guaranteed under inlining, other flags, or another compiler. No device timings were taken.

## How the search works

1. Fix the wrapping add or subtract, the saturation correction, and the register interface. Preserve every bit of r2. Only the top bit of r0 matters at the end of the window. The correction overwrites r1 before reading it.
2. Give each slot 18 choices. Choose AND, OR, or XOR, a destination in r0 or r1, and a source in r0, r1, or r2. Both operands are read before the write. Self-aliasing is legal.
3. Allocate one set of instruction selectors for the entire program. Each input gets its own register values. Require precisely one selector per slot and constrain both the updated and untouched registers. Sharing the selectors forces one program to work on all inputs.
4. Each operation acts on each bit independently. All eight triples of sign bits therefore suffice. For addition, require equal operand signs and a changed result sign to signal overflow. For subtraction, require opposite operand signs and a changed sign relative to x.
5. Ask the CDCL solver about zero, one, two, and three slots. A satisfying assignment names a concrete sequence. Check every original clause and replay the instructions against a packed truth table. Save an LRAT refutation for each impossible length. An interrupted solve stops the experiment without a conclusion.

Each operation first succeeds with 126 variables and 3,086 clauses. The solver never receives a list of whole programs. The three-slot search space has only 18^3 = 5,832 possibilities, so a direct loop would also be practical.

The generator orders independent writes by destination and replays the result. It substitutes expressions for registers, putting the earlier comparison first. The macro uses exactly those tokens in a constant assertion and the live arithmetic. In the assertion, bit i of each byte represents the sign triple whose index is x + 2y + 4z. The output must be 0x18 for addition or 0x42 for subtraction.

## What is minimal?

The old four-byte XOR and the new two-byte XOR each count as one gate. Both overflow checks meet the three-gate lower bound. In this restricted instruction set, each update occupies two bytes. Lean proves the encoded six-byte witnesses have minimum length among windows computing the specified bit. The proof says nothing about a processor with an overflow flag, a different way to apply the correction, or an entire function's execution time.

Separately, the compilation certificate compares the eligible implementations in one target profile. A new implementation can improve on yesterday's winner. The measurements must then change with the code.

## Reproduce offline

Start in `tests/solvers/sat-window`. The only dependency is the local solver. Use an edition 2024 Rust toolchain. The program creates a new output directory and refuses to overwrite one.

```sh
cargo test --offline --locked
cargo run --release --offline --locked -- found
```

Compare the generated module with the one compiled by Cargo. If it changes, review the expressions and remeasure the affected probes before updating the shipped file.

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
  lake env lean --run Images.lean --synthesis ../../tests/solvers/sat-window/found
  lake env leanchecker --verbose Overflow pi32v2.Window pi32v2.Arithmetic pi32v2.Subtract
)
```

[Window.lean](../../../lean/superoptimize/pi32v2/Window.lean) proves that each recovered sequence computes the correct overflow bit and that the modeled routine returns the clamped mathematical sum or difference for every pair of signed 32-bit words. It maps every destructive update to one binary gate and applies Shikaku's existing circuit lower bounds. Thus every window in this grammar that computes the overflow bit needs at least three instructions. Each costs two bytes. The proof leaves open whether a different ISA subset, a flag, or a different correction could improve the whole routine.

Separately, an executable Lean check reconstructs all eight ordered clause lists, compares them with the files, checks all six refutations, rejects truncated refutations, and compares both binary images with the encoded witnesses. These file checks are distinct from the kernel theorems. The arithmetic and lower bounds do not depend on the new Rust encoder. The check pins these particular witnesses, so another equally good solver result requires a fresh witness check.

## Check the machine code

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
