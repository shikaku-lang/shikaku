# Synthesize a pi32v2 overflow check with shikaku-sat

What should replace the three lines between the wrapping subtraction and the saturation correction? Give the solver the registers and the desired result. Let it choose the instructions.

This is an offline experiment. It leaves the shipped optimizer, its profiles, and its proc macro unchanged. The solver and Lean files used here are from [Shikaku at bb22d36b](https://github.com/shikaku-lang/shikaku/tree/bb22d36ba9802026a1033d4e9a7e1c33fbf503aff23b1426b65539f6f11be66a).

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
| Current XOR expression | 24 | 11 |
| Generated Rust | 22 | 11 |
| Reordered XOR expression | 22 | 11 |

The existing input-dependent blend also costs 22 bytes and uses nine instructions in the upstream profile. It is ineligible when the operands are secret under the fixed-trace policy. The saving here is two bytes over the current fixed sequence. The synthesized addition ties its fixed counterpart at 22 bytes and 11 instructions.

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

Each operation first succeeds with 126 variables and 3,086 clauses. The solver never receives a list of whole programs. The three-slot search space has only 18^3 = 5,832 possibilities, so a direct loop would also be practical. This experiment measures the resulting code, not solver performance.

## Reproduce offline

Start in `tests/solvers/sat-window`. The only dependency is the local solver. Use an edition 2024 Rust toolchain. The program creates a new output directory and refuses to overwrite one.

```sh
cargo test --offline --locked
cargo run --release --offline --locked -- found
```

The standalone archive includes a populated `found`. To compare a fresh run there, use these commands instead.

```sh
cargo run --release --offline --locked -- trial
diff -ru found trial
```

Each result contains the ordered DIMACS instances, six LRAT refutations across the two operations, and two witnesses as assembly, binary code, and Rust. No cross compiler or Lean installation is needed to run the search.

## Check the proof

From the same crate directory, run the following with Lean 4.37.1. Use a subshell to keep the working directory for the next section.

```sh
(
  set -e
  cd ../../../lean/superoptimize
  export LEAN_PATH="$(mktemp -d)"
  lean -DwarningAsError=true -o "$LEAN_PATH/Saturation.olean" Saturation.lean
  lean -DwarningAsError=true -o "$LEAN_PATH/Subtract.olean" Subtract.lean
  lean -DwarningAsError=true -o "$LEAN_PATH/Overflow.olean" Overflow.lean
  lean -DwarningAsError=true -R pi32v2 -o "$LEAN_PATH/Window.olean" pi32v2/Window.lean
  leanchecker --verbose Window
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

The observed windows contain register operations only. The arithmetic proof models the return value and excludes flags, interrupts, the return instruction, and timing. This experiment does not verify the compiler, the ISA implementation, or hardware constant time. The existing Shikaku subtraction predicate pins the old 24-byte form. Shipping the new result requires checking the new bytes, updating the target model and cost, and rerunning the cross-target and trace checks.
