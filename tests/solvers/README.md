# Reproduce the solver comparison

These are isolated experiments for [the solver survey](../../docs/SAT.md).
Run the commands from this directory. Neither workspace crate depends
on these packages. The two build failures below record why the versions
we tried did not meet the embedded target. They are outside normal CI.

## Can a bitvector solver catch the wrong rewrite?

The [smtlite probe](smtlite/src/main.rs) tries unsigned comparisons at
8, 16, 32, and 64 bits. Each query asks for a disagreement and checks
any returned model in Rust. A budget of 100,000 decisions leaves the
correct comparison unresolved above 8 bits on this version.

```sh
cargo run --locked --release --manifest-path smtlite/Cargo.toml
cargo tree --locked --manifest-path smtlite/Cargo.toml
```

For [SMT-Rex](../../lean/lrat/README.md#replay-and-regenerate), first
build the pinned upstream CLI as described in the Lean experiment.
Try the same question at 32 and 64 bits. The CLI uses status 20 for
unsatisfiable and 10 for satisfiable. The last query also prints a model.

```sh
solver=../../lean/.lake/smt-rex/target/debug/smt-rex
"$solver" comparison32.smt2
"$solver" comparison.smt2
"$solver" reversed.smt2
```

The first two files use `(bvult b a)`. The [negative control](reversed.smt2)
uses `(bvult a b)`. At `a = 1`, `b = 0`, the original returns true and
the replacement returns false. Switch to [Lean-generated clauses](../../lean/CheckLRAT.lean)
for proof output. At this revision the CLI accepts LRAT requests for
DIMACS, and Alethe requests for QF_UF and QF_LRA.

## Which builds require the standard library?

We used Rust 1.95.0 on Linux for these portability checks. The
[OxiZ probe](oxiz/src/lib.rs) re-exports three types. It exercises
the build and says nothing about solver accuracy. The hosted control
with `std` should succeed.

```sh
cargo +1.95.0 check --locked --manifest-path oxiz/Cargo.toml --features oxiz/std
```

Run the following checks individually with the RISC-V target installed.
With defaults disabled, OxiZ 0.3.4 failed in `oxiz-sat` on both targets.
The errors included references to `std`, `proof`, and `FxHashMap`.
smtlite 0.2.0 compiled on the host. Its library required `std`
on RISC-V even with default features disabled.

```sh
cargo +1.95.0 check --locked --manifest-path oxiz/Cargo.toml
cargo +1.95.0 check --locked --manifest-path oxiz/Cargo.toml --target riscv32imac-unknown-none-elf
cargo +1.95.0 check --locked --manifest-path smtlite/Cargo.toml --target riscv32imac-unknown-none-elf
```

The corresponding check for the fork builds just the library. A final
executable would need to supply an allocator.

```sh
cargo +1.95.0 build --locked --manifest-path ../../rust/Cargo.toml -p shikaku-sat --target riscv32imac-unknown-none-elf
cargo tree --locked --manifest-path ../../rust/Cargo.toml -p shikaku-sat
```
