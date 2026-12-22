# Working on Shikaku

Start with [the grant proof](lean/Shikaku/Time.lean), [design](docs/DESIGN.md),
[type system](docs/TYPES.md), and [Shikaku v0.1 grammar](docs/GRAMMAR.md).
Keep the policy language first-order, deterministic, and free of I/O.
The host owns trust decisions and effects.

## Boundaries

- Keep the semantics, bytecode compiler, and proofs in `lean/`. Match the
  case of `Shikaku.*` imports in `lean/Shikaku/`. Import new modules from
  `lean/Shikaku.lean` directly or transitively so the axiom audit sees them.
  Use the pinned toolchain and standard library.
- Keep the Rust interpreter in `rust/`. Preserve Rust 1.85, `no_std`, and
  the fixed stack. Avoid unsafe code, allocation, and dependencies in the
  library. Keep file handling and argument parsing in the host examples.
- Review changes to source typing, opcodes, wire bytes, costs, and stack
  limits together. Version incompatible changes. Check both interpreters,
  examples, and fixtures. Explain the invariant above each nontrivial
  calculation, including units and overflow behavior.
- Keep the named and core status examples in sync. Both must compile
  to the independent byte literal in `lean/Shikaku/Status.lean`. Check
  the `entry` bindings against `Status.facts` when reviewing field names.
- Keep the ShellGuard specification independent of the compiler and VM.
  Never weaken a theorem or change the oracle to accommodate an implementation.
  No proof holes, new axioms, or compiler-trusting proof shortcuts.
- State the distinction between proved and tested behavior. In particular,
  the Rust interpreter is checked against examples, not verified by Lean.

## Writing language documentation

- Use `.shk` for source and `.shkc` for compiled bytecode. Name the
  language after the crate's major and minor versions (Shikaku v0.1).
  Refer to the bytecode format separately (SHK v1).
- Lead the README with a short example of Shikaku's named syntax.
  Show the code before installation instructions or compiler details.
- Introduce each language feature with an example, then explain what
  it means using the names and values in the example.
- Keep runnable policies in `examples/` and compile them in CI. Copy
  excerpts verbatim and link directly to the complete source.
- Label proposed syntax and examples that intentionally fail to compile.
- Keep the formal grammar and bytecode format in [GRAMMAR.md](docs/GRAMMAR.md)
  and compiler internals in [DESIGN.md](docs/DESIGN.md).

## Checks

Run `typos` from the repository root. From `lean/`:

```sh
lake build
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Shikaku
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/grant.shk ../grant.shkc
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/status.shk ../status.shkc
lake env lean -DwarningAsError=true --run Check.lean --binaries ../grant.shkc ../status.shkc
lake env lean -DwarningAsError=true --run Main.lean specialize ../status.shkc .lake/status.rs
cmp .lake/status.rs ../rust/tests/fixtures/status.rs
```

Also run the [independent checker](docs/AUDIT.md#a-second-implementation).
Keep the CI release checksum aligned with `lean/lean-toolchain`. From `rust/`:

```sh
cargo +1.85.0 check --locked --all-targets
cargo fmt --all --check
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked --all-targets
cargo test --locked --doc
cargo run --locked --example eval -- ../grant.shkc --words 10,30,39 --budget 4
cargo run --locked --example status -- ../status.shkc
```

For changes to specialization, run the [Kani comparison](docs/AUDIT.md#check-the-generated-rust)
against the checked status bytes. Regenerate the Rust fixture with
`specialize` and review the diff instead of editing it by hand.

Only for an intentional change to the shared vectors, use
`lake env lean --run Check.lean --write-fixtures` from `lean/` and review
each changed byte and decision in `rust/tests/fixtures/status.txt`.

See [Releasing the Rust interpreter](docs/RELEASING.md) for the package
checks, tag format, and Trusted Publishing configuration.
