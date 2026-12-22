<img src="art/shikaku.svg" align="right" width="88" alt="A vermilion brushstroke square">

# Shikaku

[![crates.io](https://img.shields.io/crates/v/shikaku.svg?logo=rust)](https://crates.io/crates/shikaku)
[![CI](https://github.com/shikaku-lang/shikaku/actions/workflows/ci.yml/badge.svg?branch=main&event=push)](https://github.com/shikaku-lang/shikaku/actions/workflows/ci.yml)
[![docs.rs](https://docs.rs/shikaku/badge.svg)](https://docs.rs/shikaku/)
[![MSRV](https://img.shields.io/crates/msrv/shikaku.svg)](rust/Cargo.toml)
[![License](https://img.shields.io/crates/l/shikaku.svg)](#license)

An experimental language for authorization predicates. A program takes
immutable facts and returns a Boolean. The host chooses the policy, supplies
the facts, and decides what to do with the result.

The [compiler and reference machine](lean/) are written in Lean. The
[Rust interpreter](rust/) runs the same bytes with no allocator, unsafe
code, JIT, or dependencies. To run a compiled policy without installing
Lean, see the [Rust quick start](rust/README.md#quick-start).

In Japanese, *shikaku* can mean 資格 (qualification) or 四角 (square).
A proof of the first ends with the second. □

## Try the first proof

A grant starting at tick 10 for 30 ticks is valid at 10 and 39, but expires
at 40. The [first proof](lean/Shikaku/Time.lean) shows exactly why checking the
grant's age works. Here's that rule in the compact
[core syntax](examples/grant.shikaku):

```text
; claim tick, lifetime in ticks, current tick
(within word:0 word:1 word:2)
```

Install [Elan](https://lean-lang.org/install/) and [Rust](https://rustup.rs/).
Start each example from the repository root. Run Lake in `lean/` so Elan
selects the pinned toolchain.

```sh
(
  cd lean
  lake build
  lake env lean --run Main.lean compile ../examples/grant.shikaku ../grant.shk
  lake env lean --run Main.lean inspect ../grant.shk
)
```

The three columns are the instruction number, stack depth before and after,
and operation. The instruction count is also the required execution budget.

```text
12 bytes, 4 instructions
0  0 -> 1  word:0
1  1 -> 2  word:1
2  2 -> 3  word:2
3  3 -> 1  within
```

Try a new sample without recompiling:

```sh
cargo run -q --manifest-path rust/Cargo.toml --example eval -- grant.shk --words 10,30,39
cargo run -q --manifest-path rust/Cargo.toml --example eval -- grant.shk --words 10,30,40
```

The first invocation prints `allow` (exit 0), the second `deny` (exit 1).
Try `--budget 3` or omit the current tick: these are errors (exit 2).
The [runner](rust/examples/eval.rs) also takes `--flags true,false` and
`--ids` with comma-separated 16-byte IDs in hex.

## Writing a named policy

[ShellGuard's status reader](examples/status.shikaku) checks an authenticated
exchange, revocation, identities, and two independent clocks. The host
rechecks access before delivering a cached answer. The demo uses synthetic
facts and does not contact a running service.

The experimental [named syntax](docs/GRAMMAR.md#named-policies) gives each
input a field name. A predicate holds when all its requirements hold.
Here are two predicates from the example:

```rust
predicate status(grant: Grant, request: Request, facts: Facts) {
    require eligible(grant, facts);
    require matches(grant, request, facts);
    require valid(grant, request, facts);
}

predicate valid(grant: Grant, request: Request, facts: Facts) {
    require request.valid_from <= facts.unix < request.valid_until;
    require within(grant.claimed, grant.lifetime, facts.elapsed);
}
```

The `entry status` block maps fields to the host's input tables.
The Lean frontend expands calls and resolves those names before
assembly. The result is byte-for-byte identical to the
[original core policy](examples/status.core.shikaku).

```sh
(
  cd lean
  lake build
  lake env lean --run Main.lean compile ../examples/status.shikaku ../status.shk
)
cargo run -q --manifest-path rust/Cargo.toml --example status -- status.shk
```

```text
72 bytes, 34 instructions
admission: true
delivery (still live): true
delivery (revoked): false
delivery (lease expired): false
delivery (certificate expired): false
```

## What Lean checks

The compiler preserves the meaning of the typed expression produced by the
parser. For arbitrary bytecode, validation predicts whether execution can
finish with complete inputs and a sufficient budget. The [ShellGuard proof](lean/Shikaku/Status.lean)
also compares reader-visible reply bytes across different private histories.

Lean proves that combining the typed requirements gives their conjunction.
Parsing, name resolution, and the Rust implementation are tested against
the model. They have no general equivalence proof. This prototype has no
cryptographic operations, credential issuer, or policy I/O.

- [Type system, from named fields to VM values](docs/TYPES.md)
- [Grammar, execution limits, and byte encoding](docs/GRAMMAR.md)
- [Design, input bindings, and proof boundaries](docs/DESIGN.md)
- [Audit the proofs, rerun them in Nanoda, and try breaking one](docs/AUDIT.md)
- [Build and test commands](AGENTS.md)

## Influences

Shikaku is inspired by the work of **Martín Abadi** on access control.
A statement can be authentic without its author having the authority
to decide the question at hand. A service might trust an employer to
say who works there but reserve for itself the decision about who may
read a job's status.

Start with Abadi's [Logic in Access Control](https://users.soe.ucsc.edu/~abadi/Papers/fosad-acllogic.pdf).
Sections 2 and 4.1 distinguish what a principal says from what it
controls. Section 7.2 examines John DeTreville's **Binder**,
where a signed certificate can carry a rule attributed to its issuer.

Matt Blaze and his collaborators showed how local policy can use
credentials in **PolicyMaker** and **KeyNote**. **Pact** and Dan
Robinson's **Ivy** at Chain offer two precedents for expressing
authorization as a small set of declarative checks.
**Mercury** suggests how to [derive an issuer from a verifier](docs/MODES.md)
by changing which arguments a predicate receives and which it produces.

See [Influences and further reading](docs/INFLUENCES.md) for the papers,
languages, and systems behind these ideas, including Macaroons, Biscuit,
and the type systems that informed the design.

## License

Shikaku is licensed under the [Apache License, Version 2.0](LICENSE-APACHE)
or the [MIT License](LICENSE-MIT), at your option.

### Contribution

Unless you explicitly state otherwise, any contribution intentionally
submitted for inclusion in the work by you, as defined in the Apache-2.0
license, shall be dual licensed as above, without any additional terms
or conditions.

Shikaku was developed with assistance from OpenAI Codex.
