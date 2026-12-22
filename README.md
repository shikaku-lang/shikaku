<img src="art/shikaku.svg" align="right" width="88" alt="A vermilion brushstroke square">

# Shikaku

[![crates.io](https://img.shields.io/crates/v/shikaku.svg?logo=rust)](https://crates.io/crates/shikaku)
[![CI](https://github.com/shikaku-lang/shikaku/actions/workflows/ci.yml/badge.svg?branch=main&event=push)](https://github.com/shikaku-lang/shikaku/actions/workflows/ci.yml)
[![docs.rs](https://docs.rs/shikaku/badge.svg)](https://docs.rs/shikaku/)
[![MSRV](https://img.shields.io/crates/msrv/shikaku.svg)](rust/Cargo.toml)
[![License](https://img.shields.io/crates/l/shikaku.svg)](#license)

Shikaku is an experimental first-order language for specifying
authorization policies. You can run a policy in Shikaku's safe Rust
interpreter or use the [Lean compiler](lean/) to generate a
[standalone Rust function](rust/tests/fixtures/status.rs) from it.

The interpreter is small enough to run inside
[Kani](https://model-checking.github.io/kani/), so you can model check
Rust code against an independent, executable specification.

In Japanese, *shikaku* can mean 資格 (qualification) or 四角 (square).
A proof of the first ends with the second. □

## Example

In the [ShellGuard example](examples/status.shk), an authorized reader
can lose access to a job between asking for its status and receiving the reply.
The host checks `status` both when it accepts the request and before
it delivers the reply.

Here's part of the policy:

```rust
predicate status(grant: Grant, request: Request, facts: Facts) {
    require eligible(grant, facts);
    require matches(grant, request, facts);
    require valid(grant, request, facts);
}

predicate eligible(grant: Grant, facts: Facts) {
    require live(facts);
    require grant.reader != grant.owner;
}

predicate live(facts: Facts) {
    require facts.bound;
    require !facts.revoked;
}
```

Every `require` must hold. If `facts.revoked` is true at delivery,
`live`, `eligible`, and `status` all return false. The host withholds
the cached reply.

The host chooses the policy, supplies immutable facts for each check,
and acts on the Boolean result. The [Lean compiler](lean/) compiles
[Shikaku v0.1](docs/GRAMMAR.md) source (`.shk`) to SHK v1 bytecode
(`.shkc`). The [Rust interpreter](rust/) supports `no_std` and needs
no allocator, JIT, or dependencies.

## Run the policy

The [full policy](examples/status.shk) also checks the reader's
identity, the job and window IDs, and two independent clocks. Its
[`entry status` block](docs/GRAMMAR.md#named-policies) maps typed fields
to the host's input tables.

Install [Elan](https://lean-lang.org/install/) and [Rust](https://rustup.rs/).
From the repository root, compile the policy and run the [example host](rust/examples/status.rs)
with synthetic facts:

```sh
(
  cd lean
  lake build
  lake env lean --run Main.lean compile ../examples/status.shk ../status.shkc
)
cargo run -q --manifest-path rust/Cargo.toml --example status -- status.shkc
```

```text
72 bytes, 34 instructions
admission: true
delivery (still live): true
delivery (revoked): false
delivery (lease expired): false
delivery (certificate expired): false
```

The four delivery cases are independent. Each reuses the same compiled
policy and supplies fresh facts for the admitted request.
To run bytecode without installing Lean, see the [Rust quick start](rust/README.md#quick-start).

## Model checking Rust with Kani

[ShellGuard #34](https://github.com/iqlusioninc/shellguard/pull/34)
uses this policy to check the server's Rust code. If a reply is lost,
an authorized retry can recover only the original snapshot. It cannot
reveal a later change in job status or restore access after revocation.

Kani holds the 72-byte program fixed and treats all 1,090 input bits
as symbolic. It proves that the interpreter agrees with a Rust
transcription of [`ShellGuard.allowed`](lean/Shikaku/Reference.lean#L62)
for every input to that program. Separate proofs check the job window
and login cache against the same predicate. ShellGuard uses Shikaku
only for verification.

Shikaku can also [specialize the bytecode](docs/DESIGN.md#specializing-a-fixed-program)
to generate a [Rust predicate](rust/tests/fixtures/status.rs). A
[separate Kani check](docs/AUDIT.md#check-the-generated-rust) compares that
function with the interpreter for every input to the status program.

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
