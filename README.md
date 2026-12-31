<img src="art/shikaku.svg" align="right" width="88" alt="A vermilion brushstroke square">

# Shikaku

[![crates.io](https://img.shields.io/crates/v/shikaku.svg?logo=rust)](https://crates.io/crates/shikaku)
[![CI](https://github.com/shikaku-lang/shikaku/actions/workflows/ci.yml/badge.svg?branch=main&event=push)](https://github.com/shikaku-lang/shikaku/actions/workflows/ci.yml)
[![docs.rs](https://docs.rs/shikaku/badge.svg)](https://docs.rs/shikaku/)
[![MSRV](https://img.shields.io/crates/msrv/shikaku.svg)](rust/Cargo.toml)
[![License](https://img.shields.io/crates/l/shikaku.svg)](#license)

Shikaku is an experimental declarative language for writing executable
specifications alongside Rust.

The central idea is simple: describe what makes an answer correct, and
leave open the question of how to compute it.

Shikaku can serve as an access control logic, a specification language
for model checking Rust programs, or a foundation for program synthesis
and superoptimization.

## Example Use Case

An account has used 90 bytes of its 100-byte quota. A storage service
can accept a write of 10 bytes. One more byte would put the account
over its limit. How can we state that [rule](examples/quota.shk) for
every write?

```rust
predicate fits(q: Quota) {
    require q.used + q.request <= q.limit;
}
```

Read `fits` like a Rust function returning `bool`. Every `require` must
hold. Two writers could each see 10 bytes free and both pass the check.
The Rust service must coordinate the check with reserving the space.

What if all three fields are `u64` and the sum needs 65 bits? Shikaku
compares the [mathematical sum](docs/ARITHMETIC.md). The Rust VM uses
`limit.checked_sub(used)` to find the remaining space. The
[generated Rust](rust/tests/fixtures/quota_aot.rs) widens both addends
to `u128`. Both must reject one more byte at `u64::MAX`.

You can [check existing Rust code with Kani](#model-checking-rust-with-kani),
[run a rule in your application](#choose-a-workflow), or use one to
[choose between implementations](#how-can-we-improve-a-rust-program).
Our [design philosophy](docs/PHILOSOPHY.md) starts with `fits` and
asks what we could learn by [leaving one field blank](docs/PHILOSOPHY.md#what-if-we-left-one-argument-blank).

In Japanese, *shikaku* can mean 資格 (qualification) or 四角 (square).
A proof of the first ends with the second. □

## How can we improve a Rust program?

The experimental [`superoptimize`](rust/superoptimize/) crate searches
for cheaper ways to compute an integer result. Its own
[`fits` predicate](superoptimize/policy.shk) checks a proposed instruction
sequence against the caller's cost and disclosure limits. A shorter
sequence can still fail if it branches on a secret input.

At compile time, the Rust attribute searches for a replacement and
emits a certificate for Rust to check. The [search](rust/superoptimize-core/)
and the checker both call the [same generated predicate](rust/superoptimize-core/src/policy.rs).

See [what we have proved](rust/superoptimize/#what-have-we-proved),
compare [the emitted instructions](tests/superoptimize/probes/) on
eleven targets, or [try a rewrite](lean/superoptimize/#what-must-the-replacement-preserve)
that preserves the result but changes what a later branch can observe.

## Example

ShellGuard tracks a remote command as a *job*. Its owner can give a
dashboard permission to read a summary of the job. We call that
permission a *grant* and the dashboard a *reader*.

In the [ShellGuard example](examples/status.shk), an authorized reader
can lose access to a job between asking for its status and receiving the reply.

Suppose the server saves `Pending` and the first reply gets lost.
Normally the dashboard can retry and receive that same answer.
What if the owner revokes the grant before the retry? A server that
reuses its first decision would still send `Pending`.

That's a [time-of-check to time-of-use race](https://cwe.mitre.org/data/definitions/367.html)
(TOCTTOU). The summary describes the job when the dashboard asked.
Permission to send it must still hold when the server releases the reply.

The host checks `status` both when it accepts the request and before
it delivers the reply.
On each retry the host keeps the original request, grant, and summary.
It supplies fresh facts, including whether the grant has been revoked.

Here is the part that handles revocation.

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

Shikaku checks the facts the host supplies. The host must coordinate
the final check with releasing the reply so revocation cannot slip
between them. [Follow the retry through the policy](docs/TUTORIAL.md).

ShellGuard uses the rule [to check its Rust implementation](#model-checking-rust-with-kani)
without running the Shikaku VM in the server.

What if a credential restricts the operation or sets a deadline?
The [caveat example](examples/caveat.shk) uses `match` to tell them apart.

```rust
predicate satisfied(c: Caveat, r: Request) {
    require match c {
        Caveat::ReadOnly => r.is_read,
        Caveat::ExpiresAt(deadline) => r.now < deadline,
    };
}
```

The compiler checks that each [enum variant](docs/ENUMS.md) appears
exactly once. Only the `ExpiresAt` arm can use `deadline`.

## What can we leave blank?

**Every Shikaku program is a predicate. Every non-Boolean output is a witness.**

Today Shikaku checks the facts you supply. Suppose we could ask for the
largest request that fits the quota. The answer, 10, is a *witness*.
Put it back into the rule and the check passes. To establish that 10
is the largest, we also have to rule out every larger request.

In authorization, our goal is to write one rule for both **issuing
and verifying** a credential. Given a request for read access before
tick 100, an issuer would construct credential bytes. Under the same
conditions, the verifier must recover exactly those restrictions from
the bytes. The bytes are the witness. If the issuer can choose the
role, [which permissions are unavoidable?](docs/LEAST_AUTHORITY.md)
See [future work on non-Boolean outputs](docs/WITNESSES.md).

One [experiment](docs/SAT.md) asks a Rust SAT solver to find two words
that distinguish a proposed optimization from the original comparison.
When no such pair exists, a proof can tell us why. Lean checks it.
The separate [`shikaku-sat` crate](rust/shikaku-sat/) runs offline.
In a [scheduling experiment](docs/EXTENSIONS.md), the same solver
finds an order that needs only three live values and explains why
two cannot suffice. A caller can check the order without the solver.

**The witness can itself be a program.** We can ask for one credential
that passes the check, or for an issuer that constructs a credential
for every feasible request. Even a [compiler](docs/WITNESSES.md#can-a-checker-produce-a-compiler)
can be built this way. When designing language features, we favor rules
that let Lean [derive a reusable procedure](docs/WITNESSES.md#from-one-witness-to-a-program)
before the first request arrives.

## More examples

In [the lease policy](examples/lease.shk), one predicate works for
any resource type.

```rust
predicate expires_no_later<T>(a: Lease<T>, b: Lease<T>) {
    require a.until <= b.until;
}
```

Using the same [type parameter](docs/GENERICS.md) twice rules out
comparing a job lease with a window lease. The VM reads just the two
deadlines. It never loads the resource IDs.

The [quota rule](examples/narrow.shk) also works with four-bit counters
and a five-bit limit.

```rust
struct Quota {
    used: uint<4>,
    request: uint<4>,
    limit: uint<5>,
}
```

With 15 bytes used, one more fits a limit of 16. Supplying 16 as
the four-bit counter itself [denies the request](docs/ARITHMETIC.md#narrow-inputs).
The host still passes ordinary words. A [generic predicate](examples/counter.shk)
can take the width as a compile-time parameter. Check an exact credit
with `before + credit == after` or a debit with `after + debit == before`.
Neither comparison can silently wrap.

An [upload policy](examples/upload.shk) can require every requested
permission, forbid either of two operations even if granted, and cap
the size without asking the host to supply the limit.

```rust
predicate upload(r: Upload) {
    require r.requested != 0;
    require contains_bits(r.granted, r.requested);
    require !intersects_bits(r.requested, 12);
    require r.bytes <= 4096;
}
```

Mask 12 selects bits 2 and 3, counting from zero. With `granted = 7`,
a request for bits 0 and 1 (mask 3) can pass. A request for bit 2
(mask 4) fails even though the grant includes it.

The [fingerprint policy](examples/fingerprint.shk) compares a public
32-byte value with a candidate up to 64 bytes long.

```rust
predicate matches(f: FingerprintCheck<64>) {
    require bytes_equal(f.candidate, f.expected);
}
```

A matching prefix with a 33rd byte returns false. A 65th byte violates
the [input contract](docs/GRAMMAR.md#byte-contracts) before evaluation.
Even a policy that negates the comparison gets no decision in that case.

For a larger example, [follow a software update](docs/TUF.md).
The [TUF policy](examples/tuf.shk) checks which delegated role can
supply a file and when the client can reuse cached metadata.

**New to logic languages?** [Follow one lost reply](docs/TUTORIAL.md)
from a Rust truth table to the four instructions that check a grant's
lifetime. You'll also see why a retry can get a different answer from
a new request at the same instant in [the Lean model](docs/LEAN.md#from-an-answer-to-a-reply).

## Choose a workflow

The [Lean compiler](lean/Main.lean) turns [Shikaku v0.2](docs/GRAMMAR.md)
source (`.shk`) into bytecode (`.shkc`). [Build the example once](docs/THREE-WAYS.md#build-the-common-input)
and use the same bytes in each workflow.

**Shikaku v0.2 is in development.** The Rust crate is `0.2.0-pre`.
The goal for the next release is a soft freeze of the [core instruction set](docs/GRAMMAR.md#bytecode).
We can decide on a longer-term freeze after testing these encodings
across hosts. Incompatible changes remain possible.

| I want to... | Start here |
| --- | --- |
| Check existing Rust code against an executable rule | [Model checking with Kani](docs/THREE-WAYS.md#model-check-rust) |
| Find a shortest program for a Boolean function | [Superoptimization and information loss](docs/SUPEROPTIMIZATION.md) |
| Build a fixed policy into an application | [Generate a named Rust predicate](docs/THREE-WAYS.md#generate-a-named-rust-predicate) directly from source or [specialize existing bytecode](docs/THREE-WAYS.md#generate-a-rust-function) |
| Call a fixed policy from a Wasm host | [Generate a WebAssembly module](docs/WASM.md) |
| Load policies at runtime, even on `no_std` | [Embed the allocation-free VM](docs/THREE-WAYS.md#embed-the-vm) |
| Compare borrowed byte inputs or check an upload range | [Use the Rust byte input API](rust/README.md#borrowed-byte-inputs) |
| Read a field across a byte boundary or borrow a payload | [Destructure binary data](docs/BINARY.md) |
| Evaluate bytecode from C, C++, or another language with a C ABI | [Build the optional C interface](rust/FFI.md) |

For either source syntax, `compile` selects the marker and `inspect`
reads it. Scalar programs retain marker `01`. Byte inputs use marker
`02` and the Rust VM's `bytes::Program`. A program that destructures
bytes uses marker `03` and [`patterns::Program`](rust/README.md#destructuring-binary-data).
Rust code generation, Wasm, and the C interface require scalar programs.

The host chooses a policy, supplies fresh facts, and acts on the result.
None of these execution paths needs Lean at runtime.

## Where we're headed

**Smart compiler, deliberately simple VM.** Suppose a [grant](examples/grant.shk)
began at tick 10. What's the shortest lifetime that still covers tick 39?
An [eight-bit SAT experiment](docs/WITNESSES.md#can-sat-find-a-program)
suggested a formula. [Lean proves](lean/Shikaku/Grant.lean) that the
guarded formula gives the shortest lifetime for any feasible request.
With a cap of 32 ticks it returns 30. The Rust VM can check coverage
in four instructions. The search stays in Lean.

**Every admitted authorization program must terminate with a well-defined
result, within a statically established resource bound.** The VM checks
stack depth, instruction budget, and input table lengths before running
a policy. For byte inputs it also checks every length contract and
the [byte comparison budget](docs/ARITHMETIC.md#byte-lengths).

**Central policy, local decisions.** A security team should be able to
[write and publish one policy](docs/DEPLOYMENT.md) for production
services written in different languages. Each service would run the VM
locally. Given the same facts, a gateway and a worker should reach
the same decision. The worker checks again before delivery, so it can
withhold a reply if the grant has since been revoked.
The [experimental interface descriptor](docs/INTERFACE.md) records
which named inputs a new policy expects from an existing host.

**Delegation.** An access control list (ACL) can name Alice as a reader
of job 7. We also want to support the [object-capability
model](docs/GENERICS.md#other-use-cases) (OCap). Alice could give a
monitor an unforgeable handle that lets it read just that job's status.
Passing the number 7 grants no such authority.

**Smart contracts.** Given the current state, a transaction, and explicit
facts, a contract could check a proposed next state and list of effects.
Together they would be a [witness to a permitted transition](docs/WITNESSES.md#state-transitions).
The host would commit the transition and perform the effects.

**Denying an effect and consuming authority are independent operations.**
For example, a request with the wrong token leaves the owner's launch
approval intact. Once the owner commits to a launch, a failed final
check must consume the pending handoff without dispatching the job.
Neither case sends a command. Only the first permits a fresh attempt.

**Protocol verification.** As a verification language for engineering
authorization protocols, Shikaku should let us [reason about whole
histories](docs/LEAN.md#from-an-answer-to-a-reply). Proving at most one
dispatch still permits a single dispatch after a failed final check.
We also need to prove that restoring authorization cannot revive the
spent handoff.

Other directions include [language-specific backends](docs/BACKENDS.md)
and [proving a decision in a zkVM](docs/PROVING.md).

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
policy and supplies fresh facts for the admitted request. The example
checks the file against the program in its [generated Rust bindings](docs/THREE-WAYS.md#generate-typed-rust-bindings)
and compares the VM and Rust decisions. Try the [clock swap](docs/THREE-WAYS.md#embed-the-vm)
to see why checking table lengths alone would be insufficient.
To run bytecode without installing Lean, see the [Rust quick start](rust/README.md#quick-start).

## Model checking Rust with Kani

[ShellGuard #34](https://github.com/iqlusioninc/shellguard/pull/34)
uses this policy to check the server's Rust code. If a reply is lost,
an authorized retry can recover only the original snapshot. It cannot
reveal a later change in job status or restore access after revocation.

Kani holds the 72-byte program fixed and treats all 1,090 input bits
as symbolic. It proves that the interpreter agrees with a Rust
transcription of [`ShellGuard.allowed`](lean/Shikaku/Reference.lean#L85)
for every input to that program. Separate proofs check the job window
and login cache against the same predicate. ShellGuard uses Shikaku
only for verification.

Shikaku can also [specialize the bytecode](docs/DESIGN.md#specializing-a-fixed-program)
to generate a [Rust predicate](rust/tests/fixtures/status.rs). A
[separate Kani check](docs/AUDIT.md#check-the-generated-rust) compares that
function with the interpreter for every input to the status program.

## What Lean checks

For scalar programs the compiler preserves the meaning of the typed
expression produced by the parser. The [finite-input proof](lean/Shikaku/Preparation.lean)
characterizes successful execution of arbitrary scalar programs.

In the [scalar compiler](lean/Shikaku/Compiler.lean), the instruction
list is a [witness](docs/WITNESSES.md#can-a-checker-produce-a-compiler).
Given one rule per scalar expression form, **three lines of Lean**
build the instruction list and prove it follows the rules. The rules
determine a unique program for every tree and continuation. A separate
[comparison](lean/Shikaku/ScalarReference.lean) proves exact agreement
with the previous emitter, down to the order of the operands.
[Could Shikaku check its own compilation?](docs/BOOTSTRAPPING.md)

For programs with byte inputs, the [Lean validator](lean/Shikaku/ByteVM.lean)
predicts the peak stack depth and when an invocation yields a decision.
For both byte formats, [the compiler proof](lean/Shikaku/ByteCorrect.lean)
starts with a successfully compiled, checked entry. On every call the
Lean VM checks its budgets and scalar inputs first. The remaining
result agrees with the entry, including missing byte inputs, invalid
lengths, and failed [binary patterns](docs/AUDIT.md#check-binary-patterns).

The [ShellGuard proof](lean/Shikaku/Status.lean)
also compares reader-visible reply bytes across different private histories.

Lean proves that combining the typed requirements gives their conjunction.
For a valid selector, the [lowered match](lean/Shikaku/Surface/Selector.lean)
returns the selected arm's answer even though the VM evaluates all arms.
For a generic call, [successful inference](lean/Shikaku/Surface/Infer.lean)
binds every type parameter and reconstructs the caller's argument types.
Parsing, name resolution, and the Rust implementation are tested against
the model. They have no general equivalence proof. This prototype has no
cryptographic operations, credential issuer, or policy I/O.

- [Read your first proof and try it in Lean](docs/LEAN.md)
- [Find a definition, test, or theorem in the source](docs/README.md#follow-the-code)
- [Language, compiler, and VM references](docs/README.md#the-current-language)
- [Audit the proofs, rerun them in Nanoda, and try breaking one](docs/AUDIT.md)
- [Build and test commands](AGENTS.md)
- [Propose a language change or read the RFCs](rfcs/README.md)

## Influences

Shikaku is inspired by the work of **Martín Abadi** on access control.
A statement can be authentic without its author having the authority
to decide the question at hand. A service might trust an employer to
say who works there but reserve for itself the decision about who may
read a job's status.

Read [the history behind these choices](docs/INFLUENCES.md), from
Binder and KeyNote to partial evaluation and bounded model checking.
The [modes proposal](docs/MODES.md) explores what Mercury might teach
us about generating an issuer from a verifier.

## License

Shikaku is licensed under the [Apache License, Version 2.0](LICENSE-APACHE)
or the [MIT License](LICENSE-MIT), at your option.

### Contribution

Unless you explicitly state otherwise, any contribution intentionally
submitted for inclusion in the work by you, as defined in the Apache-2.0
license, shall be dual licensed as above, without any additional terms
or conditions.

Shikaku was developed with assistance from OpenAI Codex.
