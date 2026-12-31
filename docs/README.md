# Shikaku documentation

## Start with a question

1. [Can I still send this reply?](TUTORIAL.md) Read a rule like a Rust
   function, try a type error, and trace a grant through four instructions.
2. [Where should the rule run?](THREE-WAYS.md) Embed the VM, generate
   a Rust function, or use a policy only when model checking with Kani.
3. [What does a proof buy me?](LEAN.md) Run a Lean definition, read a
   theorem, and follow the result all the way to a reader's reply.
4. [Which role can supply an update?](TUF.md) Check a TUF delegation
   search, including what happens when the first role has no match.
5. [What would make an answer right?](PHILOSOPHY.md) Start with one
   rule and follow it from checking a request to constructing a program.

Have Rust and no Lean installation? Start with the [12-byte example](../rust/README.md#quick-start).
For the full demo, [compile and run the status policy](../README.md#run-the-policy).

## How the pieces fit

Both [named](../examples/status.shk) and [core](../examples/status.core.shk)
syntax describe the same status rule. The top half of this diagram runs
in Lean. At the bottom, Kani compares the two Rust paths. The separate
[WebAssembly path](WASM.md) has execution tests, not a Kani proof.

```mermaid
flowchart TD
    Named["Named policy (.shk)"] -->|resolve fields| Tree["Typed expression"]
    Core["Core policy (.shk)"] -->|check slots| Tree
    Tree -->|compile and encode| Bytes["Bytecode (.shkc)"]
    Bytes -->|validate| VM["Rust VM"]
    Bytes -->|specialize| Fixed["Typed expression with fixed input layout"]
    Fixed -->|print| Native["Generated Rust function"]
    Fixed -->|encode| Wasm["WebAssembly module"]
    VM -->|evaluate| Check["Kani compares answers"]
    Native -->|call| Check
```

For this comparison, Kani supplies the same symbolic inputs to both
paths. A separate [Lean proof](LEAN.md#read-a-policy-as-a-proposition)
compares the status program with an independent statement of the rule.
In a running application the host supplies real facts to whichever
path it uses and decides what to do with the answer.

## Future directions

These guides distinguish proposed features from the experiments you can run today.

- [Non-Boolean outputs as witnesses](WITNESSES.md). Find a grant
  lifetime, a credential, or a compiled program that satisfies a rule.
  [Choose a preferred witness](WITNESSES.md#can-the-ordering-be-a-predicate) using two predicates.
  Try [synthesizing a formula with SAT](WITNESSES.md#can-sat-find-a-program).
  Compare [approaches to construction](WITNESSES.md#how-to-find-a-witness)
  and [Lean libraries](WITNESSES.md#tools-to-try-in-lean).
- [What can a superoptimizer forget?](SUPEROPTIMIZATION.md) Follow a
  conditional selection from three register updates to a 512-byte
  table. Find the same selector in [Windows graphics and RISC-V](SUPEROPTIMIZATION.md#where-have-we-seen-this-byte-before),
  then see why [one more input](SUPEROPTIMIZATION.md#a-fourth-input-changes-what-we-can-compute)
  can make the same job impossible.
- [Could Shikaku compile itself?](BOOTSTRAPPING.md) Catch a compiler
  that swaps two loads, [derive a bounded tree traversal](BOOTSTRAPPING.md#can-we-derive-a-bounded-traversal),
  and ask how little of the language a bootstrap compiler would need.
- [Why fork a SAT solver?](SAT.md) Compare the Rust solvers, reproduce a
  six-line certificate, and see what Lean proves about the shorter program.
- [How many values must stay live?](EXTENSIONS.md) Use `shikaku-extensions`
  to search for a topological order, check it without allocating, and
  replay an LRAT refutation of a smaller bound. See why
  [any checked order preserves the result](EXTENSIONS.md#can-a-scheduler-change-the-answer).
- [Which permissions are unavoidable?](LEAST_AUTHORITY.md) Prove when
  an issuer can grant the least authority. Try
  [deriving a combining operation](LEAST_AUTHORITY.md#can-lean-derive-the-combining-operation)
  from the permissions of three roles.
- [One policy across services](DEPLOYMENT.md): publish a rule centrally,
  update local evaluators, and enforce it in a Rack application.
- [Downstream backends](BACKENDS.md): write a generator in the target
  language and use Lean to check each translation.
- [Proof targets](PROVING.md): run generated Rust as a RISC Zero guest,
  check arithmetic with SAW, or compile to algebraic constraints.

## Follow the code

The [file driver](../lean/Main.lean) reads and writes files. The
[Lean library](../lean/Shikaku.lean) works on values. The
[Rust crate](../rust/src/lib.rs) starts at the bytecode boundary.
Pick one question and follow it across that boundary.

| Question | Start here | Follow it to |
| --- | --- | --- |
| How does `q.job` become `id:0`? | [Named syntax](../lean/Shikaku/Surface/Parser.lean) | [`layout`, `bind`, and `lowerTest`](../lean/Shikaku/Surface.lean) |
| Why must two leases agree on a resource type? | [`expires_no_later`](../examples/lease.shk) and [`infer_sound`](../lean/Shikaku/Surface/Infer.lean) | [Schema checks](../lean/Shikaku/Surface/Schema.lean) and [`Lease.checked`](../lean/Shikaku/Lease.lean) |
| Does substituting before field lookup change its type? | [`TypeExpr.subst_comp`](../lean/Shikaku/Surface/TypeExpr.lean) | [`Record.project_subst`](../lean/Shikaku/Surface/Project.lean) |
| Does a match cover each variant exactly once? | [`checkCoverage_iff`](../lean/Shikaku/Surface/Coverage.lean) | [`lowerCases`](../lean/Shikaku/Surface.lean) |
| Why can the VM evaluate both arms? | [`select_correct` and `select_padding`](../lean/Shikaku/Surface/Selector.lean) | [`CaveatExample.checked`](../lean/Shikaku/Caveat.lean) and [Rust inputs](../rust/tests/caveat.rs) |
| Why do two spellings give one program? | [Parser](../lean/Shikaku/Parser.lean) and [`Expr`](../lean/Shikaku/Core.lean) | [Scalar compiler](../lean/Shikaku/Frontend.lean) and [file comparisons](../lean/Check.lean) |
| Why is tick 40 too late? | [`validAt`](../lean/Shikaku/Time.lean) | [`Grant.decision_iff`](../lean/Shikaku/Grant.lean#L40) and [the command-line evaluator](../rust/examples/eval.rs) |
| How do expressions become instructions? | [`Emits`, `build`, and `emit`](../lean/Shikaku/Compiler.lean#L97) | [Byte encoding and execution](../lean/Shikaku/Wire.lean) |
| Does the compiler still generate the same instructions? | [Three lines of Lean](WITNESSES.md#can-a-checker-produce-a-compiler) | [Comparison with the previous emitter](../lean/Shikaku/ScalarReference.lean) |
| Can we discard a whole family of programs? | [Information loss](SUPEROPTIMIZATION.md#two-ways-to-stop-searching) and [Rust experiment](../tests/solvers/sat-window/src/bin/structure.rs) | [Current table generator](../tests/solvers/sat-window/src/bin/boolean.rs) and [minimum-length theorem](../lean/superoptimize/Boolean.lean) |
| Which equivalent expression costs less? | [Shikaku policies and instruction patterns](../superoptimize/) and [Lean proofs](../lean/superoptimize/) | [Rust attribute](../rust/superoptimize/) and [measurements](../tests/superoptimize/probes/) |
| Can the sum exceed a word? | [Quota comparison](../examples/quota.shk) | [`Quota.finite_decision`](../lean/Shikaku/Quota.lean) and [Rust comparison](../rust/tests/quota.rs) |
| Why does `15 + 1` fit a limit of 16 but `16 + 0` fail? | [Four-bit counters](../examples/narrow.shk) | [Width checks](../lean/Shikaku/Widths.lean) and [Rust tests](../rust/tests/narrow.rs) |
| Why can scalar validation run without inputs? | [`validation_iff`](../lean/Shikaku/Validation.lean#L210) | [`Program::validate`](../rust/src/lib.rs) and [VM tests](../rust/tests/vm.rs) |
| How many scalar inputs suffice? | [`requiredInputs`](../lean/Shikaku/Codegen.lean) | [`preparation_iff`](../lean/Shikaku/Preparation.lean) and [`Program::evaluate`](../rust/src/lib.rs) |
| Where is a scalar opcode implemented? | [`step` in Lean](../lean/Shikaku/Compiler.lean#L55) | [`step` in Rust](../rust/src/lib.rs) |
| How does a byte comparison reach the VM? | [Byte compiler](../lean/Shikaku/ByteCompile.lean) and [encoding](../lean/Shikaku/ByteWire.lean) | [Rust VM](../rust/src/bytes.rs) and [boundary tests](../rust/tests/byte_inputs.rs) |
| Does a byte program decide what its checked entry says? | [Instruction equality](../lean/Shikaku/ByteLower.lean) and [captured views](../lean/Shikaku/PatternKeys.lean) | [Named and core compiler proofs](../lean/Shikaku/ByteCorrect.lean) |
| When can the VM compare two views? | [Admission proof](../lean/Shikaku/ByteVM.lean) | [Comparison budget](ARITHMETIC.md#byte-lengths) and [checked sum](../lean/Shikaku/ByteCost.lean) |
| Can a new policy use the installed bindings? | [Interface descriptor](INTERFACE.md) | [Encoder](../lean/Shikaku/Interface.lean) and [test vector](../lean/CheckInterface.lean) |
| Can an instruction panic? | [Argument and scope](AUDIT.md#check-one-rust-instruction) | [Kani harnesses](../rust/src/proofs.rs) |
| Can I use this VM from C? | [C interface](../rust/FFI.md) and [header](../rust/include/shikaku.h) | [Grant example](../rust/examples/grant.c) and [Rust wrapper](../rust/src/ffi.rs) |
| Which clock goes into `word:4`? | [Checked interface](../lean/Shikaku/Surface/Plan.lean) and [Rust bindings](../lean/Shikaku/Bindings.lean) | [Typed inputs](../rust/tests/fixtures/status_bindings.rs) and [packing tests](../rust/tests/status_bindings.rs) |
| Who generates Rust from bytecode? | [`specialize`](../lean/Shikaku/Specialize.lean#L134) and [`render`](../lean/Shikaku/Rust.lean) | [Generated Rust](../rust/tests/fixtures/status.rs) and [Kani harness](../rust/tests/status.rs#L69) |
| How does Wasm receive the same facts? | [Input lengths](../lean/Shikaku/Codegen.lean) and [module generator](../lean/Shikaku/Wasm.lean) | [Calling convention](WASM.md#calling-convention) and [Wasmi comparison](../tests/wasm/src/main.rs) |
| Which fields may the policy see? | [`entry status`](../examples/status.shk) | [`Status.facts`](../lean/Shikaku/Status.lean#L62) and [the Rust host](../rust/examples/status.rs) |
| Can a retry reveal a private update? | [Independent reference](../lean/Shikaku/Reference.lean) | [`Status.history_noninterference`](../lean/Shikaku/Status.lean#L222) and [axiom audit](../lean/Audit.lean) |
| Can we trust a shorter comparison? | [Clause learning](../rust/shikaku-sat/src/cdcl.rs) and [LRAT output](../rust/shikaku-sat/src/proof.rs) | [Lean replay and VM theorem](../lean/CheckLRAT.lean) |

## The current language

- [Types](TYPES.md) follows a comparison from a field name to an opcode.
  Try changing a job ID to a window ID to see what the compiler catches.
- [Generics](GENERICS.md) shows how [one predicate](TYPES.md#parameterized-data-and-predicates)
  can check two leases even when their resource type disappears from the bytecode.
- [Constant parameters](GENERICS.md#constant-parameters) let a helper
  compare two [samples](../examples/counter.shk) of the same counter width.
- [Sum types and exhaustive matching](ENUMS.md) checks a first-party
  macaroon caveat and shows why valid padding cannot change the answer.
- [Arithmetic](ARITHMETIC.md) checks a quota without overflowing a word
  and traces the [range checks](ARITHMETIC.md#narrow-inputs) on narrow fields.
- [Destructuring binary data](BINARY.md) reads a count across two bytes,
  decodes an AArch64 instruction, and checks a pi32v2 rewrite. Try
  [checking a Rust MIDI decoder](BINARY.md#does-this-message-start-a-note)
  against a predicate on every Note On message.
- [Grammar](GRAMMAR.md) specifies Shikaku v0.2 source (`.shk`), bytecode
  (`.shkc`), and execution limits.
- [Design](DESIGN.md) maps the ShellGuard inputs to slots and identifies
  the theorem, test, or caller obligation behind each claim.
- [Audit](AUDIT.md) shows how to inspect the Lean statements, replay
  the proofs, and check them with a second implementation.

## Background and proposals

Start with the [RFC index](../rfcs/README.md) for language design
decisions, including [unsigned integer widths](../rfcs/0001-unsigned-integers.md).
The [grammar](GRAMMAR.md) describes what the compiler accepts today.

[RFC 0002](../rfcs/0002-byte-inputs.md) specifies how to check the
lengths of borrowed arrays and slices before running a policy. The
[Lean model](../lean/Shikaku/Bytes.lean) covers byte values and their
contracts. The [window example](ARITHMETIC.md#byte-lengths) reuses
the quota rule to check a range against the actual length of an input.
The compiler preserves even unread [contracts](GRAMMAR.md#byte-contracts)
in marker `02` programs. The [Rust VM](../rust/README.md#borrowed-byte-inputs)
supports those programs. Generated Rust, Wasm, and C require scalar
programs.

[RFC 0003](../rfcs/0003-rule-derived-emission.md) shows why two
translations of the same expression can need different amounts of
stack space. The compiler now constructs scalar instructions from
rules that determine the exact order of execution.

[Influences](INFLUENCES.md) starts with Martín Abadi on whose word
a service should accept, and for what purpose.

The following proposals explore extensions to the language:

- [Shared data declarations](GENERICS.md) could let Proofbuf and Shikaku
  use the same types while keeping wire tags independent of VM slots.
- [Modes](MODES.md) works through two ways to run one credential rule:
  checking a macaroon and issuing one.

For maintenance, see the [build and test commands](../AGENTS.md#checks)
and the [Rust release process](RELEASING.md).
