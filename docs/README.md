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

These guides describe proposals, not implemented features.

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
| Why do two spellings give one program? | [`parse`](../lean/Shikaku/Parser.lean#L166) and [`Expr`](../lean/Shikaku/Core.lean) | [`compileSource`](../lean/Shikaku/Frontend.lean#L28) and [file comparisons](../lean/Check.lean) |
| Why is tick 40 too late? | [`validAt`](../lean/Shikaku/Time.lean) | [`Grant.decision_iff`](../lean/Shikaku/Grant.lean#L36) and [the command-line evaluator](../rust/examples/eval.rs) |
| How do expressions become instructions? | [`emit`](../lean/Shikaku/Compiler.lean#L92) | [Byte encoding and execution](../lean/Shikaku/Wire.lean) |
| Can the sum exceed a word? | [Quota comparison](../examples/quota.shk) | [`Quota.finite_decision`](../lean/Shikaku/Quota.lean) and [Rust comparison](../rust/tests/quota.rs) |
| Why does `15 + 1` fit a limit of 16 but `16 + 0` fail? | [Four-bit counters](../examples/narrow.shk) | [Width checks](../lean/Shikaku/Widths.lean) and [Rust tests](../rust/tests/narrow.rs) |
| Why can validation run without inputs? | [`validation_iff`](../lean/Shikaku/Validation.lean#L210) | [`Program::validate`](../rust/src/lib.rs#L152) and [VM tests](../rust/tests/vm.rs) |
| How many inputs suffice? | [`requiredInputs`](../lean/Shikaku/Codegen.lean) | [`preparation_iff`](../lean/Shikaku/Preparation.lean) and [`Program::evaluate`](../rust/src/lib.rs#L213) |
| Where is an opcode implemented? | [`step` in Lean](../lean/Shikaku/Compiler.lean#L52) | [`step` in Rust](../rust/src/lib.rs#L414) |
| Can an instruction panic? | [Argument and scope](AUDIT.md#check-one-rust-instruction) | [Kani harnesses](../rust/src/proofs.rs) |
| Can I use this VM from C? | [C interface](../rust/FFI.md) and [header](../rust/include/shikaku.h) | [Grant example](../rust/examples/grant.c) and [Rust wrapper](../rust/src/ffi.rs) |
| Who generates Rust? | [`specialize`](../lean/Shikaku/Specialize.lean#L134) and [`render`](../lean/Shikaku/Rust.lean#L100) | [Generated Rust](../rust/tests/fixtures/status.rs) and [Kani harness](../rust/tests/status.rs#L69) |
| How does Wasm receive the same facts? | [Input lengths](../lean/Shikaku/Codegen.lean) and [module generator](../lean/Shikaku/Wasm.lean) | [Calling convention](WASM.md#calling-convention) and [Wasmi comparison](../tests/wasm/src/main.rs) |
| Which fields may the policy see? | [`entry status`](../examples/status.shk) | [`Status.facts`](../lean/Shikaku/Status.lean#L62) and [the Rust host](../rust/examples/status.rs) |
| Can a retry reveal a private update? | [Independent reference](../lean/Shikaku/Reference.lean) | [`Status.history_noninterference`](../lean/Shikaku/Status.lean#L222) and [axiom audit](../lean/Audit.lean) |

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
The [named frontend](GRAMMAR.md#named-policies) checks byte inputs.
[Checked entries](../lean/Shikaku/Surface/Plan.lean) retain all byte
contracts separately from the predicate. Bytecode and VM support
remain open.

[Influences](INFLUENCES.md) starts with Martín Abadi on whose word
a service should accept, and for what purpose.

The following proposals explore extensions to the language:

- [Shared data declarations](GENERICS.md) could let Proofbuf and Shikaku
  use the same types while keeping wire tags independent of VM slots.
- [Modes](MODES.md) works through two ways to run one credential rule:
  checking a macaroon and issuing one.

For maintenance, see the [build and test commands](../AGENTS.md#checks)
and the [Rust release process](RELEASING.md).
