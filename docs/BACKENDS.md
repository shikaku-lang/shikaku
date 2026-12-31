# Future work: one policy, several language backends

A *backend* turns a compiled policy into something a host can run.
It might interpret the bytecode directly or generate a function in
the host's language. Either way, feeding it the same policy and facts
should give the same decision as the Shikaku VM.

## Which backends exist today?

The [Lean compiler](DESIGN.md#specializing-a-fixed-program) specializes
scalar Shikaku v0.2 bytecode to a typed expression and generates
Rust or [WebAssembly](WASM.md). A language with a foreign function
interface can also call the Rust interpreter through the
[C ABI](../rust/FFI.md). The other targets, packages, and checkers
below are proposals.

## When are two job IDs equal?

A service receives a request and a grant in separate messages. The
job ID in each message occupies its own 16 bytes. Look at the second
requirement in [`matches`](../examples/status.shk). What should a new
backend do if the bytes agree?

```text
predicate matches(g: Grant, q: Request, t: Facts) {
    require q.subject == g.reader;
    require q.job == g.job;
    require t.window == g.window;
}
```

A Ruby service and a JavaScript worker should agree even if two equal
job IDs occupy different objects. A backend that compares object
identity would deny a request the VM accepts. How would we catch that
before deploying a new policy?

## Where to split the repositories

Keep **`.shkc` as the interchange format**. The typed expression is
useful inside Lean, but a Ruby gem should not have to understand Lean's
representation of dependent types or import a compiler. In the other
direction, adding support for a new Ruby version should not change the
Shikaku grammar, CI matrix, or Rust dependency tree.

| Owner | Responsibility |
| --- | --- |
| Shikaku | Specify the [wire format](GRAMMAR.md#bytecode), validation, budget, and reference semantics. Publish common test inputs and expected answers. |
| A downstream package such as `shikaku-ruby`, `shikaku-python`, or `shikaku-js` | Read the bytecode, implement or generate a local predicate, and test the actual runtime versions it supports. Keep any Lean model of that target beside it. |
| The service | Authenticate facts, bind them to slots, and enforce the answer at the operation being authorized. See [deploying a policy](DEPLOYMENT.md). |

[The entry bindings](../examples/status.shk) assign meanings to slots.
The bytecode deliberately erases the names. The package must also know
the approved input contract. Having two flags, nine words, and four
IDs is necessary for `status` but cannot tell us which word is the
owner. Pair the contract with the policy when distributing it.

## A backend is a second interpreter

A conventional stack interpreter pushes values. A generator can run
the same program at installation time, pushing *names for values that
will arrive later*. Here is the complete [grant](../examples/grant.shk)
after the four-byte header, with the top of the stack on the right:

| Bytes (hex) | Action | Pending expressions |
| --- | --- | --- |
| `02 00` | Load the start | `start` |
| `02 01` | Load the lifetime | `start, width` |
| `02 02` | Load the current tick | `start, width, now` |
| `0c 00` | Name the result of the interval test | `v0` |

The last instruction consumes three words and produces a flag. In a
target with exact integer addition, bind `v0` to the result of
`start <= now && now < start + width`. In a target with 64-bit
arithmetic, guard the subtraction as [Wasm does](WASM.md#from-a-typed-expression-to-bytes).
The independent [Lean theorem](../lean/Shikaku/Time.lean) explains why
both implement the same interval.

The [quota](../examples/quota.shk) also loads three words, but the
final pair is `0d 02`: compare `used + request <= limit`. The sum may
need 65 bits. [Generated Rust](../lean/Shikaku/Rust.lean) widens each
input before adding. [Wasm](WASM.md#from-a-typed-expression-to-bytes)
checks `used <= limit` and compares `request <= limit - used`. For
`0d 01` (strict ordering) and `0d 00` (equality), keep the same guard
and change only the comparison with the remaining allowance. A backend
must reject other selectors, even if it recognizes opcode `0d`.

This is [partial evaluation](INFLUENCES.md#specializing-an-interpreter).
It needs no request and no search. In a downstream compiler:

1. Validate the entire byte stream and budget. Track each stack entry's
   type and each table's largest referenced index. Reject malformed input
   before publishing any callable.
2. Emit flat local bindings with compiler-chosen names and bounded numeric
   indices. A legal chain of 1,023 negations should not become a thousand
   levels of nested host syntax. Keep names and request data out of source.
3. At invocation, validate the complete input shape and take an immutable
   snapshot. Only then use the target's Boolean operators. Shikaku reads
   both sides of a conjunction. A short-circuiting host could otherwise
   hide a missing fact behind a false first operand.

An implementation can instead build a plan from a closed set of local
operations and replace a callable when a policy changes. That gives
[hot updates](DEPLOYMENT.md#replace-a-policy-between-requests) without a
general-purpose source evaluator. A third option is to embed the Wasm
module where a suitable runtime already exists.

## Validate each translation

[`specialize_correct`](../lean/Shikaku/Specialize.lean) already gives
us a reference result for arbitrary bytes, budgets, and total input
tables. The question is how to connect a separately written generator
to that result. [Translation validation](https://cs.nyu.edu/home/people/in_memoriam/pnueli/transval-icalp98.html)
checks each output. [CompCert's register allocator](https://compcert.org/doc/html/compcert.backend.Allocation.html)
is a precedent for letting an unverified algorithm propose a result
that a verified validator can reject.

For a first checker, accept only the small language the generator needs:
typed input loads, literals, fixed operators, immutable local bindings
to earlier results, and a final Boolean return. Start by recognizing
one canonical template per opcode. Reject equivalent but unrecognized
optimizations until there is a proof rule for them.

- Independently specialize the original bytes in Lean. A failed
  specialization must never validate a target.
- Parse the **exact artifact to be installed**, consuming it completely.
  Check the function boundary, input order, literal widths, every
  operation, and the final return. Recover a typed tree or compare the
  bindings to it as they are read. A correct sidecar tree says nothing
  about an unchecked function next to it.
- Prove once that every accepted comparison preserves evaluation under
  the target fragment's semantics. Bind the result to those same bytes,
  target version, and input contract at installation.

For a fixed valid budget `n`, bytecode `p`, and target artifact `t`,
a proposed statement is:

```text
check(p, n, t) = accept  and  represents(hostInputs, facts)
    implies there exists a Boolean b such that
        runTarget(t, hostInputs) terminates normally with b
        and execute(facts, p, n) = some b
```

Here `represents` relates a complete snapshot of exact typed host values
to the Lean fact tables at the slots the policy reads. Specify the
target's resource assumptions too. Requiring termination rules out a
function that always throws. Restricting the grammar to pure operations
rules out a function that also logs a secret. Prove that the checker
accepts the intended templates as well: a checker that rejects every
translation would satisfy the implication vacuously.

Could the rules for checking a translation also construct one?
[Compilation as witness construction](WITNESSES.md#can-a-checker-produce-a-compiler)
starts with two operands and a comparison. A rule that fixes one exact
translation gives the builder no choice. To optimize, admit several
translations, prove each sound, and compare their costs.

### Which artifact should Lean read?

For a runtime-specific experiment, disassemble a function and model the
few instructions it uses. That moves the boundary past the source
compiler, at the cost of a tighter dependency on a VM version. For
example, in V8 a grant test can branch directly to a return when the
lower bound fails. A checker must cover both the branch and fallthrough,
even though Shikaku's bytecode has no branches.

| Runtime | Candidate artifact | Limit |
| --- | --- | --- |
| CRuby | [YARV instruction sequence](https://docs.ruby-lang.org/en/4.0/RubyVM/InstructionSequence.html) | Serialized sequences depend on the version and architecture. The binary loader does not verify them. |
| CPython | [Code objects in a module cache](https://docs.python.org/3/tutorial/modules.html#compiled-python-files) | A `.pyc` is a cache. [Bytecode](https://docs.python.org/3/library/dis.html) can change between versions. |
| V8 | [Ignition register bytecode](https://v8.dev/blog/sparkplug) | This is one engine's internal representation. Even [code cache compatibility](https://nodejs.org/api/v8.html#v8cacheddataversiontag) depends on the engine, flags, and CPU. |

For portable packages, start with a restricted source fragment.
Whichever layer we choose, name what is still trusted: extraction,
the correspondence between the model and real semantics, the runtime,
and any wrapper that constructs inputs. Do not accept host VM cache
files as policies.

### What could we reuse in Lean?

These are candidates for downstream experiments, not dependencies or
evidence that a deployed runtime has been verified.

- **JavaScript.** [lean262](https://github.com/formal-js/lean262)
  exposes parsed function bodies as data through
  `Ecma262.Runtime.IR`. Try reading the actual grant and proving its
  result with primitive BigInt inputs. Its authors describe the model
  as experimental and partially reviewed. As a cross-check, a model
  that treats JavaScript Number as mathematical integers, such as
  [LemmaScript's integer model](https://docs.lemmascript.org/model/),
  needs an extra bound on every intermediate value.
- **Python.** [PythonFragment](https://github.com/BioDisCo/language-semantics/tree/main/python-lean)
  can extract a named function using CPython's AST parser and interpret
  the resulting fragment in Lean. Start with integer comparisons and
  explicit Boolean inputs. The extraction is a separate trust boundary.
  [lean-py](https://github.com/conao3/lean-py) offers refinement
  obligations for a translated subset; its partial correctness result
  would need a termination argument.
- **Ruby.** [ruby-lean](https://github.com/sam-xif/ruby-lean)
  models a core language and tests its behavior against CRuby. Read
  [its trust statement](https://github.com/sam-xif/ruby-lean/blob/main/docs/proofs/trust.md)
  before choosing a fragment. A type soundness theorem does not prove
  the result of a grant test. Restrict operands and account for method
  dispatch, including the semantics of integer comparisons.
- **Across languages.** [Leanfran](https://github.com/conao3/lean-leanfran#what-is-proved-vs-what-is-trusted)
  separates Lean proofs from the translators, emitters, and runtimes
  it trusts. A small output checker could narrow that boundary for
  Shikaku's much smaller expression language.

## What would make a convincing first port?

Use the [shared status vectors](../rust/tests/fixtures/status.txt) and
the [Wasm driver's stress cases](../tests/wasm/src/main.rs) as the
start of a conformance suite. Run each case through both the local VM
and the generated function, comparing against the independent answer
where available. Exercise these disagreements deliberately:

- At `start = now = 2^53` and `width = 1`, the grant must pass. The
  mathematically exact endpoint is one tick later. JavaScript Number
  rounds it back to the start. Use [BigInt](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Guide/Data_structures)
  from the point of decoding; conversion after rounding is too late.
- At `used = limit = 2^64 - 1`, a request for zero bytes fits exactly.
  One more byte fails all three sum comparisons, including equality.
  Check the [quota triples](../rust/tests/fixtures/quota_cases.rs)
  against a wider sum, as in the [Wasm suite](WASM.md#check-the-binaries).
- Equal 16-byte IDs in distinct buffers must compare equal, and
  changing the last byte must break equality. JavaScript
  [strict equality](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Operators/Strict_equality)
  on two typed array objects compares their identities.
- Distinguish an absent input, an invalid program, and a normal denial.
  Test unknown opcodes, truncated pairs, an extra stack value, and one
  instruction less than the required budget.
- Change one slot, operand order, or comparison in the emitted artifact.
  The validator should reject the changed translation, even if that
  particular batch of tests happened to pass.

A later target could be a particular [BPF hook](https://docs.kernel.org/bpf/verifier.html).
First specify which facts are available there and what its return codes
mean. [Classic BPF](https://docs.kernel.org/networking/filter.html)
has a 32-bit accumulator, so comparisons of 64-bit words already need
a different lowering. Kernel acceptance of an eBPF program would not
establish equality with Shikaku. A [zkVM guest](PROVING.md) raises a
different question: can another party verify one result?
