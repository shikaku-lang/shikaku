# Design

Shikaku separates evaluating a policy from acting on its answer. The
compiler turns a rule into a bounded sequence of instructions. The
virtual machine (VM) runs them on facts supplied by the host.

## Who chooses the rule?

The host decides which policy has authority over each operation. In
the [status example](../examples/status.shk), the host chooses a local
policy and binds facts from an authenticated exchange. The VM answers
whether the reader qualifies. Only the host can send the reply. A
future credential could supply a predicate that further restricts
the local decision.

To try the design from Rust, [run one program three ways](THREE-WAYS.md).
To follow the argument behind it, [read the compiler proof](LEAN.md#how-does-that-fact-reach-the-bytes).

## Scope

A program is a pure predicate over finite tables of flags, words, IDs,
and optionally borrowed byte views. A successful call returns a Boolean.
The expression tree has no recursive definitions, quantifiers, dynamic
evaluation, or loops. Its size bounds the number of instructions. Byte
equality also needs a [bound on content comparisons](ARITHMETIC.md#byte-lengths).

**Every Shikaku program is a predicate. Every non-Boolean output is a witness.**
A future compiler could derive a procedure that fills in one of the
inputs. The completed inputs must pass the original Boolean check.
[Finding a witness](WITNESSES.md) may cost much more than checking it.
Only the check runs in the v0.2 VM.

The compiler is a Lean library plus a file driver. The Rust
crate is an independently written `no_std` interpreter. A contiguous
32-element stack needs neither persistent nodes nor reference counts.
With no closures or parallel branches there is nothing to share. The
implementation uses local mutation for scratch space; programs see only
immutable values.

This version has no credential format, cryptographic extensions, secret
handling, issuer synthesis, effects system, or untrusted child evaluation.
No opcode can ask the host for more facts. In particular, do not put
secrets into a table exposed to a policy that can choose its own indices.

## From an expression to bytes

For a worked example of the source and core types in the first step,
see the [type system guide](TYPES.md).

The [named frontend](../lean/Shikaku/Surface.lean) builds a [checked
entry](../lean/Shikaku/Surface/Plan.lean) with the slot assignments,
mandatory byte contracts, and decision. The [core parser](../lean/Shikaku/Parser.lean)
takes explicit slots. For either syntax, [`compileProgram`](../lean/Shikaku/ByteFrontend.lean)
selects [marker `03`](#binary-patterns) for binary patterns. Other
programs with byte contracts use [marker `02`](#borrowed-byte-views),
even if no instruction loads a declared slot.

### Scalar programs

1. Without byte contracts, both syntaxes produce an `Expr .flag`.
   [Core](../lean/Shikaku/Core.lean) defines the meaning of that typed tree.
2. [Compiler](../lean/Shikaku/Compiler.lean) specifies instruction selection
   with `Emits`. [`build`](WITNESSES.md#can-a-checker-produce-a-compiler)
   constructs a list and a proof. `emit` takes just the list. Each node
   prepends one instruction to its continuation, visiting the right child
   first so that the left child runs first. Scalar fragments inside
   [byte programs](../lean/Shikaku/ByteCompile.lean) use the same function.
3. [Wire](../lean/Shikaku/Wire.lean) limits stack depth and cost, then writes a
   four-byte header ending in `01` and an opcode and operand for each
   instruction. A wide literal also carries eight little-endian bytes.
   Wire defines a decoder and a separate execution function for proofs.
4. [Rust](../rust/src/lib.rs) validates the borrowed bytes before constructing
   a `Program`. It runs the same instructions on representative values
   to check stack shape and types. This works because all v0.2 operations
   are total on their declared types, have fixed stack effects, and never
   change which instruction executes next. Evaluation checks the budget
   and table lengths before reading any slots. Data-dependent control flow or
   a partial opcode would require revisiting this argument.

The [validator proof](../lean/Shikaku/Validation.lean) makes this argument precise.
Replace each value on the operand stack with a fixed representative of
the same type. For each opcode, `step_erase` proves that changing the facts
preserves the types and order of the output stack, or fails on both sides.
`run_erase` extends this to every instruction stream, including streams
that were never produced by the compiler. For N instructions including
W wide literals the file occupies `4 + 2*N + 8*W` bytes. The decoder
counts instructions directly: each literal costs one, regardless of width.
`decoded_size` proves the file lies between `4 + 2*N` and `4 + 10*N`
bytes, so a host can cap reads at 10,244 bytes before decoding. An
18-byte file might contain seven short instructions or three instructions
including one wide literal. Only decoding can decide if a budget of three
suffices.

Rust records the peak depth and minimum table lengths during validation.
Every lookup of slot i needs at least i + 1 elements. Take the maximum
within each table, or zero if the program has no such loads. These lengths
tell a host how much input is needed, not what it means. Validation never
reads host inputs.

[Preparation](../lean/Shikaku/Preparation.lean) models a failed lookup
on finite tables. The same [length calculation](../lean/Shikaku/Codegen.lean)
used by both code generators covers every load exactly when all three
length checks pass. `executeFinite_eq` proves that checking these lengths
up front preserves the result of checking individual loads as they
execute. The Rust VM independently computes its own requirements.

The compiler proof has a different job. `emit_correct` applies to any
stack and continuation. In `(lt word:0 word:1)`, first the left subtree
pushes a word without disturbing older values. The right subtree must
preserve that word as well. The comparison pops the right value first
and leaves one Boolean.

`Emits.sound` proves this by induction on the derivation. Each child
gets the stack left by its predecessor. `Emits.unique` establishes that
the same tree and continuation cannot produce two different lists. Both
proofs are independent of the [previous emitter](../lean/Shikaku/ScalarReference.lean),
which only the comparison needs.

The model uses natural numbers for unsigned words. The Rust embedding is
exact for input values 0 through 2^64 - 1. No opcode creates a new word
by arithmetic. For a window, [`validAt_iff`](../lean/Shikaku/Time.lean)
proves the mathematical upper endpoint test equivalent to subtracting
the start after checking the lower bound. At `now = 2^64 - 1`,
`start = now - 1`, and `width = 3`, the age is 1 and the result is true.
Wrapping the endpoint would deny it.
`validAt64_eq` proves the corresponding `UInt64` guard and subtraction
agree with the natural-number check. This establishes the arithmetic
for a machine word independently of Rust code generation.

### Borrowed byte views

The [fingerprint policy](../examples/fingerprint.shk) declares an exact
32-byte view and a candidate of at most 64 bytes. The [compiler](../lean/Shikaku/ByteCompile.lean)
emits two loads (opcode 16) and equality (18). The [upload window](../examples/upload-window.shk)
uses a load and length (17) to put the actual number of bytes on the
stack. An ordinary sum comparison then checks the requested endpoint.

The [encoder](../lean/Shikaku/ByteWire.lean) puts the [contract table](GRAMMAR.md#byte-contracts)
ahead of the instructions. A validator can reject a load from a gap,
require a view even for an unused slot, and compute the comparison
budget from the program alone. For the fingerprint, equal lengths
can require at most `min(32, 64) = 32` byte pairs. Unequal lengths
require none. Reserve 32 pairs before seeing any views.

The [Lean VM](../lean/Shikaku/ByteVM.lean) groups a load followed by
length into one operation producing a word. Two loads followed by
equality produce a flag. Every instruction leaves a result.
An intervening scalar result would permanently cover the waiting view
because no operation combines a view and a scalar. Lean counts the
instructions before grouping and includes the temporary second view
in the peak depth.

The [Rust VM](../rust/src/bytes.rs) instead pushes slot indices on the
shared stack. It borrows the contract rows during validation and the
host's views during evaluation.

Both check budgets, table coverage, and then each declared length.
For a candidate of 65 bytes there is no decision, even under negation.
For 33 bytes the comparison returns false. The [compiler proof](AUDIT.md)
preserves this distinction for every checked plan that compiles.
General equivalence with the Rust interpreter remains open.

### Binary patterns

In the [frame](../examples/frame.shk), a count straddles two bytes.
Length and whole-view equality alone cannot distinguish two records
of the same length using just that input. The [named frontend](../lean/Shikaku/Surface.lean)
collects a split for each binding in every expanded helper. The
[core frontend](../lean/Shikaku/CorePattern.lean) gives each split a
lexical scope. Both retain every split outside the Boolean decision,
so negating the result can never negate a failed literal check.

A direct offset from the host slot suffices for a single prefix.
Nesting also requires the end of the enclosing view. In `01 20 FF`,
a second byte is available in the host slot but lies outside the
record. Keeping the record on the operand stack would preserve its
bounds, but the same view can be read in several later requirements.
That would need extra stack operations or repeated extraction.

Instead, [marker `03`](GRAMMAR.md#split-encoding) keeps the current
view in a local table and reuses the existing decision instructions.
The two fixed tables hold up to 32 words and 32 views. They share
the corresponding eight-bit address spaces with host inputs. A full
address space therefore precludes a new local of that kind. The
32-entry operand stack is available in full to the decision. The
[Rust interpreter](../rust/src/patterns.rs) retains only descriptors
and extracted words. The [Lean evaluator](../lean/Shikaku/PatternVM.lean)
models their contents with lists. See the [cost comparison](BINARY.md#run-the-examples).

## Named requirements

The [surface parser](../lean/Shikaku/Surface/Parser.lean) collects declarations
before resolving references. The entry block fixes the host layout.
For example, the call `matches(grant, request, facts)` binds its second
parameter `q` to `request`. The field `q.job` therefore reads `id:0`.
Its declared type is `JobId`, so it can be compared to `g.job` but not
to `g.window`, even though both occupy 16 bytes. Only the table and slot
survive assembly. A host must still review the binding of each field.

In [the lease policy](../examples/lease.shk), both arguments must
match `Lease<T>` even though the resource fields disappear. The
[schema checker](../lean/Shikaku/Surface/Schema.lean) checks the
declaration graph and visits each predicate in its own scope. It
matches whole argument types, holding the caller's variables fixed.
Every field used as an operand must have a known type in that scope.
Check nominal identities, widths, and literal ranges in this scope.
Then walk the entry's concrete records one field at a time. Only the
scalar fields, byte fields, and enum selectors need slots. Lowering
checks VM sorts and arm binders against this layout.

The [counter policy](../examples/counter.shk) passes a natural
constant through both a record and a predicate. At the entry,
`Sample<8>` fixes the field type to `uint<8>`. The word table does
not change. The compiler records the slot and its bound so that
even a field ignored by every predicate still gets one check.

Two independent compiler budgets bound the work that can disappear
before assembly. Each starts at 65,536 units, the same numerical limit
as the source byte count. These are policy limits, not time estimates:

- **Type expansion.** During body checking and entry traversal, charge
  one unit per field projection plus one per node in the resulting type.
  Count repeated arguments each time they occur. At each source call,
  charge the total node count of the actual argument types. The
  [size and depth calculations](../lean/Shikaku/Surface/TypeExpr.lean)
  run before substitution. A field path has at most 32 projections,
  and a type tree has at most 32 levels, including the root. Count
  each constant argument once. An unsigned scalar's only argument
  is its width, so both `u64` and `uint<64>` occupy one leaf.
- **Call expansion.** Charge one unit per expanded call and one more
  per value argument of a generic callee, before allocating its scope.
  Calling a generic helper with 128 arguments 512 times costs at least
  66,048 units even if each invocation emits only one load. A policy
  with only ordinary calls and at most 1,024 leaves costs at most
  32 x 1,024 units because a path visits at most 32 predicates.

Calls expand in a fresh parameter scope. A call path cannot repeat a
predicate, but two sibling calls can reuse the same declaration. Even an
acyclic graph can double in size at each level. Before visiting children,
the frontend charges one instruction for each conjunction and negation.
It also charges at least one load per leaf. This lower bound stops
oversized expansions early. The existing assembler checks the exact
count and stack depth, including the second load of `facts.unix` in the
chained certificate comparison.

The [quota condition](ARITHMETIC.md) reserves four instructions:
three word loads and a sum comparison. The parser normalizes either
operand order. When the result needs negation it reserves one more
instruction. The arithmetic never produces a word result.

The [upload policy](../examples/upload.shk) needs two different kinds
of word tests. Its 4,096-byte limit is part of the policy. With only
byte literals, two constants can sum to at most 510. Given just a size,
comparisons, windows, and sums cannot distinguish 4,096 from 4,097:
comparing the size with constants gives the same answer, and using it
on both sides cancels it. A wide literal avoids a host-supplied limit.

An arbitrary request mask presents a different problem. Checking a
single flag per permission would take 128 flags to represent two
64-bit sets. Instead, the host passes two words. Their intersection
equals the request exactly when every requested bit is granted. A
nonempty intersection with the prohibited set rejects the request.
Both tests return flags, so the VM needs no new kind of stack value.

Each predicate contributes one subtree. With right-associated conjunctions,
the three calls in `status` produce `eligible AND (matches AND valid)`.
Flattening nested predicates would preserve the answer on total facts
but change the positions of the AND instructions. The existing wire
format and bytecode compiler need no new instructions.

In [the caveat policy](../examples/caveat.shk), `entry` assigns a flag
to the choice and a word to the deadline. [`lowerCases`](../lean/Shikaku/Surface.lean)
checks the original arms for duplicates and omissions, then visits them
in selector order. It exposes the word only while checking the
`ExpiresAt` arm. Each arm contributes a Boolean expression guarded by
its selector test. [The enum guide](ENUMS.md) shows why the VM can
combine these expressions with OR, and why word selectors need a
separate range check outside any negation.

The [width checks](../lean/Shikaku/Widths.lean) follow these selector
checks. For each narrow word slot in ascending order, conjoin the
accumulated Boolean on the left with the new bound on the right.
This keeps the old answer live across only a load, a literal, and
an unsigned comparison. Each conjunction returns to depth one.
With `g > 0` checks, the [extra cost](ARITHMETIC.md#narrow-inputs)
is `4 * g` instructions and the peak is `max(previous_peak, 3)`.
With no narrow slots, there is no change to the emitted program.
The VM validates this code normally. It needs no width annotations
or trust in compiler-supplied resource estimates.

## Specializing a fixed program

Specialization, Rust bindings, and Wasm currently require scalar
programs. They reject byte contracts even when the body reads no views.

From `lean/`, after `lake build`:

```sh
lake env lean --run Main.lean compile ../examples/status.shk ../status.shkc
lake env lean --run Main.lean specialize ../status.shkc .lake/status.rs
cmp .lake/status.rs ../rust/tests/fixtures/status.rs
```

The [generated Rust](../rust/tests/fixtures/status.rs) takes two flags,
nine words, and four identifiers. It computes the decision directly.
This lets a Rust proof use the predicate repeatedly without unrolling
the interpreter at every call.

[Specialize.lean](../lean/Shikaku/Specialize.lean) partially evaluates
the VM. The instructions and budget are known, but the facts are not.
For example, `word:4 word:5 lt` pushes two expressions and replaces them
with the expression for `words[4] < words[5]`. Evaluating the resulting
stack gives the same values as taking the corresponding VM steps.
The proof includes underflow, type mismatches, and invalid final stacks.

The command uses the full v0.2 budget of 1,024 instructions. It rejects
invalid programs before writing output. [Rust.lean](../lean/Shikaku/Rust.lean)
prints the remaining expression as a sequence of local bindings. Each
array has length one past its largest index, or zero if unused. A caller
must supply these complete tables and allow the full cost of the program.
Use the VM when missing facts or an insufficient budget must be reported
at runtime.

Lean proves the transformation to a typed expression. The Rust printer
is outside that proof. [Check the actual Rust](AUDIT.md#check-the-generated-rust)
against the interpreter for the fixed status program with Kani.
For the quota, [Aeneas](../tests/aeneas/README.md) lets us compare both
the packed function and the [named Rust method](../rust/tests/fixtures/quota_aot.rs)
with the Lean bytecode semantics for every input. We also check the two
named methods used by `superoptimize` this way.

The [WebAssembly backend](WASM.md) uses the same typed expression.
It already has the properties we need in an intermediate representation:
calls have been expanded, operand types are known, and input references
are slots. [Codegen.lean](../lean/Shikaku/Codegen.lean) computes the
required table lengths for both backends. Rust names temporary
values; Wasm uses the operand stack. A second common instruction language
would add a translation to prove without simplifying either task.
For a generator outside this repository, the proposed
[interchange format](BACKENDS.md#where-to-split-the-repositories) is
the bytecode itself.

## ShellGuard bindings

The independent [reference](../lean/Shikaku/Reference.lean) models a restricted
reader for one claimed job, after authentication. The [typed policy and
proofs](../lean/Shikaku/Status.lean) implement its `allowed` predicate. Slot
assignments are a host contract, not metadata in the bytecode.

The [named frontend](../lean/Shikaku/Surface.lean) retains a checked
[interface](../lean/Shikaku/Surface/Plan.lean) before erasing names.
The [Rust emitter](../lean/Shikaku/Bindings.lean) uses the slot map
that resolved the body, including fields the body never reads. It
assembles the program and specializes those bytes in the same call.
See [typed bindings](THREE-WAYS.md#generate-typed-rust-bindings).
For independently delivered policies, the [experimental descriptor](INTERFACE.md)
also covers byte inputs. It records the nominal interface separately
from the program. The host computes its digest and must authenticate
the pairing with the exact code before installing an update.

| Slots in order | Meaning |
| --- | --- |
| `flag:0`, `flag:1` | Exchange still bound, revoked |
| `word:0`, `word:1`, `word:2` | Granted reader, owner, requesting subject |
| `word:3`, `word:4`, `word:5` | Certificate start, current Unix time, certificate end (seconds) |
| `word:6`, `word:7`, `word:8` | Claim time, grant lifetime, current elapsed time (ticks) |
| `id:0`, `id:1` | Requested job, granted job |
| `id:2`, `id:3` | Sampled window, granted window |

For a sparse table, the largest load index plus one determines the
required length. For example, loading only `word:1` requires two words.
The packer fills a gap at `word:0` with zero only after checking that
every load has a binding. `Interface.run_eq` proves that changing the
values at unbound positions preserves the Lean run under this condition.
It assumes agreement at every bound slot. A wrong assignment to
`word:1` violates that assumption.

The grant, request, and table meanings stay fixed across retries. Only
samples change. The host caches a summary at admission. Each delivery
rechecks authorization and may disclose only that summary. A failed
admission cannot be repaired by a later successful check. A retry after
the command deadline can still return the earlier Pending summary if
authorization remains live.

The command plan, ready token, and arguments never enter the policy.
The reference host distinguishes phases through a public summary.
`Status.history_noninterference` permits different private uploads between
queries. It fixes the public deadline, grant, and ordered public exchanges,
including their clock samples. It compares the encoded replies before
transport encryption, not timing, traffic patterns outside the model, or
OS behavior. The reference includes a separate owner transition and a
positive dispatch example. The Rust demo makes no real dispatch.

## Which parts are checked?

| Claim | Evidence |
| --- | --- |
| Every assembled scalar policy executes with its source value on total inputs and sufficient budget | `bytecode_correct` in Lean |
| The rules determine the scalar instructions and the migration preserves them exactly | [`emits_iff`](../lean/Shikaku/Compiler.lean) and [`build_eq`](../lean/Shikaku/ScalarReference.lean) in Lean |
| Successful `compileSource` output validates and runs like the parsed scalar tree | [`compileSource_correct`](../lean/Shikaku/Frontend.lean) in Lean |
| A typed block succeeds exactly when every requirement is true | `Surface.conjoin_iff` in Lean |
| Successful inference binds every parameter and reconstructs the full argument types | [`infer_determined` and `infer_sound`](../lean/Shikaku/Surface/Infer.lean) in Lean |
| Substitution composes, and specializing before or after projecting one well-scoped field agrees given correct arity | [`TypeExpr.subst_comp`](../lean/Shikaku/Surface/TypeExpr.lean) and [`Record.project_subst`](../lean/Shikaku/Surface/Project.lean) in Lean |
| The ten lease bytes compare deadlines for any resource type | [`Lease.checked`](../lean/Shikaku/Lease.lean) in Lean; [compiler](../lean/Check.lean) and [Rust](../rust/tests/lease.rs) checks against those bytes |
| Coverage accepts exactly permutations of the variant list | `Surface.checkCoverage_iff` in Lean |
| A valid selector chooses one typed body; inactive arm answers do not affect execution | `Surface.select_correct` and `Surface.select_padding` in Lean |
| A required out-of-range selector guard denies even a negated policy | `Surface.guardPolicy_rejects` in Lean |
| Given a layout, successful assembly, enough budget, and complete tables, width checks preserve the decision on in-range inputs and deny an out-of-range slot | [`Widths.erase_correct` and `Widths.entry_iff`](../lean/Shikaku/Widths.lean) in Lean |
| Width checks cost four instructions per narrow slot and need at most three live values after the body | [`Widths.protect_length` and `Widths.protect_stack`](../lean/Shikaku/Widths.lean) in Lean |
| The 24 caveat bytes implement the case distinction with any padding | `CaveatExample.checked` in Lean; [compiler](../lean/Check.lean) and [Rust](../rust/tests/caveat.rs) checks against those bytes |
| Scalar bytecode succeeds exactly when valid and within budget, for total facts | `validation_iff` in Lean |
| For decoded scalar programs, finite tables add precisely the three length checks | [`requirements_iff`, `executeFinite_eq`, and `preparation_iff`](../lean/Shikaku/Preparation.lean) in Lean |
| Decoding an encoded contract table recovers its rows and leaves the following bytes intact | [`rows_roundtrip`](../lean/Shikaku/ByteWire.lean) in Lean, given the row count |
| Successful marker `02` assembly passes independent validation | [`Bytes.assemble_valid`](../lean/Shikaku/ByteFrontend.lean) in Lean |
| Resolving grouped byte instructions recovers the scalar compilation of the specialized plan, including the entry guards | [`Bytes.emitPlan_correct` and `Bytes.lower_correct`](../lean/Shikaku/ByteLower.lean) in Lean |
| After the validated budget and scalar coverage checks, both byte formats agree with the checked source on every call, including errors | [`compileProgram_named_bytes` and `compileProgram_core_bytes`](../lean/Shikaku/ByteCorrect.lean) in Lean, given successful checking and compilation |
| Validated marker `02` programs have a fixed peak and return a decision exactly when budgets, coverage, and lengths suffice | [`Validated.terminates` and `Validated.admission_iff`](../lean/Shikaku/ByteVM.lean) in Lean |
| Every decision obeys the decoded instruction count and logical byte pair reservation | [`Validated.accounting`](../lean/Shikaku/ByteVM.lean) in Lean |
| Successful marker `03` compilation preserves checked splits, field values, and the separately validated decision stream | [`Pattern.compile_named` and `Pattern.compile_core`](../lean/Shikaku/PatternProof.lean) in Lean |
| A mismatch after admission prevents a decision, and every decision obeys all three budgets | [`Pattern.assemble_mismatch_iff` and `Pattern.Validated.accounting`](../lean/Shikaku/PatternVM.lean) in Lean |
| Automatic format selection reproduces every successful scalar compilation byte for byte | [`compileProgram_scalar`](../lean/Shikaku/ByteFrontend.lean) in Lean |
| Fingerprint and upload window have the expected bytes, costs, and boundary decisions | [Lean cases](../lean/CheckBytes.lean) and [Rust cases](../rust/tests/byte_inputs.rs) |
| Changing an unread lease ID type or swapping the status clocks changes the interface descriptor | [Encoding examples and vector](../lean/CheckInterface.lean) |
| The quota bytes compare the mathematical sum for every triple of machine words | [`Quota.finite_decision`](../lean/Shikaku/Quota.lean) in Lean; [Kani comparison](AUDIT.md#check-the-generated-rust) for the fixed Rust program |
| The 36 narrow quota bytes enforce the range checks as well as the sum bound | [`Widths.quota_decision`](../lean/Shikaku/Widths.lean) in Lean; [compiler](../lean/Check.lean) and [Rust](../rust/tests/narrow.rs) comparisons |
| Specializing any byte stream preserves the scalar Lean VM result, including rejection | `specialize_correct` in Lean |
| Unbound slots cannot influence a scalar run when every load has a binding | [`Surface.Interface.run_eq`](../lean/Shikaku/Surface/Plan.lean) in Lean |
| Packing the independent status field assignment recovers every table and the typed method agrees with the raw function | [Kani harness](../rust/tests/status_bindings.rs) and [clock swap compile failure](../rust/tests/ui/status_clocks.rs) |
| Specializing the status bytes recovers the typed policy and agrees with the reference | `Status.specialized` and `Status.specialized_iff` |
| The 12-byte grant predicate accepts precisely the original interval | `Grant.decision_iff` |
| The status policy emits the specified 72 bytes and costs 34 instructions | `Status.assembled` and `Status.cost` |
| Those bytes implement the independent relation for every grant, query, and sample | `Status.check_exact` and `Status.decision_iff` |
| The modeled host preserves reader-visible behavior across private updates | `Status.refines` and `Status.history_noninterference` |
| The named and core status files produce the same 72 bytes | [Check.lean](../lean/Check.lean) compares both outputs with the pinned program and the CLI file |
| Rust interprets the example like the specification | 17 shared cases, plus separate VM and boundary tests |
| One scalar Rust VM step preserves the stack bound and neither stepping nor finishing panics in the model | [Kani harnesses](../rust/src/proofs.rs) and [scope of the induction](AUDIT.md#check-one-rust-instruction) |
| Byte steps respect stack bounds, a pair charge agrees with a widened sum, and equality compares whole views up to two bytes | [Kani harnesses](../rust/src/bytes/proofs.rs) with separate stack, two-row, and short-view models |
| Wasm's word operations agree with windows, exact sums, and bit tests | [`Wasm.within_eq`, `Wasm.sumCmp_eq`, and `Wasm.bits_eq`](../lean/Shikaku/Wasm.lean) for machine words; [execution tests](WASM.md#check-the-binaries) cover actual modules |
| The generated Rust predicate agrees with the Rust VM on every input to the fixed status program | [Kani harness](../rust/tests/status.rs) and [instructions](AUDIT.md#check-the-generated-rust) |
| The Rust interpreter agrees with a Rust transcription of `ShellGuard.allowed` for every input to the fixed status program | [Kani proof](https://github.com/iqlusioninc/shellguard/blob/6c7b69652bac34a7cadebbb02bb93c0b8bb111e35a64693c6b98aadfbccf7367/shellguard-server/src/login/proofs/shikaku.rs#L30) in [ShellGuard](../README.md#model-checking-rust-with-kani) |
| Host authentication, clocks, correct slot assignment, and enforcement | Caller obligations |

## Next proof

Prove a one-instruction simulation for the scalar Rust interpreter.
Relate the initialized prefix of its stack array, in reverse order,
to the Lean list. Relate Rust's validation counters and checked reads
to the finite tables in `Preparation.lean`. For byte inputs, relate
the two or three Rust steps for each byte operation to a single
group in `ByteVM.lean`, including its peak and comparison charge.
Then lift the result to a whole validated byte slice by induction
on the number of instructions left.
This requires semantics for the actual Rust implementation, including
its validator and limits. A second handwritten Lean VM would still leave
that translation to trust.

After that, a native primitive needs a typed signature, deterministic
semantics, and an execution cost. A proposed issuer needs its own theorem:
successful issuance implies acceptance under the specified facts and key
relationship. The [mode design sketch](MODES.md) works through the
proof obligations for a macaroon with first-party caveats. Compiler
correctness for this Boolean fragment does not establish that result.
