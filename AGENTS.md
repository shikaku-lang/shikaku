# Working on Shikaku

Start with [the grant proof](lean/Shikaku/Time.lean), [design](docs/DESIGN.md),
[type system](docs/TYPES.md), and [Shikaku v0.2 grammar](docs/GRAMMAR.md).
Keep the policy language first-order, deterministic, and free of I/O.
The host owns trust decisions and effects.

## Design principles

- **[Write Shikaku specifications from first principles](docs/PHILOSOPHY.md#write-shikaku-specifications-from-first-principles).**
  Derive each `require` from the protocol, threat model, or an explicit
  policy decision. Avoid translating the Rust under review line by line.
  Where both outcomes are possible, give an allowed case and the
  smallest change that must cause denial. A proof of agreement can
  miss a mistake shared by the specification and the implementation.
- **[Prove binding preservation](#binding-preservation) at every boundary.**
  Show that the code we run checks the intended facts and that the
  host applies the answer to the operation we checked.
- **Every Shikaku program is a predicate. Every non-Boolean output is a witness.**
  For a proposed output, show how to supply it as an input to the same
  rule. Name the facts the host fixes and the fields the builder may
  choose. Prove that success satisfies the rule for that exact request.
  Keep construction outside the v0.2 VM. See
  [Future work on non-Boolean outputs](docs/WITNESSES.md) for the
  grant example, proof obligations, and [Lean survey](docs/WITNESSES.md#tools-to-try-in-lean).
- **Prefer language features that admit constructive solutions.** Can Lean
  derive a bounded procedure ahead of time that finds a witness for
  every feasible request? Show what the host fixes, what the procedure
  may choose, and how a second requirement affects those choices.
  Separate the costs of deriving the procedure, running it, and checking
  its answer. A feature can be useful for checking alone. Explain where
  construction stops and why. See the
  [feature design questions](docs/WITNESSES.md#evaluating-a-language-feature).
- **Separate finding a witness from choosing one.** For a claim of
  [least authority](docs/LEAST_AUTHORITY.md), fix the issuer's choices
  and the requests and future facts over which we compare grants.
  Show that every viable alternative permits every use the chosen
  grant permits. Try two incomparable roles. For an
  [optimizer](docs/WITNESSES.md#how-should-we-order-witnesses),
  state which behavior must be preserved and which costs may change.
  Try [changing only the comparison](docs/WITNESSES.md#can-the-ordering-be-a-predicate).
  Distinguish a tie, incomparable alternatives, and an empty viable set.
- **[Let search do the hard work](docs/PHILOSOPHY.md#let-search-do-the-hard-work).**
  Keep witnesses cheap to check. Make claims of optimality independently
  verifiable. Check the witness against the original predicate. State
  what counts as better and hold the inputs fixed. To rule out every
  strictly better answer, supply separate evidence. For example, have
  Lean derive the clauses for a better answer and check the
  [solver's refutation](docs/SAT.md) against them.
  An interrupted search leaves optimality open. Report the cost of
  checking the witness and the cost of checking optimality separately.
- **An implementation can be optional even when its correctness specification is mandatory.**
  Give the producer control only over the proposed witness. Fix the
  input contract, observable behavior, and resource limits independently.
  Prove correctness for every accepted proposal. Test an absent producer,
  a malformed answer, and a valid answer that exceeds the budget. Use a
  fallback only if it meets the same requirements. See the
  [scheduling proof](docs/EXTENSIONS.md#can-a-scheduler-change-the-answer).
- **Smart compiler, deliberately simple VM.** Lean can delegate search
  to an offline Rust solver. Emit only direct, statically bounded work
  for the Rust VM.
  Show the cost of the whole generated program as inputs grow. Hiding
  a quadratic search in one instruction or unrolling it into straight-line
  code defeats the goal. See the [possible VM boundary](docs/WITNESSES.md#could-the-vm-return-a-witness).
- [v0.2](docs/GRAMMAR.md#bytecode) is in development. Aim for a soft
  freeze of the core VM in the next release. Revisit a longer-term
  freeze after testing the formats across hosts.
  Before adding an opcode, show a policy that needs it and compare
  the best lowering to existing instructions. Account for validation,
  resource bounds, proofs, and backend support. Explore specialized
  operations through opt-in extensions. Reject unknown encodings.
- Keep the trusted core small. Prefer typed libraries and compiler checks
  over new VM operations. Define the semantics in Lean. Prove reusable
  rules for composing policies, and state the assumptions each host
  must meet. Keep evaluation bounded and inputs explicit.
- Design toward this guarantee: **Every admitted authorization program
  must terminate with a well-defined result, within a statically
  established resource bound.** For each new operation, give a total
  meaning on all admitted inputs, including inactive match arms. Show
  how the VM can check its budget, operand depth, and temporary storage
  before execution without trusting the compiler. Keep admission errors
  distinct from a policy returning false. See the
  [arithmetic guide](docs/ARITHMETIC.md).
- Design for one policy across [multiple hosts](docs/DEPLOYMENT.md).
  Specify each input's meaning, source, and units. Check that backends
  agree on the same policy and facts. Distinguish a denial from an
  evaluation error. Neither permits the requested action.
- Distinguish naming a resource from holding authority over it. Reserve
  "capability" for an unforgeable reference or handle whose possession
  authorizes specific operations on a particular object. Explain how the
  host protects and resolves it. Decoding a job ID proves no authority.
- For a contract or protocol step, specify the permitted effects and
  remaining authority separately for success, denial, and error.
  Identify who commits the state change and how they resolve races.
  In the [proposed launch protocol](README.md#where-were-headed), the
  host must consume the pending handoff without dispatch if the final
  check returns `false`, `MissingInput`, or `BudgetExceeded`.
- Prove that appending a restriction cannot turn denial into permission.
  Check confidentiality separately: even a veto can leak a bit. Give each
  untrusted predicate its own input allowance. Check that the host does
  not encode secrets in allowed fields. Compare observable replies
  across runs that differ only in private facts.
- Test claims over histories. Counting dispatches cannot tell whether
  a failed handoff was revived. Try restoring authorization after a
  failed final check and retrying the same operation.

## Binding preservation

In [status](examples/status.shk), both bounds on the certificate use
`facts.unix` at `word:4`. The grant uses `facts.elapsed` at `word:8`.
Swapping the clocks preserves the VM types, table lengths, and cost.
A proof for every possible word table leaves open which clock the host
put in each slot.

For each boundary a change touches, answer three questions.

1. **What does each use refer to?** Derive the mapping from the source
   and the host contract independently of the implementation under test.
   Follow a use back to its declaration and field path. Identify who
   supplies the fact, in which units, and from which snapshot.
   Track operand positions, repeated uses, and destinations. Equal
   spellings, types, or sample values can hide a swap.
2. **What must the translation preserve?** State how inputs and states
   on the two sides correspond. For every field the program reads, prove
   that `read(pack(facts), slot(field)) = encode(facts[field])`.
   Separately prove that for all related inputs the translated code
   returns normally with the specified outcome. Cover both decisions
   and specify rejection and errors. Justify changes to evaluation
   order, resource bounds, or observable behavior.
3. **Where does the proof stop?** Connect each theorem's conclusion to
   the next one's hypotheses for the same artifact and inputs. Name
   any unchecked step, who enforces it, and the test that exercises it.
   Distinguish a tested assumption from a proved implication.

Apply this obligation throughout Shikaku.

- **Source and VM.** Follow named arguments through substitution,
  `entry`, core operands, encoded loads, and VM reads. Check the host
  packer against that mapping. Preserve selector order and the declared
  input contract even when optimization removes a load.
- **Installation and extensions.** Check
  [each read](docs/INTERFACE.md#what-the-installer-must-check) against
  the host's permitted slots. A maximum index misses gaps. Keep capture
  destinations disjoint from every declared host slot of the same sort,
  even unused ones. Authorize the profile and budgets per installation.
  Enabling a Cargo feature must preserve core semantics and grant no
  additional authority.
  A missing fact or exhausted budget must remain an error under negation.
- **Generated code and proofs.** Check the actual module in its caller's
  scope. Bind primitive types and conversions to the intended library.
  Test a caller that shadows `u128` with `u64` and one that aliases its
  own crate as `core`. For macros, verify which declaration each use
  resolves to or reject the rewrite.
  With Aeneas, extract the production entry points, check normal return,
  and audit the axioms and external definitions each theorem depends on.
- **Host effects.** Bind the decision to the request, resource, and
  [policy revision](docs/DEPLOYMENT.md#replace-a-policy-between-requests)
  through commit and retry. Test an update between admission and
  delivery. If two revisions split the checks differently, a mixed
  execution can check one condition twice and omit another.
  Recheck all applicable conditions, restart, or prove the mixed history
  permits only intended effects. Check the revision and commit the
  effect atomically.

Add a positive control and a test that changes just one binding. For
example, rename a local consistently, then redirect one use to a
different local of the same type. Test distinct bindings with identical
spelling in Rust macros. Choose values that expose the difference.
Check the mapping directly even when a swap leaves the result unchanged,
as with the two addends in [quota](examples/quota.shk).

## Boundaries

- Keep the semantics, bytecode compiler, and proofs in `lean/`. Match the
  case of `Shikaku.*` imports in `lean/Shikaku/`. Import new modules from
  `lean/Shikaku.lean` directly or transitively so the axiom audit sees them.
  Use the pinned toolchain and standard library.
- Keep the Rust interpreter in `rust/`. Preserve Rust 1.85, `no_std`, and
  the fixed stack. Keep the library allocation-free and dependency-free.
  Forbid unsafe code without `ffi`. With it, deny unsafe code except in
  [the C interface](rust/src/ffi.rs). Keep `std` independent of `ffi`.
  Keep file handling and argument parsing in the host examples.
- Keep [shikaku-sat](rust/shikaku-sat/) a separately publishable
  workspace member. It may use `alloc`. Keep the interpreter independent
  of the solver. Check the serialized proof against the original input
  order, including inputs added after a derivation. Follow the
  [replay instructions](lean/lrat/README.md#replay-and-regenerate)
  after changing search or proof output.
- Keep [shikaku-extensions](rust/shikaku-extensions/) optional and
  independent of the interpreter. Preserve the allocation-free `graph`
  checker when enabling `sat`. Check proposed orders against the original
  graph. When changing scheduling, [compare both clause lists, replay
  the certificate, and regenerate it](docs/EXTENSIONS.md#reproduce-the-experiment).
  Keep the direct Lean proof independent of the solver and its encoding.
  Check [schedule correctness](lean/Shikaku/Scheduling.lean) separately
  from the peak. Preserve operand positions and finite input requirements.
- Review changes to source typing, opcodes, wire bytes, costs, and stack
  limits together. Version incompatible changes. Check both interpreters,
  examples, and fixtures. Explain the invariant above each nontrivial
  calculation, including units and overflow behavior.
- Keep the named and core status examples in sync. Both must compile
  to the independent byte literal in `lean/Shikaku/Status.lean`. Check
  the `entry` bindings against `Status.facts` when reviewing field names.
  Generate [typed bindings](lean/Shikaku/Bindings.lean) from the checked
  entry. Never reconstruct nominal types from bytecode. Check packing
  independently of decisions, and keep the [clock swap](rust/tests/ui/status_clocks.rs)
  ill-typed.
- Check [the caveat](examples/caveat.shk) against `CaveatExample.bytes`
  and the [Rust host test](rust/tests/caveat.rs). Selector positions
  come from `entry`, never declaration order or wire tags.
- Compare [the generic lease](examples/lease.shk) with `Lease.program`
  and the [Rust test](rust/tests/lease.rs). Keep Proofbuf dependencies
  in [the separate schema experiment](tests/proofbuf/).
- Check [the quota](examples/quota.shk) against `Quota.program` and
  `Quota.finite_decision`. Compare each execution path with a widened
  sum. Keep both encodings and the `Quota.window_eq_sum` proof.
  [Translate the generated Rust with Aeneas](tests/aeneas/README.md)
  and prove normal return and agreement with `Quota.finite_decision`.
  Keep its toolchain and dependencies confined to `tests/aeneas/`.
- For [the narrow quota](examples/narrow.shk), compare the complete
  host words against the declared ranges. Keep invalid words in the
  [shared cases](rust/tests/fixtures/narrow_cases.rs): a valid sum
  does not excuse an out-of-range counter.
- For [borrowed bytes](docs/GRAMMAR.md#byte-contracts), keep every
  declared contract, including unused slots. Check the instruction
  and byte pair budgets, coverage, and lengths before any decision.
  Compare [Lean](lean/CheckBytes.lean) and [Rust](rust/tests/byte_inputs.rs)
  against independent vectors for fingerprint and upload window.
  Keep marker `01` programs and scalar callers working unchanged.
- Check [interface identity](docs/INTERFACE.md) separately from program
  identity. Include unused fields and selector order. Compare the
  descriptor with the [fixed vector](lean/CheckInterface.lean) before
  hashing on the host. Keep deployment metadata out of VM instructions.
- Keep the ShellGuard specification independent of the compiler and VM.
  Never weaken a theorem or change the oracle to accommodate an implementation.
  No proof holes, new axioms, or compiler-trusting proof shortcuts.
- State the scope of each claim. Separate Lean theorems, Kani checks of
  one Rust step or a fixed program, concrete tests, and host obligations.
  General equivalence of the Rust and Lean VMs remains open.

## Superoptimizer target parity

Every new [superoptimizer](rust/superoptimize/) feature must cover the
same target families in the same change. Exercise ARM32 in A32 mode,
AArch64, Thumb-1 (Armv6-M), Thumb-2 (both Armv7-M and Armv7E-M), x86,
x86-64, RV32 (both RV32I and RV32IMAC), RV64GC, and pi32v2. Keep the
[measured triples](tests/superoptimize/probes/) explicit. A portable
fallback or a matching `cfg` alone does not establish coverage.

- Follow the original operands through the request, checked recipe,
  emitted Rust, and machine instructions. Prefer one typed recipe for
  checking and emission. Show how the emitted body implements it.
  A correct recipe tag can accompany the wrong body.
- Record which registers and flags must survive and which may be
  overwritten. Arithmetic right shifts by 31 and 32 on pi32v2 can give
  the same signed word and different carry bits. State which results
  the caller can observe.
- [Force each candidate](tests/superoptimize/probes/#does-the-attribute-emit-the-recipe-we-measured)
  through the public attribute, including losing recipes.
  Vary costs, ties, and disclosure labels. A different legal
  choice must preserve the value. Compare against the original operation
  on asymmetric inputs such as `9 - 4` and `4 - 9`. For claims about a
  deployed trace, check the linked caller and reachable helpers under
  the stated target, compiler, and build options.
- Compare the original and candidate code on each target for both
  `size` and `speed`. Record bytes and static instructions separately.
  Keeping the original is a valid outcome. Test which recipe wins.
- Design for `constant_time` from the start. Treat every argument as
  secret by default. Test each relevant `#[public]` combination, including
  mixed inputs. Check control flow, predication, and memory addresses.
  Reject unknown traces and requests without an admissible candidate.
  Exercise those rejections explicitly. Document gaps and never count
  a rejected request as a working constant-time implementation.
- Check emitted instructions with [Shikaku](superoptimize/) `bits`
  patterns and prove the observed result in [Lean](lean/superoptimize/).
  Group both by architecture and name files for the operation. Share
  rules where the semantics agree. Include a passing probe and changes
  to an opcode and an operand that must fail.
- Rebuild the probes and replay the proofs in CI. For toolchains outside
  CI, record the exact build and check the resulting bytes locally.
  Run [BINSEC](tests/superoptimize/binsec/) where supported. Distinguish
  arithmetic correctness, modeled trace checks, and hardware timing.

## Syntax parity

Every policy expressible in the low-level core syntax must also be
expressible in the high-level, Rust-like named syntax. Use named syntax
for policies, examples, and tutorials. Reserve `.core.shk` for work on
Shikaku itself, such as compiler tests and reference vectors.

- When adding a core feature, ship its named syntax, type checking,
  lowering, grammar, and tests in the same change.
- When a downstream policy exposes a gap, extend Shikaku first. Keep the
  decision in the policy. Do not ask the host to precompute it or add
  facts just to work around missing syntax.
- Compile equivalent named and core examples with the same input slots
  and expression grouping. Check that they emit identical bytecode so
  evaluation order, instruction cost, and peak stack depth stay in sync.

## Mathematical Prose Comments

Always document new and changed code in this style. Write for a Rust
developer meeting logic programming and Lean for the first time. Keep
the explanation in the same change as the implementation or proof.

**Teach the subject before teaching the implementation.** Start with
what the reader needs to understand the problem. Who is involved?
What are they trying to do? What must stay true? In a standalone guide
or example, a short introduction and an **About** section can set up
the **Example**. In a comment, a sentence may be enough.

Teach as you go. Introduce each unfamiliar term where the reader first
needs it. When a rule prevents a mistake, show what would go wrong
without it. Start with a case that works, change one fact, and show
the consequence. Then name the problem, derive the rule, and point to
the code that enforces it. Say what the caller still has to guarantee.

In the [ShellGuard walkthrough](README.md#example), first let a
dashboard retry a lost reply and receive the saved `Pending` summary.
Then have the job owner revoke access just before the retry. A server
that reused its first decision would still send `Pending`. This is
where to introduce the time-of-check to time-of-use race and trace
how a fresh `facts.revoked` value changes the answer in `status`.

- Start modules with the question they answer, a small example, and
  where their inputs come from and outputs go. Use Lean `/-! ... -/`
  and `/-- ... -/` or Rust `//!` and `///` for discoverable documentation.
- Group statements or tactics by idea. Immediately above each nontrivial
  group, explain what follows from the previous step and why it works.
  Leave a blank line before the next group. Skip narration of obvious syntax.
- Use the same example across layers. Map Shikaku names through `entry`
  slots to the typed tree, Lean proposition, and Rust values as applicable.
  Define notation, units, preconditions, and failure cases before use.
- State a theorem in ordinary language. Explain both directions of an
  equivalence and what the hypotheses exclude. For induction, say what
  stays invariant and why the claim applies to the smaller problem.
  Explain what a rewrite buys the reader, even if `simp` finishes the proof.
- Derive non-obvious bounds and transformations. Show a boundary case
  that would fail with the obvious alternative. Cite the relevant section
  of a paper when implementing a published algorithm.

### Example with a proof

In [the status policy](examples/status.shk), `require q.job == g.job;`
reads `id:0` and `id:1`. [`Status.facts`](lean/Shikaku/Status.lean)
places the two protocol IDs there. Explain why the proof can replace
equality of their VM representations with `q.job = g.job` in
[`ShellGuard.allowed`](lean/Shikaku/Reference.lean). See [the full
derivation](docs/LEAN.md#read-a-policy-as-a-proposition) for the other
requirements.

```lean
-- The two ID comparisons test jobs and windows. In each case,
-- same_id lets us replace equality of the byte representations with
-- equality of the protocol IDs. Regrouping exposes the clauses of allowed.
simp [policy, Expr.eval, facts, allowed, same_id, and_assoc]
```

### Example with an implementation

Follow [`within`](examples/grant.shk) from [`validAt_iff`](lean/Shikaku/Time.lean)
to [opcode 12](rust/src/lib.rs). Give the reader the reason for the
calculation immediately before the calculation.

```rust
// We want start <= now < start + width. Before the start,
// checked_sub returns None. Otherwise subtract start from
// both sides of now < start + width to get age < width.
// The age fits even if the endpoint exceeds u64::MAX.
Value::Flag(now.checked_sub(start).is_some_and(|age| age < width))
```

Before handing off a patch, read the comments alone as a continuous
argument. Then check each group against the code. Run the examples,
verify copied output, and follow links in both directions between
[the guides](docs/README.md) and the declarations they explain. Update
the source map when moving code. Document generated behavior beside
the generator and regenerate fixtures instead of annotating them by hand.

## Writing language documentation

- Use `.shk` for source and `.shkc` for compiled bytecode. Use the crate's
  major and minor versions for both the language and bytecode (Shikaku
  v0.2). The fourth byte identifies the format. Marker `01` is scalar
  and `02` includes byte contracts. Use `.shki` for the separate
  experimental interface descriptor.
- Lead the README with a short example of Shikaku's named syntax.
  Show the code before installation instructions or compiler details.
- Open each guide by explaining the topic and the problem it solves.
  Give readers the terms and assumptions they need to follow the first
  example, then walk through it using its own names and values.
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
lake env lean -DwarningAsError=true CheckPreferred.lean
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/grant.shk ../grant.shkc
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/status.shk ../status.shkc
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/caveat.shk ../caveat.shkc
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/lease.shk ../lease.shkc
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/tuf.shk ../tuf.shkc
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/quota.shk ../quota.shkc
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/narrow.shk ../narrow.shkc
lake env lean -DwarningAsError=true --run Check.lean --binaries ../grant.shkc ../status.shkc
lake env lean -DwarningAsError=true --run CheckBytes.lean
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/fingerprint.shk ../fingerprint.shkc
lake env lean -DwarningAsError=true --run Main.lean compile ../examples/upload-window.shk ../upload-window.shkc
lake env lean -DwarningAsError=true --run Main.lean inspect ../fingerprint.shkc
lake env lean -DwarningAsError=true --run CheckInterface.lean
lake env lean -DwarningAsError=true --run Main.lean interface ../examples/fingerprint.shk .lake/fingerprint.shki
lake env lean -DwarningAsError=true --run Main.lean specialize ../status.shkc .lake/status.rs
cmp .lake/status.rs ../rust/tests/fixtures/status.rs
lake env lean -DwarningAsError=true --run Main.lean specialize ../quota.shkc .lake/quota.rs
cmp .lake/quota.rs ../rust/tests/fixtures/quota.rs
lake env lean -DwarningAsError=true --run Main.lean specialize ../narrow.shkc .lake/narrow.rs
cmp .lake/narrow.rs ../rust/tests/fixtures/narrow.rs
lake env lean -DwarningAsError=true --run Main.lean bindings ../examples/status.shk .lake/status_bindings.rs
cmp .lake/status_bindings.rs ../rust/tests/fixtures/status_bindings.rs
```

Also run the [independent checker](docs/AUDIT.md#a-second-implementation).
For code generation changes, run the [Wasm comparison](docs/WASM.md#check-the-binaries)
and check formatting and Clippy in `tests/wasm/` on stable Rust. Keep Wasm
engine dependencies confined to the test driver.
Keep the CI release checksum aligned with `lean/lean-toolchain`. From `rust/`:

```sh
cargo +1.85.0 check --locked --workspace --all-targets
cargo fmt --all --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked -p shikaku-sat
cargo test --locked -p shikaku-sat --features std
cargo test --locked --all-targets
cargo test --locked --doc
RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps
cargo run --locked --example eval -- ../grant.shkc --words 10,30,39 --budget 4
cargo run --locked --example status -- ../status.shkc
SHIKAKU_CAVEAT_FILE=../caveat.shkc cargo test --locked --test caveat
SHIKAKU_LEASE_FILE=../lease.shkc cargo test --locked --test lease
SHIKAKU_QUOTA_FILE=../quota.shkc cargo test --locked --test quota
SHIKAKU_NARROW_FILE=../narrow.shkc cargo test --locked --test narrow
SHIKAKU_FINGERPRINT_FILE=../fingerprint.shkc SHIKAKU_UPLOAD_FILE=../upload-window.shkc cargo test --locked --test byte_inputs
cargo test --locked --test tuf -- --include-ignored
```

For the [Proofbuf examples](docs/GENERICS.md#proofbuf-substitute-before-choosing-a-wire-type),
run the following checks from `tests/proofbuf/`:

```sh
cargo fmt --all --check
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked
```

For C interface changes, follow [the ABI checks](rust/FFI.md#check-the-interface).
Regenerate the header with pinned cbindgen, review its diff, and test
the linked C callers. Keep pointer preconditions in the generated header.

For changes to the interpreter, review the [step model](docs/AUDIT.md#check-one-rust-instruction)
and rerun it. Check the maximum number of pops, the table reads, and
the depth range against every opcode before relying on the result.
For opcodes 16 through 18, include the [byte harnesses](rust/src/bytes/proofs.rs)
for stack effects, comparison charges, and short views.

For changes to specialization or the VM, run the [Kani comparisons](docs/AUDIT.md#check-the-generated-rust)
against the checked status and quota bytes. For binding changes, run
`status_packing_preserves_tables` and `host_alias_preserves_quota` too.
Regenerate the Rust fixtures with `specialize` and review the diff
instead of editing them by hand.

Only for an intentional change to the shared vectors, use
`lake env lean --run Check.lean --write-fixtures` from `lean/` and review
each changed byte and decision in `rust/tests/fixtures/status.txt`.

Record notable crate changes under `Unreleased` in the crate's
[changelog](rust/CHANGELOG.md) in the same PR. Follow Keep a Changelog:
group entries by Added, Changed, Deprecated, Removed, Fixed, or Security.
Describe the impact on callers and any migration steps. Omit empty
categories, routine internal edits, and compiler-only changes.

See [Releasing the Rust crates](docs/RELEASING.md) for the package
checks, tag format, and Trusted Publishing configuration.
