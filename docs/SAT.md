# Why fork a SAT solver?

Boolean satisfiability (SAT) asks whether we can assign true or false
to each variable in a formula so that the whole formula is true.
Shikaku uses a SAT solver offline to explore possible compiler
optimizations and to check how small a solution can be.

## Why do we need a proof from the solver?

If two programs disagree, we can run both on the inputs the solver
found. If the solver says they always agree, there is no single test
we can run to confirm that answer. We want a record of how it ruled
out every disagreement, called a *refutation*, that Lean can check.

We [forked the SAT engine from SMT-Rex](#why-a-fork-instead-of-two-backends)
to publish the proof-producing part as a small Rust library.
The [solver](../rust/shikaku-sat/) works with `no_std` and an allocator.
The [interpreter](../rust/) has no dependency on it.

## Can we save one instruction?

A policy checks `!(a <= b)`. An optimizer suggests `b < a`. That
saves one instruction, but putting the operands in the wrong order
turns a denial into a permit at `a = 12`, `b = 20`. How can we tell
whether any pair of unsigned words distinguishes the two programs?

**Ask the solver to find a mistake.** Give each bit of `a` and `b` a
Boolean variable and require the two comparisons to give different
answers. For the mistaken replacement `a < b`, the bits of 12 and
20 supply a solution. For `b < a`, the solver must rule out every pair.

The [comparison experiment](../lean/lrat/README.md) checks a rewrite.
The [overflow proof](../lean/superoptimize/#can-any-two-gates-detect-signed-overflow)
asks a different question. Given the signs of two signed operands and
their wrapping sum, could any smaller circuit detect overflow? Lean
reduces a two-gate solution to three Boolean variables that must all
differ, then checks the SAT solver's four-line refutation.

The [scheduling experiment](EXTENSIONS.md) asks both kinds of question
about one graph. At three slots the solver supplies an order. At two
it supplies an LRAT refutation. Lean rebuilds the clauses and checks
the refutation. A separate proof derives the minimum from the graph.

The interpreter remains the default package in the Rust workspace.
Ordinary policy compilation and execution are unchanged.

## What do we want from the solver?

We started with a much larger question. Could we move some of the work
Lean does into Rust and eventually into a compiler written in Shikaku?
A first step is to separate three jobs.

1. **State the question.** Lean turns the two comparisons into Boolean
   circuits and asks whether their outputs differ. For a refutation to
   mean anything about the original expressions, every genuine mismatch
   must give a satisfying assignment to the clauses.
2. **Find an answer.** The solver sees conjunctive normal form (CNF).
   Each clause is a list of alternatives and every clause must hold.
   A general solver for satisfiability modulo theories (SMT) could also
   translate arithmetic and bitvectors. Lean already supplies a verified
   translation for this question.
3. **Check the evidence.** For a model, substitute the inputs back into
   the original predicate. For an unsatisfiable formula, replay the proof
   against the clauses Lean constructed. A proof about the wrong clauses
   could be perfectly valid. An interrupted search settles nothing.

The [overflow experiment](../tests/solvers/sat-window/) uses two
searches for the same answer. SAT chooses register updates for two
particular truth tables. A [breadth-first search](SUPEROPTIMIZATION.md#a-search-we-can-do-once)
finds programs for all 128 reachable masks. The macro uses the latter
table. A test compares the two overflow witnesses instruction by
instruction. [Lean checks the whole table](../lean/superoptimize/#is-every-program-in-the-boolean-table-shortest)
without relying on either search order.

## Which Rust libraries did we try?

These are observations about pinned versions. The [build probes and
queries](../tests/solvers/) are separate from the Rust workspace.
The different backends and limits make these unsuitable as a speed ranking.

| Library | What we tried | What we learned |
| --- | --- | --- |
| [OxiZ 0.3.4][oxiz] | Import the solver, result, and term manager on Linux and bare-metal RISC-V | Broad theory support is attractive for compiler work. The hosted build with `std` passed. With defaults off, `oxiz-sat` failed to compile on both targets. |
| [smtlite 0.2.0][lite] | Ask the word-level question in both operand orders at four widths | A small bitvector API, one dependency (`bumpalo`), explicit decision limits, and a distinct `Unknown`. It required `std` in the RISC-V probe. |
| [SMT-Rex at d0ed6f89][rex] | Try SMT-LIB word queries, then give the SAT engine Lean's clauses directly | The DIMACS route gives us LRAT. The word-level frontend at this revision cannot emit a proof for QF_BV. |
| [shikaku-sat](../rust/shikaku-sat/) | Run the extracted SAT engine on the same clauses and compare the certificates byte for byte | No third-party dependencies, `no_std` with `alloc`, optional proof logging, and the same two comparison certificates. |

### One small solver found every deliberate mistake

In [the smtlite experiment](../tests/solvers/smtlite/src/main.rs),
`swap=true` asks whether `!(a <= b)` differs from `b < a`.
`swap=false` deliberately tries `a < b`. Each query gets 100,000
decisions. We checked the concrete counterexamples using Rust integers.

| Width | Correct replacement | Wrong order, example (a, b) |
| ---: | --- | --- |
| 8 | Unsatisfiable | (0, 128) |
| 16 | Unknown | (0, 32768) |
| 32 | Unknown | (0, 2147483648) |
| 64 | Unknown | (0, 9223372036854775808) |

Finding one counterexample can be cheap even when ruling them all out
is expensive. A candidate generator could exploit this difference.
We liked smtlite's [assumptions and decision budget][budget]. Reusing
a fixed background formula for many queries is a good follow-up.
The decision limit in our fork counts new guesses per call. The two
solvers need not count identical work for the same number of guesses.

SMT-Rex answered the correct 32- and 64-bit queries with `unsat` and
found `a = 1`, `b = 0` for the wrong 64-bit order. Its SAT backend
uses conflict-driven clause learning (CDCL). A conflict can teach the
solver a new clause that rules out a whole family of bad guesses.
For input in DIMACS format it can record the reasoning as LRAT,
including hints telling a checker which clauses to use.

### Why a fork instead of two backends?

We considered using smtlite for an optional issuer and SMT-Rex for
compiler work. The most useful split turned out to be between translating
words and searching Boolean clauses. Sharing the Boolean engine lets us
exercise the same search code in small applications and in proof-producing
experiments. A future Rust word frontend would still have to justify its
encoding. The current fork only takes Boolean clauses.

At the revision we tested, [SMT-Rex's workspace][manifest] set
`publish = false`. None of its eight `smtrex-*` packages had a crates.io
index entry. A Git pin works for an external experiment. A [published
Cargo library][cargo] needs a registry version of each normal dependency.
Maintaining this small subset lets us publish it independently and test
it with the same minimum compiler and embedded target as the VM.

There was less to extract than we expected. [The SAT crate][sat] declares
`smallvec` and `rustc-hash` directly but uses neither. It needs only the
literal representation and the theory interface from [the core][core].
The string interner and rational arithmetic account for the other
dependencies. We first removed those modules in a scratch workspace.
The nine upstream SAT tests passed, and both comparison proofs were
identical to the original CLI output. We then combined the pieces into
one crate and ported them to `core` and `alloc`.

OxiZ and smtlite use Apache-2.0. An Apache-2.0 dependency can be used
by a dual-licensed project. Redistributing that dependency still carries
its [own terms][apache]. SMT-Rex offers MIT or Apache-2.0, so we can
keep the same choice throughout the extracted solver. The crate retains
Paul Tristan Wagner's copyright, both licenses, and the [exact upstream
revision and subject](../rust/shikaku-sat/README.md#origin-and-license).
We can contribute independent fixes upstream and compare future changes
against the same tests.

## What changed in the fork?

- **Portable search.** Use an integer [restart schedule][luby], an
  explicit stack for proof dependencies, and a stop flag only on targets
  with the required atomics. The solver builds for `thumbv6m-none-eabi`.
  An application still needs an allocator. We have no on-device results.
- **Incremental use.** When adding a clause after a satisfying assignment,
  undo guesses before simplifying it. Otherwise a guess may be mistaken
  for a premise. Check a batch of theory lemmas at the root so a conflict
  with one guess cannot discard later lemmas.
- **Input and output.** Check DIMACS counts, literal ranges, and clause
  terminators. Keep an explicit derivation for an empty input clause.
  [Number proof steps](../rust/shikaku-sat/src/proof.rs) in the order
  the external checker expects. Reject theory lemmas in propositional
  LRAT. Check the [two serialization regressions](../lean/lrat/README.md#which-clause-is-number-three)
  in Lean.
- **Tests.** Compare 20,000 small problems with a truth table, retrying
  interrupted cases. On another 3,000 problems, check each refutation
  from its serialized text and the original inputs. These are Rust
  tests. The general equivalence theorem uses a specific certificate
  checked by Lean. We have no general correctness proof for the solver.

## How far could this go?

**An optimizer.** [Equality saturation or SMT](WITNESSES.md#can-we-discover-optimizations-offline)
could discover a cheaper program offline. A checked, generalized rewrite
can then be reused without any search at deployment. In this experiment
we supplied the candidate ourselves. We proved agreement under stated
limits. Proving that no cheaper candidate exists is another question.

We could also ask whether a partial program has already lost an
input it needs. Find two inputs that leave the same registers but
require different answers. One such pair rules out every continuation
that can read only those registers. If there is no pair, [functional
dependency and interpolation](SUPEROPTIMIZATION.md#can-a-proof-give-us-the-rest-of-the-program)
explain what we could recover from a proof and why the result might
still need a register we do not have.

**An issuer.** A separate, opt-in extension could run after the request
arrives. Fix the request and all trusted facts, let the solver choose
only witness fields, and give its candidate to the ordinary predicate.
A successful check establishes viability. Claiming [least authority](LEAST_AUTHORITY.md)
also requires comparing the grant with every viable alternative across
the specified uses. A timeout or a missed alternative can never justify
that claim. Prefer a directly compiled builder whenever one exists.

**A [bootstrap compiler](BOOTSTRAPPING.md).** When the witness is
bytecode, a compiler host could ask Lean or a Rust solver to supply
a difficult step. Check the proposed translation against the source.
For scalar emission, the rules already determine every instruction
and we can construct the list without search.

None of those proposals adds a search opcode. A decision allowance
bounds guesses only. Clause scans, propagation, learned clauses, proof
size, and allocation can all grow independently. A runtime profile
would need an explicit accounting model for each, a way to stop safely,
and a result that distinguishes exhaustion from denial. Keep the
ordinary policy VM statically bounded.

See also the [Lean synthesis survey](WITNESSES.md#tools-to-try-in-lean)
and the [reproduction commands](../tests/solvers/README.md).

[oxiz]: https://docs.rs/crate/oxiz/0.3.4/features
[lite]: https://docs.rs/crate/smtlite/0.2.0
[budget]: https://docs.rs/smtlite/0.2.0/smtlite/struct.Solver.html
[rex]: https://github.com/paultristanwagner/smt-rex/tree/d0ed6f89a4c2c1732ba1b9ec04f86e17f54d9612
[manifest]: https://github.com/paultristanwagner/smt-rex/blob/d0ed6f89a4c2c1732ba1b9ec04f86e17f54d9612/Cargo.toml
[sat]: https://github.com/paultristanwagner/smt-rex/blob/d0ed6f89a4c2c1732ba1b9ec04f86e17f54d9612/sat/Cargo.toml
[core]: https://github.com/paultristanwagner/smt-rex/tree/d0ed6f89a4c2c1732ba1b9ec04f86e17f54d9612/core/src
[cargo]: https://doc.rust-lang.org/cargo/reference/specifying-dependencies.html#multiple-locations
[apache]: https://www.apache.org/licenses/LICENSE-2.0
[luby]: https://www.cs.utexas.edu/~diz/pubs/speedup.pdf#page=9
