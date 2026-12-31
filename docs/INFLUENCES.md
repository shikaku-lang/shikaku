# Influences and further reading

If you came here from the tutorials, follow the question you just met.

- [Who gets to supply a fact?](#credentials-as-policy) Compare the
  credentials in Binder with the host's [retry decision](TUTORIAL.md#who-decides-what-to-believe).
- [Who finds the proof?](#proof-carrying-authorization) Follow a
  student's request for an article from her university to the publisher.
- [What if we leave an input open?](#what-if-we-leave-an-input-open)
  Follow a status request from a filter over jobs to a search for a
  change in authority.
- [Where did the instruction loop go?](#specializing-an-interpreter)
  Compare two uses of the same stack machine.
- [Who chooses what runs first?](#cakeml-and-evaluation-order)
  See how to give an interpreter the choices as inputs.
- [How can a finite bound cover every input?](#looking-for-a-counterexample)
  Follow one fixed program into a Rust model checker.

## Why start with a clock?

Shikaku's [first Lean file](https://github.com/shikaku-lang/shikaku/blob/2167ffcfca16c1d78bb5b0d518bf0ae27cac0074c3ed4489cdd7a54912f8969f/Shikaku.lean)
had one definition and one theorem. Given a start tick and a lifetime,
does comparing the age give exactly the intended interval? You can
still read that argument in [Time.lean](../lean/Shikaku/Time.lean).

The [compiler and VM](https://github.com/shikaku-lang/shikaku/pull/1)
made the same question executable from [four instructions](TUTORIAL.md#put-a-clock-on-it).
The [named frontend](https://github.com/shikaku-lang/shikaku/pull/3)
let the author spell the inputs `grant.claimed`, `grant.lifetime`, and
`facts.elapsed`. The [Rust generator](https://github.com/shikaku-lang/shikaku/pull/6)
made it possible to remove the instruction loop for a fixed rule. Compare
`v13` and `v14` in the
[generated function](../rust/tests/fixtures/status.rs) with that first
theorem. The sum on one side of the theorem and the difference on the
other are now two Rust implementations of the same test.

## Martín Abadi: who speaks, and with what authority?

The work of **Martín Abadi** on authentication, access control, and
dependency is the starting point for Shikaku. Consider a service that
accepts an employer's statements about staff. The employer can say that
Alice is an employee. Can it also say Alice may read the status of job 7?

Abadi's [Logic in Access Control](https://users.soe.ucsc.edu/~abadi/Papers/fosad-acllogic.pdf)
gives us a vocabulary for that question. Write `A says s` for a statement
attributed to principal A. Write `A controls s` for the local rule
`(A says s) implies s`. A service can adopt this rule for employment
without adopting it for access to jobs. If A `speaks for` B,
then `A says s` lets us conclude `B says s`. Start with sections 2 and
4.1, then read section 7.2 for the application to Binder.

That distinction shapes the interface. The [ShellGuard example](../examples/status.shk)
tests a host-supplied exchange binding, identity, job, and time. An
authenticated exchange alone cannot establish any of the other conditions.
A future credential could itself carry a predicate. Even then, the local
policy would decide what to conclude from its result. Shikaku v0.2 has no
modal operators, certificate imports, or dynamic policy evaluation.

Three threads in Abadi's work are especially relevant:

- Michael Burrows, Martín Abadi, and Roger Needham's [A Logic of Authentication](https://research.google/pubs/a-logic-of-authentication/)
  (BAN logic) asks what a participant can conclude from a protocol
  exchange. In Shikaku, keep the premises visible: distinguish an
  operation on bytes, an attribution to a principal, and a decision.
- Martín Abadi, Michael Burrows, Butler Lampson, and Gordon Plotkin's
  [A Calculus for Access Control in Distributed Systems](https://research.google/pubs/a-calculus-for-access-control-in-distributed-systems-2/)
  studies how principals make statements and delegate authority. This
  motivates keeping the meaning of a statement separate from its source.
- Martín Abadi, Anindya Banerjee, Nevin Heintze, and Jon Riecke's
  [A Core Calculus of Dependency](https://research.google/pubs/a-core-calculus-of-dependency/)
  connects information flow with partial evaluation. Abadi's
  [Access Control in a Core Calculus of Dependency](https://users.soe.ucsc.edu/~abadi/Papers/acldcc-acm.pdf)
  applies that idea to authority. A related question in our
  [two-run proof](AUDIT.md#follow-the-information-flow-claim) is
  whether changing a private command can change a reader's reply.

## Credentials as policy

**John DeTreville's [Binder](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/tr-2002-21.pdf)**
extends Datalog with contexts. A certificate can carry a rule. On import,
Binder attributes it to the issuing context instead of treating it as
local policy. Section 4 and Appendix B show how a local rule can make
that evidence useful. Compare Abadi's analysis of the same import rule.

**Matt Blaze**, Joan Feigenbaum, and Jack Lacy introduced **PolicyMaker**
in [Decentralized Trust Management](https://www.mattblaze.org/papers/policymaker.pdf).
An application asks whether credentials satisfy its policy for an action.
The prototype supported several languages for its filters, including a
restricted AWK variant called AWKWARD.

Matt Blaze, Joan Feigenbaum, John Ioannidis, and Angelos D. Keromytis
designed [KeyNote](https://www.rfc-editor.org/rfc/rfc2704.html) around one
assertion language for local policy and signed credentials. The application
supplies the action attributes. Section 3 of the 1999 RFC describes
name-value pairs. Compare [the Rust host](../rust/examples/status.rs),
where the same kind of interface uses typed, numbered slots. The
application still decides what a value means and enforces the answer.

- [Macaroons](https://theory.stanford.edu/~ataly/Papers/macaroons.pdf)
  let a holder add restrictions. The [mode sketch](MODES.md) uses the
  ordered sequence of first-party caveats to connect checking a tag
  with constructing one.
- [Biscuit](https://doc.biscuitsec.org/getting-started/authorization-policies)
  puts Datalog checks in a token while leaving the authorizer in charge
  of the local decision. Shikaku compiles a fixed tree of tests rather
  than computing a closure of derived facts.
- Open Policy Agent's [Rego](https://www.openpolicyagent.org/docs/policy-language)
  lets a rule name fields in structured input. What happens if the
  caller [leaves one out](#what-if-we-leave-an-input-open)?

## Proof-carrying authorization

**Andrew W. Appel** and **Edward W. Felten** proposed that clients send
proofs with their requests in [Proof-Carrying Authentication](https://www.cs.princeton.edu/~appel/papers/says.pdf)
(1999). Lujo Bauer, Michael A. Schneider, and Felten built a
[web access-control system](https://www.usenix.org/legacy/event/sec02/full_papers/bauer/bauer_html/)
(2002) around this idea. Bauer and colleagues later applied it to
[door access in Grey](https://scholars.duke.edu/publication/1494023)
(2005, [PDF](https://users.ece.cmu.edu/~reiter/papers/2005/ISC.pdf)).

For a worked example, see **Deepak Garg**'s [An Introduction to
Proof-Carrying Authorization](https://people.mpi-sws.org/~dg/papers/intro-pca.pdf)
(2007, sections 2, 3, and 5). Alice wants to download an article.
ACM accepts CMU's word about enrollment and lets students download.
Alice supplies CMU's signed statement and a proof term showing how
ACM's policies justify her request.

Alice finds the derivation. ACM validates the premises and checks each
inference. In Garg's system the outer constructor of the proof term
identifies the last rule. Its subterms guide the remaining checks.

Compare [Shikaku's scalar compiler](WITNESSES.md#can-a-checker-produce-a-compiler).
There the root of the **expression** determines which emission rule to
apply. Lean constructs the instructions and a derivation together. The
derivation is erased before execution. Shikaku v0.2 has no protocol
for submitting proof terms with requests.

Garg's checker takes time linear in proof size, so a host still needs
to [bound the evidence it accepts](PHILOSOPHY.md#account-for-the-work-before-running-it).
The proof of one download leaves open [what else the credential allows](LEAST_AUTHORITY.md#what-would-alice-have-to-prove).

## Logic programming, types, and modes

[Mercury](https://www.mercurylang.org/information/doc-release/mercury_ref/Predicate-and-function-type-declarations.html)
separates a predicate's types from its [modes](https://mercurylang.org/information/doc-release/mercury_ref/Predicate-and-function-mode-declarations.html)
and [determinism](https://www.mercurylang.org/information/doc-release/mercury_ref/Determinism-categories.html).
A mode records what the caller supplies and what the procedure produces.
Determinism describes how many solutions are possible on normal return.
See [Compiling two procedures from one credential rule](MODES.md) for
the difference between a producer and an implied check.

Can we derive a producer from the rules themselves? The
[witness survey](WITNESSES.md#how-to-find-a-witness) follows that
question from Isabelle's predicate compiler and relational programming
to [generator synthesis in Lean](WITNESSES.md#tools-to-try-in-lean).

These are precedents for different parts of the [type system](TYPES.md).
They do not all make the same choices about recursion or polymorphism.

- [Soufflé](https://souffle-lang.github.io/types) uses distinct subtypes
  to catch accidental joins in Datalog. Shikaku requires an exact type
  match for equality and has no subtyping.
- Mycroft and O'Keefe's [A Polymorphic Type System for Prolog](https://www.sciencedirect.com/science/article/pii/0004370284900171)
  gives typing rules for predicates with type variables. See sections 4
  and 5 for the distinction between a generic type and an instance.
- [Formulog](https://cs.pomona.edu/~michael/papers/oopsla2020_formulog.pdf)
  combines Datalog with polymorphic algebraic data types and first-order
  functions. Its recursive definitions go beyond Shikaku's scope.
- [Why3's WhyML](https://why3.org/doc/syntaxref.html#record-types)
  illustrates how records and algebraic data types can serve both
  executable code and logical specifications.
- Blanchette and Paskevich's [TFF1](https://www21.in.tum.de/~blanchet/tff1spec.pdf)
  is a format for first-order logic with rank-1 polymorphism. Section 2
  distinguishes a type constructor like `Envelope<T>` from a predicate
  that works for every choice of `T`.

## What if we leave an input open?

The [status policy](../examples/status.shk) answers a question about
one job. May this reader see its status? A dashboard needs to ask a
different question. **Which jobs may this reader see?**

In Rego, a rule language based on Datalog, we can [partially evaluate
the policy](https://www.openpolicyagent.org/docs/filtering/partial-evaluation).
Supply the reader and the known facts, and mark the job as *unknown*.
The result is a *residual query*, the conditions still to check against
each job. A database can apply a suitable [filter](https://www.openpolicyagent.org/docs/filtering)
to the rows it actually holds. The filter gives us a way to find jobs.
Issuing a grant for one of them is a separate decision.

Now omit the revocation flag from a concrete request. In Rego,
[`not input.revoked`](https://www.openpolicyagent.org/docs/policy-reference/keywords/not)
can succeed when the field is absent. Requiring `input.revoked == false`
needs an explicit value. In Shikaku, even if `facts.bound` is false,
the VM still reads `facts.revoked` and reports a missing input. Keep
track of [who may leave a field open](PHILOSOPHY.md#who-gets-to-leave-which-input-blank).
The host still owes the running policy all its evidence.

### Emina Torlak and solver-aided languages

[Emina Torlak](https://emina.github.io/index.html) created Kodkod and
Rosette. She now leads the design and development of Cedar. One way
through [her work](https://emina.github.io/cv.html) is to follow what
we ask a solver to produce. Start with a single example, then ask for
a program, then ask how to trust the answer.

**Find an instance.** [Alloy](https://alloytools.org/spec.html)
models a system as objects and relations between them. For example,
one relation might pair readers with the jobs they can see. Under
the model's declarations and facts, `run` looks for an instance of
a predicate and `check` looks for a counterexample to an assertion.
Try running the premise first.
If no reader can see any job in the chosen scope, checking that readers
see only the jobs named in their grants succeeds vacuously. A bounded
check covers only the scope we gave it.

The [Alloy Analyzer](https://alloytools.org/download.html) includes
the Pardinus/Kodkod model finder and Boolean satisfiability (SAT)
solvers. How does a relation become a collection of bits? In Torlak
and Jackson's [Kodkod](https://groups.csail.mit.edu/sdg/pubs/2007/tacas07-torlak-jackson.pdf)
(sections 3.1, 3.2, and 4.2), a relation is a set of tuples. Its lower
bound lists required tuples and its upper bound lists possible ones.
Equal bounds fix a relation. Only membership in the difference needs
a Boolean choice. If a reader must see job A and may also see job B,
one bit remains. Either value satisfies the bounds. To find the
[least grant](LEAST_AUTHORITY.md#minimal-and-least) we also need an
order on the solutions.

**Find a procedure.** In Torlak and Bodik's
[Rosette paper](https://homes.cs.washington.edu/~bodik/ucb/Files/2013/onward13.pdf)
(section 4.1), WebSynth checks whether a path through an HTML
document retrieves a particular value. Keep the document and value
fixed, make the path symbolic, and the same interpreter can help
synthesize a scraper. Try the [Lean experiment](WITNESSES.md#can-we-leave-the-bytecode-blank)
that leaves a Shikaku program open and supplies the desired decisions.

[Rosette's solver queries](https://docs.racket-lang.org/rosette-guide/ch_syntactic-forms_rosette.html)
let a Racket program ask for a satisfying assignment (`solve`), a
counterexample (`verify`), or a single choice of unknowns that works
for every admitted input (`synthesize`). For the [grant](WITNESSES.md#how-long-must-a-grant-last),
we could solve for a lifetime at tick 39 or synthesize a function of
the tick. Synthesis also requires an input satisfying the assumptions.
Even so, a program allowed to choose its own precondition could admit
only tick 39. Fix the promised input domain independently.
For two applications to compilers, see [how to search for cheaper
code and how to synthesize a translator](WITNESSES.md#can-we-synthesize-a-compiler-one-instruction-at-a-time).

**Check a change in authority.** In the authorization language
[Cedar](https://docs.cedarpolicy.com/auth/authorization.html), a request
is allowed if a `permit` policy applies and no `forbid` policy applies.
The engine skips a policy that raises an error and reports a diagnostic.
If a separate `forbid` policy fails while reading a missing revocation
flag, a matching `permit` can still win. [Schema validation](https://docs.cedarpolicy.com/policies/validation.html)
can catch an unguarded read of an optional attribute. The application
still has to supply data conforming to the schema.

The [Cedar design paper](https://arxiv.org/abs/2403.04651) makes
precise analysis a language design goal. Suppose we replace a set of
policies. Does every request allowed now also pass under the old rules?
Torlak's [SymCert](https://www.amazon.science/publications/symcert-verifying-smt-based-policy-analyses)
shows how to verify analyses like this in Lean. To explain a failed
check, we need to turn the solver's answer into a request and entity
store that Cedar will accept as inputs. Follow
[one extra tick of authority](WITNESSES.md#did-the-new-grant-add-a-use)
to see how a mathematically valid counterexample can fall outside
the range of Shikaku's clock.

## Compiling predicates for a small machine

**Ivy.** This [introduction to Ivy](https://www.kouloumos.com/bitcointranscripts.github.io/blockchain-protocol-analysis-security-engineering/2017/2017-01-26-dan-robinson-ivy/)
describes contracts as predicates. Compare the
[LockUntil example](https://docs.ivylang.org/bitcoin/language/ExampleContracts.html#lockuntil):
a clause checks a signature and a time constraint. The contract fixes a
key and a time; the caller later supplies a signature. The compiler
translates named checks into [Bitcoin Script](https://docs.ivylang.org/bitcoin/language/BitcoinScript.html).
Shikaku's `require` blocks similarly hide stack manipulation. The host
supplies the clock sample and performs the operation being authorized.

**Pact.** The [Pact 4 computational model](https://pact-language.readthedocs.io/en/latest/pact-reference.html#turing-incomplete)
rejects recursion before execution and describes inlining resolved
functions. It still permits `map`, `filter`, and `fold` over finite lists.
Shikaku v0.2 has no list operations. It expands named predicates and
charges for the expanded work: even without recursion, two calls per
level can double the size at each step.

- [Haskell](https://www.haskell.org/onlinereport/haskell2010/haskellch1.html)
  suggests a pure function of immutable inputs. Shikaku evaluates both
  sides of a conjunction, so a missing fact cannot hide behind a false
  left operand.
- [Erlang's reductions](https://www.erlang.org/doc/apps/erts/erlang.html#bump_reductions/1)
  suggest accounting for execution in small units. Shikaku checks its
  full instruction budget up front instead of scheduling a process.
- The [eBPF verifier](https://docs.kernel.org/bpf/verifier.html)
  tracks machine state before execution. The Shikaku VM needs just one
  straight-line pass to check its stack. See [validation](DESIGN.md#from-an-expression-to-bytes).

## Specializing an interpreter

Imagine stopping an interpreter just before it needs an input. How much
work could it finish if it already knew the whole program? Jones, Gomard,
and Sestoft's [Partial Evaluation and Automatic Program Generation](https://raspi.itu.dk/people/sestoft/pebook/pebook.html)
explains the idea in terms of two arguments. Fix the first and produce
a new program waiting for the second.

For Shikaku the first argument is the bytecode. The second is the facts.
At instruction 25 of the [status example](THREE-WAYS.md#build-the-common-input),
the [VM](../rust/src/lib.rs) compares two actual words. The
[specializer](../lean/Shikaku/Specialize.lean) can do the stack
manipulation now, leaving a comparison for later. Look at `v11` in the
[result](../rust/tests/fixtures/status.rs). You can still see the
comparison, but there is no opcode to decode and no stack to pop.

## CakeML and evaluation order

In `a < b`, can we compute `b` first? Try `a = 12` and `b = 20`.
Whichever value arrives first, the comparison must still ask `12 < 20`.

In [Functional Big-step Semantics](https://cakeml.org/esop16.pdf#page=16)
(ESOP 2016, section 4), Owens, Myreen, Kumar, and Tan give their example
interpreter an *oracle*, a stream of choices about which operand to
evaluate first. The interpreter restores the operands to their original
positions before applying the operation. For fixed inputs and choices,
the interpreter is deterministic. A behavior is possible if **some**
stream of choices produces it.

Shikaku's [scheduling experiment](EXTENSIONS.md#can-a-scheduler-change-the-answer)
asks a different question about the same freedom. **Every** permitted order must
preserve the answer. The builder can then look for **one** such
order that fits in three slots.

For a compiler that checks an external proposal during
[bootstrapping](BOOTSTRAPPING.md#can-we-build-without-the-optimizer),
see Tan and colleagues' [The Verified CakeML Compiler Backend](https://cakeml.org/jfp19.pdf#page=43),
section 11.3.1 on register allocation.

## Looking for a counterexample

Biere, Cimatti, Clarke, and Zhu's [Symbolic Model Checking without BDDs](https://www.cs.cmu.edu/~emc/papers/Conference%20Papers/Symbolic%20Model%20Checking%20Without%20BDDs.pdf)
describes a way to ask whether a counterexample of a given length exists.
Encode the steps and the failure as a Boolean formula. A satisfying
assignment tells you how to reach the failure. A bound that misses
longer executions can leave important behavior unexplored.

Compare the [Kani harness](../rust/tests/status.rs). It fixes a program
with no jumps and exactly 34 instructions. That lets the author justify
an unwind bound from the program itself, while leaving all the inputs
symbolic. The [walkthrough](THREE-WAYS.md#model-check-rust) explains
the extra loop check and the separate questions asked by `cover!`.

## Data and proof tools

- **Veriform and Proofbuf** motivate sharing data declarations between
  schemas and policies. The [LangSec recognizer pattern](https://langsec.org/papers/curing-the-vulnerable-parser.pdf)
  puts full recognition before processing. [Serde](https://serde.rs/derive.html)
  illustrates generating codecs from declarations, and [nom](https://docs.rs/nom/latest/nom/)
  illustrates composing small parsers. None is a runtime dependency.
- [ASN.1 parameterization](https://www.rfc-editor.org/rfc/rfc6025.html#section-2.3)
  gives a concrete precedent for a generic credential schema:
  `SIGNED{TBSCertificate}`. [Cap'n Proto](https://capnproto.org/language#generic-types)
  also supports generic schema declarations. A schema describes the
  signature field; it cannot establish that the signature verifies.
- [Cryptol](https://cryptol.net/) suggests describing a primitive's
  semantics independently of its native implementation.
  [Rust traits](https://doc.rust-lang.org/stable/reference/items/traits.html)
  suggest how several implementations could share an interface.
- [Snarky](https://github.com/o1-labs/snarky) suggests distinguishing
  constraints from the computations that produce witnesses. Shikaku's
  proposed issuer would emit ordinary credential bytes, not a SNARK.
  See [how the same distinction applies to a grant](PROVING.md#two-witnesses-for-a-grant).
- [F*](https://fstar-lang.org/tutorial/book/structure.html) illustrates
  how refinements and effects can express stronger static guarantees.
  In v0.2, nominal types alone say nothing about secrecy or provenance.
- [Lean](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/)
  lets the compiler represent typed expressions directly. The
  [audit guide](AUDIT.md) shows how to inspect the resulting statements,
  replay the proofs, and check exported declarations with Nanoda.
- [NoCompiler](https://github.com/nocompiler-dev/NoCompiler) was a
  reference for organizing a project around a Lean model. Shikaku keeps
  the [model and proofs](../lean/) separate from the [Rust VM](../rust/).
