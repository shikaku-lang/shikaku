# Influences and further reading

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

That distinction shapes the interface. The [ShellGuard example](../examples/status.shikaku)
tests a host-supplied exchange binding, identity, job, and time. An
authenticated exchange alone cannot establish any of the other conditions.
A future credential could itself carry a predicate. Even then, the local
policy would decide what to conclude from its result. Shikaku v1 has no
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
supplies the action attributes. That is a precedent for a host supplying
facts and keeping responsibility for enforcement.

- [Macaroons](https://theory.stanford.edu/~ataly/Papers/macaroons.pdf)
  let a holder add restrictions. The [mode sketch](MODES.md) uses the
  ordered sequence of first-party caveats to connect checking a tag
  with constructing one.
- [Biscuit](https://doc.biscuitsec.org/getting-started/authorization-policies)
  puts Datalog checks in a token while leaving the authorizer in charge
  of the local decision. Shikaku compiles a fixed tree of tests rather
  than computing a closure of derived facts.
- Open Policy Agent's [Rego](https://www.openpolicyagent.org/docs/policy-language)
  makes a useful request interface: a rule can name fields in structured
  input instead of inspecting numbered slots.

## Logic programming, types, and modes

[Mercury](https://www.mercurylang.org/information/doc-release/mercury_ref/Predicate-and-function-type-declarations.html)
separates a predicate's types from its [modes](https://mercurylang.org/information/doc-release/mercury_ref/Predicate-and-function-mode-declarations.html)
and [determinism](https://www.mercurylang.org/information/doc-release/mercury_ref/Determinism-categories.html).
A mode records what the caller supplies and what the procedure produces.
Determinism describes how many solutions are possible on normal return.
See [Compiling two procedures from one credential rule](MODES.md) for
the difference between a producer and an implied check.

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

## Compiling predicates for a small machine

**Ivy.** In [his talk on Ivy](https://www.kouloumos.com/bitcointranscripts.github.io/blockchain-protocol-analysis-security-engineering/2017/2017-01-26-dan-robinson-ivy/),
Dan Robinson of Chain describes contracts as predicates. Compare the
[LockUntil example](https://docs.ivylang.org/bitcoin/language/ExampleContracts.html#lockuntil):
a clause checks a signature and a time constraint. The contract fixes a
key and a time; the caller later supplies a signature. The compiler
translates named checks into [Bitcoin Script](https://docs.ivylang.org/bitcoin/language/BitcoinScript.html).
Shikaku's `require` blocks similarly hide stack manipulation. The host
supplies the clock sample and performs the operation being authorized.

**Pact.** The [Pact 4 computational model](https://pact-language.readthedocs.io/en/latest/pact-reference.html#turing-incomplete)
rejects recursion before execution and describes inlining resolved
functions. It still permits `map`, `filter`, and `fold` over finite lists.
Shikaku v1 has no list operations. It expands named predicates and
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

## Data and proof tools

- **Veriform and Proofbuf** motivate sharing data declarations between
  schemas and policies. The [LangSec recognizer pattern](https://langsec.org/papers/curing-the-vulnerable-parser.pdf)
  puts full recognition before processing. [Serde](https://serde.rs/derive.html)
  illustrates generating codecs from declarations, and [nom](https://docs.rs/nom/latest/nom/)
  illustrates composing small parsers. None is a v1 runtime dependency.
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
- [F*](https://fstar-lang.org/tutorial/book/structure.html) illustrates
  how refinements and effects can express stronger static guarantees.
  In v1, nominal types alone say nothing about secrecy or provenance.
- [Lean](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/)
  lets the compiler represent typed expressions directly. The
  [audit guide](AUDIT.md) shows how to inspect the resulting statements,
  replay the proofs, and check exported declarations with Nanoda.
- [NoCompiler](https://github.com/nocompiler-dev/NoCompiler) was a
  reference for organizing a project around a Lean model. Shikaku keeps
  the [model and proofs](../lean/) separate from the [Rust VM](../rust/).
