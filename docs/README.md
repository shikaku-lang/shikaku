# Shikaku documentation

Start with the [grant example](../README.md#try-the-first-proof) to run
one policy, or read the [ShellGuard policy](../examples/status.shikaku)
to see how several predicates fit together.

## The current language

- [Types](TYPES.md) follows a comparison from a field name to an opcode.
  Try changing a job ID to a window ID to see what the compiler catches.
- [Grammar](GRAMMAR.md) specifies both source syntaxes, the v1 byte
  format, and the limits on execution.
- [Design](DESIGN.md) maps the ShellGuard inputs to slots and identifies
  the theorem, test, or caller obligation behind each claim.
- [Audit](AUDIT.md) shows how to inspect the Lean statements, replay
  the proofs, and check them with a second implementation.

## Background and proposals

- [Influences](INFLUENCES.md) starts with Martín Abadi on whose word
  a service should accept, and for what purpose.
- [Parameterized data and predicates](TYPES.md#proposal-parameterized-data-and-predicates)
  considers a shared schema language for Proofbuf and Shikaku.
- [Modes](MODES.md) works through two ways to run one credential rule:
  checking a macaroon and issuing one. Both this and the generics
  proposal are design sketches.

For maintenance, see the [build and test commands](../AGENTS.md#checks)
and the [Rust release process](RELEASING.md).
