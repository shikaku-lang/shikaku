# Changelog

## [Unreleased]

### Added

- Solve Boolean clauses with a dependency-free, allocator-backed fork
  of SMT-Rex. Callers can bound decisions, check returned assignments,
  and request an LRAT refutation for an unsatisfiable problem.
- Parse DIMACS input and produce LRAT text with or without the standard
  library. The optional `std` feature adds streaming proof output.
