# Changelog

## Unreleased

### Added

- Search for equivalent implementations of saturating absolute value and
  consecutive signed right shifts. Choose size or static instruction count
  across seven target profiles, or use `none` to compare the original.
- Filter candidates by a model of secret-dependent control flow and memory
  addresses with `constant_time` and optional `#[public]` inputs.
