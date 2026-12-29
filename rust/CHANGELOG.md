# Changelog

Notable changes to the `shikaku` crate follow
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## Unreleased

### Added

- Opcode 13 compares an exact sum of two words with a third word for
  equality, strict order, or inclusive order.
- Opcode 14 loads a little-endian word in the range 256 through
  `u64::MAX`. Smaller literals keep their two-byte encoding.
- Opcode 15 checks whether a word contains all or any of the bits
  in a mask. Upgrade interpreters before deploying policies that use
  the new opcodes: v0.1 rejects those policies.
- Use `bytes::Program` for marker `02` programs with borrowed byte
  inputs. Opcodes 16, 17, and 18 load a view, read its length, and
  compare whole views. Pass the byte table and a byte pair budget
  alongside scalar facts and the instruction budget. The original
  `Program` and C API continue to accept only marker `01`.
- Use `patterns::Program` for marker `03` programs that destructure
  byte inputs. Supply a separate byte read budget for integer fields.
  A mismatched pattern returns `RecognitionFailed` before the decision.

### Changed

- The `status` example now uses generated Rust inputs and checks that
  the supplied file matches the embedded status program. Use `eval`
  to run other scalar programs or regenerate the bindings for a new policy.
- Rust and C accept scalar programs up to 10,244 bytes including the header
  (`MAX_PROGRAM_BYTES`). The instruction limit remains 1,024.
  A wide literal counts as one instruction.
- `Program::evaluate` now checks all required input table lengths before
  executing the first instruction. A short table still returns
  `MissingInput`, and an insufficient budget still takes precedence.

## 0.1.1 (2026-12-23)

### Added

- Enable `ffi` to validate and evaluate policies from C without an
  allocator. The [C interface](FFI.md) reports errors separately from
  policy denials and includes a generated header. Enable `std` as well
  to build a standalone host library.
- Kani checks for panics in individual VM instructions at every stack
  depth and during final result extraction.
- A Kani comparison between the VM and generated Rust for every input
  to the fixed ShellGuard status policy.

## 0.1.0 (2026-12-22)

Initial release.
