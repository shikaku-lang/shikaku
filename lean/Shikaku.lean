import Shikaku.Agreement
import Shikaku.Aot
import Shikaku.Bindings
import Shikaku.ByteCorrect
import Shikaku.ByteFrontend
import Shikaku.Bytes
import Shikaku.Caveat
import Shikaku.Frontend
import Shikaku.Grant
import Shikaku.Interface
import Shikaku.Lease
import Shikaku.PatternProof
import Shikaku.Preparation
import Shikaku.Quota
import Shikaku.Rust
import Shikaku.ScalarWitness
import Shikaku.Scheduling
import Shikaku.Status
import Shikaku.Validation
import Shikaku.Wasm
import Shikaku.Widths

/-!
# Shikaku for a Rust reader

`import Shikaku` brings both the executable definitions and the theorems
about them into scope. Try the commands in [Reading Lean](../docs/LEAN.md).
The names below give several ways to explore the language.

* Start with an answer you can compute. [Time](Shikaku/Time.lean) defines
  `validAt64`. [Grant](Shikaku/Grant.lean) ties the corresponding interval
  to the bytes that the [Rust VM](../rust/src/lib.rs) consumes.
  [Quota](Shikaku/Quota.lean) reuses that proof to check an exact sum
  without computing it in a word.
* Start with a file. [Main](Main.lean) calls `compileProgram` in
  [ByteFrontend](Shikaku/ByteFrontend.lean). For the scalar path, follow
  [Frontend](Shikaku/Frontend.lean) through `parse` to the typed tree
  and `assemble` to the bytes. [Validation](Shikaku/Validation.lean)
  explains how to check even bytes that never went through this compiler.
  [Preparation](Shikaku/Preparation.lean) adds finite host tables and
  proves exactly when every requested input is available.
  [Scheduling](Shikaku/Scheduling.lean) checks when a different evaluation
  order preserves both the decision and the required inputs.
  [Rust](Shikaku/Rust.lean) prints a standalone function after
  [specialization](Shikaku/Specialize.lean) removes the instruction loop.
  [Bindings](Shikaku/Bindings.lean) also uses the named entry to keep
  `Tick` and `Timestamp` distinct when constructing the input tables.
  [Aot](Shikaku/Aot.lean) emits a named Rust method that reads the
  same fields directly, without constructing tables or shipping bytecode.
  [Wasm](Shikaku/Wasm.lean) compiles the same tree to a binary module.
* Start with a type. [Inference](Shikaku/Surface/Infer.lean) checks
  that two leases agree on a resource type. [Lease](Shikaku/Lease.lean)
  shows why only their deadlines need to reach the VM. [Widths](Shikaku/Widths.lean)
  proves that an entry can check narrow counters without changing the
  meaning of the mathematical sum.
  [Bytes](Shikaku/Bytes.lean) models exact and bounded byte inputs.
  [ByteCompile](Shikaku/ByteCompile.lean) lowers a checked
  [plan](Shikaku/Surface/Plan.lean) to marker 02. [ByteVM](Shikaku/ByteVM.lean)
  checks the file before admitting any inputs. [Interface](Shikaku/Interface.lean)
  encodes the nominal identities absent from the bytecode formats.
  [PatternVM](Shikaku/PatternVM.lean) adds recognition before the
  decision. [Agreement](Shikaku/Agreement.lean) keeps the names of
  captured integers beside the program for exhaustive Rust tests.
  [PatternProof](Shikaku/PatternProof.lean) relates field
  extraction to the original bit-level model. [PatternKeys](Shikaku/PatternKeys.lean)
  checks the captured views against their inferred contracts.
  [ByteLower](Shikaku/ByteLower.lean) recovers the scalar instructions
  for the specialized expression. [ByteCorrect](Shikaku/ByteCorrect.lean)
  compares the file's entire result with the checked entry.
* Start with a missing output. [Compiler](Shikaku/Compiler.lean)
  constructs instructions from rules for each typed expression. Check
  the stack effect and uniqueness first. [ScalarReference](Shikaku/ScalarReference.lean)
  compares the instructions with the previous emitter. [ScalarWitness](Shikaku/ScalarWitness.lean)
  extends the comparison to scalar files and diagnostics.
* Start with a choice. [Caveat](Shikaku/Caveat.lean) uses the
  [selector proof](Shikaku/Surface/Selector.lean) to show why the
  inactive payload cannot change a decision.
* Start with a requirement. [Reference](Shikaku/Reference.lean) defines
  `ShellGuard.allowed` without mentioning a VM. [Status](Shikaku/Status.lean)
  connects one fixed program to that decision and then to what a reader
  can observe across a history of requests.

[Check](Check.lean) compares actual files and examples. [Audit](Audit.lean)
inspects proof dependencies. The [three Rust workflows](../docs/THREE-WAYS.md)
show how to use the result and which claims still need a Rust check.
-/
