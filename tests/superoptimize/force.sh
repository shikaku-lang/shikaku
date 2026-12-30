#!/usr/bin/env bash
# Run from any directory. Keep synthetic prices and all build products
# in a fresh tree. The real attribute and both checkers stay unchanged.
set -euo pipefail
cd "$(dirname "$0")/../.."
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
stage=$(cd "$stage" && pwd)
tar --exclude=target --exclude=rust/superoptimize-core/src/search.rs -cf - rust tests/superoptimize |
  tar -C "$stage" -xf -
export SUPEROPTIMIZE_STAGE="$stage" SUPEROPTIMIZE_TARGETS="${*:?pass one or more measured triples}"
export LLVM_OBJDUMP="${LLVM_OBJDUMP:-$(rustc --print target-libdir)/../bin/llvm-objdump}"
export CARGO_TARGET_DIR="$stage/target"
cargo test --locked --manifest-path rust/Cargo.toml -p superoptimize-core --lib \
  every_attributed_recipe -- --ignored --nocapture
# A stale Cargo test filter can report success after running zero tests.
test -s "$stage/checked"
