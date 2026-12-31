# Embed Shikaku from C

The `ffi` feature lets a C application run scalar Shikaku policies
through the [Rust interpreter](src/lib.rs). The application owns the
bytecode and the input tables. The interpreter borrows both for the
duration of a call.

## How do we read the result?

`shikaku_evaluate` takes a program, the facts to check, and a budget
measured in instructions. The returned `ShikakuDecision` answers two
questions. Did the interpreter finish successfully? If so, did the
policy allow the request? Check `status` before reading `allowed`.

## Check the last tick of a grant

At tick 39 a grant issued at tick 10 for 30 ticks allows the request.
At tick 40 the grant has expired. Both calls should succeed. This
short version of [the C example](examples/grant.c) passes three
words to the [grant policy](../examples/grant.shk) and budgets four
instructions.

```c
#include "shikaku.h"

int may_read(uint64_t now) {
    static const uint8_t grant[] = {'S', 'H', 'K', 1, 2, 0, 2, 1, 2, 2, 12, 0};
    const uint64_t words[] = {10, 30, now};
    const ShikakuFacts facts = {.words = words, .word_count = 3};
    const ShikakuDecision d = shikaku_evaluate(grant, sizeof grant, facts, 4);
    return d.status == SHIKAKU_OK && d.allowed == 1;
}
```

The four instructions load the three words and check the window.
The host supplies the clock. The [Rust VM](src/lib.rs) compares the
age to the lifetime without wrapping the endpoint. The
[generated header](include/shikaku.h) lists the error codes.

| Outcome | `status` | `allowed` |
| --- | --- | --- |
| Grant at tick 39 | `SHIKAKU_OK` | 1 |
| Same grant at tick 40 | `SHIKAKU_OK` | 0 |
| Only two words | `SHIKAKU_MISSING_INPUT` | 0 |
| Budget below four, even with missing words | `SHIKAKU_BUDGET_EXCEEDED` | 0 |

Keep the status for diagnostics. A service should authorize only on
the first combination. A successful validation alone never authorizes.

## Build the library

From `rust/`, build both the static and shared host libraries:

```sh
cargo rustc --locked --lib --release --features ffi,std --crate-type staticlib --crate-type cdylib
```

On Linux, link the static archive and run the example:

```sh
cc -std=c11 -Wall -Wextra -Werror -pedantic -I include examples/grant.c \
  target/release/libshikaku.a -ldl -lpthread -lm -lrt -lutil -o target/grant-c
./target/grant-c
```

Expect `allow`, then `deny`. Other platforms have different native
link requirements. Bindings can also load the shared library. Check
`shikaku_abi_version() == SHIKAKU_ABI_VERSION` before using the other
symbols. The C ABI version is independent of the bytecode marker.
Shikaku v0.2 adds exact sum comparisons, wide literals, and bit tests
without changing either version. Use `shikaku_validate` to check support
for a specific program. A v0.1 library rejects opcodes 13 through 15.

- With neither feature, the ordinary Rust library is `no_std` and
  forbids unsafe code.
- `ffi` adds three exported functions. The crate still uses no
  allocator or standard library. Only [the FFI module](src/ffi.rs)
  permits unsafe code. The header is checked in, so using the crate
  needs neither cbindgen nor a build script.
- `std` independently links Rust's standard runtime, including panic
  handling, for standalone host libraries. A bare-metal application
  can instead link the `ffi` rlib into its final Rust build and supply
  its own [panic handler](https://doc.rust-lang.org/nomicon/panic-handler.html).
  An unexpected panic crossing a non-unwinding C boundary aborts the
  process. Ordinary VM failures are returned as status codes.

## Borrowing and validation

The caller owns all storage. Pass fully initialized descriptors by
value, using a null pointer and zero count for an empty table. Calls
retain no pointers. There is no allocation, opaque program handle, or
destructor. The C ABI revalidates the bytecode on each evaluation;
Rust callers can instead keep a borrowed `Program` across calls.

Call `shikaku_validate` to inspect a policy before supplying facts.
On success it reports the minimum budget, minimum table lengths, and
peak stack depth. Loading only slot 255 requires 256 entries. On
failure every count is zero. Select a trusted program independently:
validation checks structure, not who authorized its use.

| Buffer | Unit of length | Maximum |
| --- | --- | --- |
| Code | Bytes, including the header | 10,244 |
| Flags | Bytes, each exactly 0 or 1 | 256 |
| Words | Aligned, native-endian `uint64_t` elements | 256 |
| IDs | Consecutive 16-byte identifiers | 256 IDs, or 4,096 bytes |

The caller must keep each nonempty buffer readable, initialized, and
unchanged in a single live allocation for the duration of the call.
This includes preventing concurrent mutation or relocation by a
language runtime. Null pointers with nonzero counts, misaligned words,
and excessive counts are rejected before constructing the corresponding
[Rust slice](https://doc.rust-lang.org/core/slice/fn.from_raw_parts.html).
A pointer check cannot discover the actual size or lifetime of a C
allocation. Supply only the counts the storage really supports.

After validating code and budget, the wrapper checks the descriptors
and decodes every supplied flag, even unused ones. Bytes other than 0
and 1 are errors. Only then does the VM read slots. A short table
remains short: missing facts are never replaced with zeros.

## Check the interface

From `rust/`, regenerate the header by omitting `--verify` below.
Review changes to types, layout, symbols, and status codes before
updating any bindings. Reserve the `shikaku_` symbols for one linked
provider. An incompatible change needs a new ABI version.

```sh
cargo install cbindgen --version 0.29.4 --locked
cbindgen --config cbindgen.toml src/ffi.rs --output include/shikaku.h --verify
c++ -std=c++11 -Wall -Wextra -Werror -pedantic -fsyntax-only -x c++ include/shikaku.h
cargo test --locked --features ffi --all-targets
rustup target add thumbv6m-none-eabi
cargo build --locked --lib --features ffi --target thumbv6m-none-eabi
```

After the host build, run the C tests against the shared library on Linux:

```sh
cc -std=c11 -Wall -Wextra -Werror -pedantic -I include tests/ffi.c \
  -Ltarget/release -lshikaku -o target/ffi-c
LD_LIBRARY_PATH=target/release ./target/ffi-c
```

With Miri available, run `cargo +nightly miri test --locked --lib --features ffi`.
The [Rust tests](src/ffi/tests.rs) exercise the pointer boundary; the
[C tests](tests/ffi.c) also check how the compiled caller passes and
receives the records. Neither proves arbitrary foreign callers correct.

## Future work: cryptographic extensions

A binding could eventually use a RustCrypto implementation of ML-DSA
to verify a signature. Two interfaces would serve different purposes:
a host calling a verification function directly and a policy invoking a
bounded verification operation. They could share an implementation.
Neither interface exists in v0.2.

Start with public verification inputs. Specify the algorithm, encoding,
context, maximum sizes, and cost before exposing an operation to a
policy. Keep a malformed request distinct from a completed check that
rejected the signature. A valid signature still leaves the host to
decide whose key to trust and what the signed bytes authorize.
[Issuance](../docs/MODES.md) would require a separate design for signing
authority. Loading the verification library should not grant it.
