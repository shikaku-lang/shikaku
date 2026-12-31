# Can a new policy use the installed bindings?

A *binding* tells the host where to put a fact in the input tables
of the virtual machine (VM). The names, types, and bindings in a policy's
[`entry`](GRAMMAR.md#named-policies) describe its input *interface*.

## What survives compilation?

The instructions in a compiled program (`.shkc`) say which slots to
read. The host also needs to know what those slots mean. Two clocks
can both fit in a word. Exchanging them can change the answer while
leaving every load well typed.

The [compiler](../lean/Shikaku/Interface.lean) can also emit an
experimental *interface descriptor* (`.shki`) from the checked entry.
It records even the fields this version of the rule ignores. In the
proposed deployment model, a host could hash the descriptor and
[authenticate the exact program and interface identity together](DEPLOYMENT.md#what-travels-with-a-policy).
This adds no instruction, header field, or dependency to the VM.
The [status example](../rust/examples/status.rs) still requires the
exact program shipped with its bindings.

## Change a lease policy

The [lease policy](../examples/lease.shk) compares two deadlines.
Each lease also names a job. The host binds `x.resource` to `id:3`
and `y.resource` to `id:4`. Try changing one thing at a time.

- Require the leases to name the same job. The program now reads both
  IDs. The interface stays the same. Can the host actually supply both
  IDs if it used to pack only the deadlines?
- Keep the deadline comparison alone and change both `Lease<JobId>`
  parameters to `Lease<WindowId>`. The program still reads just two
  words, but the descriptor now names a different resource type.

## Which changes affect identity?

| Change | Interface identity |
| --- | --- |
| Reorder binding lines, rename a helper, or spell `u64` as `uint<64>` | Same |
| Exchange the two clock slots in [status](../examples/status.shk) | Different |
| Rename a parameter, a field, or its enclosing record type | Different |
| Reverse the selector list in [caveat](../examples/caveat.shk) | Different |
| Replace an exact byte length with the same upper bound, even zero | Different |
| Change a field's width, including an unread field | Different |

## Experimental encoding 1

Compute SHA-256 over the following byte string and use all 32 result
bytes. The first five bytes identify this encoding independently of
the Shikaku release and bytecode format. Encode a checked named entry
before erasing types. Raw bytecode lacks the information to do this.

All tags below are single bytes in hex. Integers are unsigned and
little-endian. A **name** is a one-byte length followed by the 1 to 64
ASCII bytes of a [source identifier](GRAMMAR.md#named-policies),
preserving case. A **list** starts with a two-byte element count.
Concatenate fields in the specified order without padding or terminators.

1. Write `53 48 4b 49 01` and the entry name.
2. Write the list of parameters in ascending lexicographic order of
   their name bytes. Each parameter contributes its name and concrete
   type. References use zero-based positions in this sorted list.
3. Write the list of all bound slots, including unread fields and
   inactive payloads, in ascending order of (table tag, slot index).
   Omit gaps. End the input to the hash here.

Resolve substitutions and aliases first. Encode a type with one tag
and the following data.

| Tag | Meaning | Data |
| --- | --- | --- |
| `00` | `bool` | Empty |
| `01` | `id` | Empty |
| `02` | `uint<N>` | One byte, 1 through 64 bits |
| `03` | `[u8; N]` | Eight bytes for the exact length in bytes |
| `04` | `[u8; 0..=N]` | Eight bytes for the maximum length in bytes |
| `05` | Nominal scalar | Name and full encoding of the underlying ID or unsigned type |
| `06` | Record | Name and list of arguments in application order, including an empty list for a non-generic record |
| `07` | Enum | Name |
| `08` | Natural constant, only as a record argument | Eight bytes for the value |

A record argument is a type or a constant. Include even arguments
unused by the fields. A slot starts with these fields in order.

| Field | Encoding |
| --- | --- |
| Table | `00` flag, `01` word, `02` ID, `03` bytes |
| Slot index | One byte |
| Parameter position | Two bytes |
| Projection count | One byte, 0 through 32 |

For each projection from root to leaf, append its name and the concrete
type reached by that projection. For `c.ExpiresAt`, the projection
names the variant and gives its payload type. Zero projections denote
the enum selector itself. Only then append a list of variant names
in **entry selector order**. A flag selects the first name on true,
the second on false. A word selects by zero-based index.

Use the [frontend limits](GRAMMAR.md#named-policies). Four tables of
256 slots permit at most 1,024 bindings. Every parameter contributes
at least one. Keep the two-byte list counts even for short lists so
256 variants cannot wrap to zero. Reject unresolved types, unsupported
forms, duplicate names within a scope, duplicate paths or slots,
inconsistent storage or selectors, and any value that would truncate.
The host can pin the digest at build time without parsing a remote
descriptor.

The compiler limits this output to 1 MiB (1,048,576 bytes). A nested
record with many leaves repeats the same ancestor types on each path.
The [size test](../lean/CheckInterface.lean) shows how even a small
source can exceed this limit. Only descriptor generation incurs this
limit. It leaves the bytecode and VM budgets unchanged.

## A test vector

The [fingerprint policy](../examples/fingerprint.shk) has one parameter,
`f: FingerprintCheck<64>`. The single argument has tag `08`. Both
slots project one field from parameter zero. The fields end in tags
`03` and `04` followed by lengths 32 and 64. The complete hash input
is 95 bytes, shown in hex.

```text
53 48 4b 49 01 07 6d 61 74 63 68 65 73 01 00 01
66 06 10 46 69 6e 67 65 72 70 72 69 6e 74 43 68
65 63 6b 01 00 08 40 00 00 00 00 00 00 00 02 00
03 00 00 00 01 08 65 78 70 65 63 74 65 64 03 20
00 00 00 00 00 00 00 03 01 00 00 01 09 63 61 6e
64 69 64 61 74 65 04 40 00 00 00 00 00 00 00
```

After `lake build`, run the following from `lean/` on Linux to compare
the output with the test vector. The host computes the digest.

```sh
lake env lean --run CheckInterface.lean
lake env lean --run Main.lean interface ../examples/fingerprint.shk .lake/fingerprint.shki
sha256sum .lake/fingerprint.shki
```

The expected digest in hex is
`dd0b65866f9ca014535944db3390701bbe4cab08f87d490f335e4f92267c1e2f`.

## What the installer must check

1. Authenticate the program, encoding version, digest, audience,
   operation, revision, and validity interval together. Enforce the
   local rules for publisher authority, freshness, and rollback.
   Require the supported version and the digest pinned by the local
   bindings. A digest supplied solely by the candidate proves nothing
   about compatibility with this host.
2. Independently validate the entire program and its resource bounds.
   Check **each load** against the locally permitted slots. A maximum
   index would miss a load from a gap. Require the complete byte
   contract table to match the local one, including unused contracts.
   Reject local destinations that shadow a declared host slot of the
   same sort, even if the decision never loads that slot.
3. Check the packer can supply every required value. For the lease
   update, a packer built for the old loads may emit an empty ID
   table. Reject that update unless the host can supply the actual IDs
   at slots 3 and 4. Never pass padding for a newly required fact.
4. [Install one immutable revision](DEPLOYMENT.md#replace-a-policy-between-requests).
   Check the budgets, coverage, and byte lengths on each invocation.

For marker `03`, [`patterns::Installed::new`](../rust/src/patterns/install.rs)
checks step 2 and the three execution budgets. Build its profile from
the local bindings. For example, if a host declares words 0, 1, and 2
and only grants reads of 0 and 2, put 0 and 2 in `words` and 1 in
`reserved_words`. This excludes captures at all three addresses.
Changing a capture destination can otherwise change which value a word
load sees while leaving the maximum index and cost unchanged.

Supply all byte contracts in slot order and authorize split sources
and body loads separately from those length obligations. An unused
contract still requires a view of the right length on each call.
The installed object borrows the exact program bytes. Keep it with the
corresponding input packer and authenticated revision. The host still
checks identity, metadata, and freshness and supplies the actual facts.

The [checked interface](../lean/Shikaku/Surface/Plan.lean) retains root
and leaf types. [Flattening](../lean/Shikaku/Surface/Schema.lean)
discards intermediate record types. The encoder recovers them from
the declarations in the same source using [record substitution](../lean/Shikaku/Surface/Project.lean).
The [tests](../lean/CheckInterface.lean) check that changing only an
intermediate record name changes the descriptor. Agreement between
independent encoders remains to be checked.

The publisher remains responsible for pairing the rule with its true
interface. The same declared slots can support a different decision,
including a rule that omits a range guard. Review the actual program.
The host must separately agree on units, epochs, and trusted sources.
Neither the descriptor nor the VM can tell which clock it sampled.
