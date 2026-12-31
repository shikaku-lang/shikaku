# Which role can supply an update?

[The Update Framework (TUF)](https://theupdateframework.github.io/specification/v1.0.37/)
lets a software update client check which files it can trust. Before
checking a download, the client needs to know whose description of
the file to use. Two teams can sign different descriptions of the
same path.

## How does a client choose a listing?

A *role* defines a set of signing responsibilities. The top-level
targets role can list a file itself or *delegate* responsibility for
some paths to other roles. A child role can delegate in turn.

For a given path, the client checks the parent's own listing first.
If the file is absent, it follows matching delegations in order,
searching each child's subtree before moving on. A *terminating*
delegation closes off later alternatives once the client searches
that subtree. The child can still delegate.

The [Shikaku policy](../examples/tuf.shk) checks a proposed winner
for one fixed tree. It models client decisions from TUF 1.0.37,
sections 4.3-4.6 and 5.1-5.7. The host verifies the metadata and
download. The example covers only part of a client and makes no
conformance claim.

## Two roles list the same file

The top-level targets role delegates to A, then B. A delegates to C.
All three delegations match the path, all metadata is valid, and only
C and B list the file. Suppose the delegation to A is terminating.
Can the client still use C? Can it fall back to B if the download fails?

**C wins.** The client reaches C while searching A's subtree. If the
download fails, B still cannot supply a replacement. Look for the
two facts about A that let the search reach C.

```rust
predicate choose_c(u: Update, a: Delegation, c: Delegation) {
    require a.matches;
    require miss(u, a);
    require hit(u, c);
}
```

`a.matches` puts the path in A's scope. `miss(u, a)` says A's own
listing lacks the file. That second fact requires current, authenticated
metadata. A bad signature tells us nothing about the file's absence.

```rust
predicate miss(u: Update, d: Delegation) {
    require current(u, d);
    require !d.lists;
}
```

## Try the decision

From the repository root:

```sh
(
  cd lean
  lake build
  lake env lean --run Main.lean compile ../examples/tuf.shk ../tuf.shkc
)
cargo run --locked --manifest-path rust/Cargo.toml --example eval -- \
  tuf.shkc --flags true,true,false,true,false,true,true,true,true,false,true,false,true,true,true,true \
  --words 4,1,100,150,110,120,130,7,8,10,10,1,1,3,3,140,2,2,4,4,141,3,2,5,5,142,1,2
```

Expect `allow`. The first two words ask whether to accept a file from C.
Change only those two words and run the last command again:

| First words | Question | Answer |
| --- | --- | --- |
| `4,1` | Can C supply the file? | `allow` |
| `4,2` | Can B supply it instead? | `deny` |
| `5,1` | Do C's two signing keys represent two accounts? | `deny` |

The last two words are the account count and local minimum. Changing
them from `1,2` to `2,2` makes the last answer `allow`. The TUF decision
is unchanged. An operator who requires independent accounts must require
**both** answers for the same file and verified signer set.

## One program, six questions

The trusted caller fixes the question in `word:0` and proposes a role
in `word:1` (A = 0, C = 1, B = 2). Neither selector comes from the
download. The VM answers one Boolean question per call.

| Index | Question | What a true result establishes, given the host facts |
| ---: | --- | --- |
| 0 | `ReplaceTimestamp` | A signed candidate passes the time and version checks for replacement. |
| 1 | `Fresh` | All four top-level expiry times are later than the fixed start. |
| 2 | `Reuse` | One delegated role still satisfies its current parent, snapshot, and expiry checks. |
| 3 | `Select` | The proposed delegate wins the ordered lookup for this path. |
| 4 | `AcceptTarget` | The top-level checks, lookup, and verification of this file all succeed. |
| 5 | `Provision` | The optional local minimum of distinct accounts is positive and met. |

Only `AcceptTarget` can authorize use of the delegated file. The other
questions are useful independently, for example when comparing a client
with a reference decision after a cache lookup. A denial and a VM error
both withhold permission. Keep them distinct when reporting the outcome.

## Follow an update

**Start once (sections 5.1-5.4).** The host fixes the start time, loads
its trusted root, and verifies each successive root against both the old
and new key thresholds. Check expiry on the final root. Record whether
a trusted timestamp existed before root update and whether timestamp or
snapshot keys rotated. A verified rotation requires the host to discard
both trusted timestamp and snapshot metadata. Shikaku never writes them.

Before asking about replacement, the host must verify the candidate
timestamp's signature threshold under the final root. When a previous
timestamp remains trusted, the version comparisons have different
boundaries:

```rust
predicate advances(ts: Timestamp) {
    require ts.previous < ts.candidate;
    require ts.previous_snapshot <= ts.candidate_snapshot;
}
```

Timestamp 7 can advance to 8 while still naming snapshot 10. It cannot
advance to 8 naming snapshot 9. Equal timestamps stop the refresh
normally; an older timestamp is a rollback. Both give `false` for
replacement. The host distinguishes the reasons. First use and rotation
remove the old comparisons, not the signature, positive version, or time
requirements. Replacement is a separate question from using a target.

**Bind metadata to its parent (sections 5.5-5.6).** The host verifies the
top-level chain, including signatures, snapshot version and file bindings,
and retention and nondecreasing versions of prior snapshot entries.
It supplies the four expiry times separately. For each visited delegate,
verify signatures over the signed portion of that document. Count each
verified key ID authorized by the *current parent* at most once. Match
the complete metadata file against the snapshot. Recheck cached bytes
the same way.

```rust
predicate current(u: Update, d: Delegation) {
    require 0 < d.threshold;
    require d.threshold <= d.verified_keys;
    require d.snapshot_bound;
    require 0 < d.version;
    require d.version == d.snapshot_version;
    require u.start < d.expires;
}
```

For example, two keys authorized by A yesterday might yield only one
verified key under A today. At threshold two, the cached copy of C fails
even if its version and hashes still agree. `Reuse` checks one edge;
it assumes an authenticated parent and does not establish reachability.

**Search in order (sections 4.5 and 5.6.7).** A direct top-level hit
preempts every delegate. Otherwise visit A, its child C, then B,
skipping nonmatching subtrees. A matching terminating edge rules out
later alternatives after its own subtree. The last edge B needs no
termination bit. A missing or invalid role on a required path stops
the search. The host handles direct hits, other graph shapes, cycles,
and traversal limits outside this example.

**Verify the file (section 5.7).** The host checks the bytes against
the proposed role's listing for the exact requested path. Shikaku
independently checks whether that role won:

```rust
predicate accept_target(role: Role, u: Update, s: Search,
                        a: Delegation, c: Delegation, b: Delegation) {
    require s.top_level_verified;
    require fresh(u);
    require selected(role, u, s, a, c, b);
    require s.file_verified;
}
```

Use one consistent set of facts for one repository, update, path, and
candidate. The host owns parsing, cryptography, persistence, and any
subsequent use. It must reject malformed input, enforce download limits,
and prevent a different file or trust state from being substituted
between checking and use.

## Supply the facts

The [entry bindings](../examples/tuf.shk) fix the layout. Times are
nonnegative UTC Unix seconds in this example. Versions are positive.
Reject values that cannot be represented exactly in the chosen units
and unsigned 64-bit words.

| Words | Values in order |
| --- | --- |
| 0-1 | Question and proposed role |
| 2-6 | Start, then final root, timestamp, snapshot, and top-level targets expiries |
| 7-10 | Previous and candidate timestamp versions, then the snapshot versions named by each |
| 11-15, 16-20, 21-25 | For A, C, and B respectively: verified key count, parent threshold, role version, version listed in snapshot, expiry |
| 26-27 | Distinct accounts among the verified signers under a trusted, complete provisioning map, then local minimum |

| Flags | Values in order |
| --- | --- |
| 0-2, 3-5 | For A and C respectively: incoming edge matches the path, terminates, role lists the path |
| 6-7 | B matches, B lists |
| 8-9 | Previous timestamp existed, timestamp or snapshot keys rotated |
| 10-12 | Top-level chain verified, top-level targets lists the path, proposed file passes length and hash checks |
| 13-15 | For A, C, and B respectively: the trusted snapshot lists the role and the metadata bytes satisfy its applicable length and hash checks |

The host derives path matches from the parent's authenticated delegation
patterns or path hash prefixes. It checks any lengths and hashes supplied
by the snapshot, enforcing a local download bound when length is absent.
Missing metadata for a matching role is not a miss. Stop the search or
mark that role's snapshot binding false. Never clear a matching edge
just because the child could not be fetched.

The VM evaluates every arm. Supply all 16 flags and 28 words, even for
`Fresh`. Use zero or false for irrelevant fields, including role 0 when
no role is needed. An unvisited role needs no download just to fill
slots. The program uses 546 instructions and at most 21 stack slots.

## Check the example

After compiling, run the [Rust comparisons](../rust/tests/tuf.rs):

```sh
cargo test --locked --manifest-path rust/Cargo.toml --test tuf -- --include-ignored
```

The tests use the actual compiler output, so the Rust-only test suite
skips them until requested. CI compiles and runs them together. An
independent walk computes the first available answer for all 2,048
assignments of the eight lookup flags and three snapshot bindings,
holding other inputs fixed. Separate cases exercise rotation, rollback,
expiry, changing signers, file verification, local policy, and VM errors.
