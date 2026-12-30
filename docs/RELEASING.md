# Releasing the Rust crates

Each new release tag selects one workspace package. The interpreter
is the default member of [the workspace](../rust/Cargo.toml). Its major
and minor versions identify the [language and bytecode](GRAMMAR.md).
The [SAT solver](../rust/shikaku-sat/) and
[superoptimize](../rust/superoptimize/) have their own versions.
The three optimizer crates share an exact version.

## Trusted Publishing

The [publish workflow](../.github/workflows/publish.yml) uses the
`publish` GitHub environment for all five crates. The tag selects the
single package that Cargo publishes.

| Crate and crates.io setup link | GitHub environment | Allowed tags |
| --- | --- | --- |
| [shikaku](https://crates.io/crates/shikaku/settings/new-trusted-publisher) | `publish` | `rust/shikaku/v*` |
| [shikaku-sat](https://crates.io/crates/shikaku-sat/settings/new-trusted-publisher) | `publish` | `rust/shikaku-sat/v*` |
| [superoptimize-core](https://crates.io/crates/superoptimize-core/settings/new-trusted-publisher) | `publish` | `rust/superoptimize-core/v*` |
| [superoptimize-derive](https://crates.io/crates/superoptimize-derive/settings/new-trusted-publisher) | `publish` | `rust/superoptimize-derive/v*` |
| [superoptimize](https://crates.io/crates/superoptimize/settings/new-trusted-publisher) | `publish` | `rust/superoptimize/v*` |

1. In [GitHub environments](https://github.com/shikaku-lang/shikaku/settings/environments),
   check the shared `publish` environment. If it restricts deployment to
   **Selected branches and tags**, include a **Tag** rule for each pattern
   above. A [tag ruleset](https://github.com/shikaku-lang/shikaku/settings/rules)
   can restrict who creates, updates, and deletes release tags.
2. As a crate owner, open the corresponding crates.io setup link above.
   For [Trusted Publishing](https://crates.io/docs/trusted-publishing/),
   choose GitHub, owner `shikaku-lang`, repository `shikaku`, and workflow
   filename `publish.yml`. Set the environment exactly as shown in the table.
   For an existing publisher, check the configuration before adding another.

A [crates.io token](https://github.com/rust-lang/crates.io/blob/18ce7c5c148b2719a4818378d3dc9ae680a829c0/src/controllers/trustpub/tokens/exchange/mod.rs#L180-L243)
covers every crate whose publisher matches the job. The five crates
share this permission even though each workflow run publishes one package.

## Cut a release

Update the selected crate's manifest and its entry in `rust/Cargo.lock`.
Move the corresponding changelog entries from `Unreleased` to a dated
version heading, using the UTC release date. Leave an empty `Unreleased`
heading for the next change.

- For [shikaku](../rust/CHANGELOG.md), update the local interpreter's
  version in `tests/wasm/Cargo.lock` and `tests/superoptimize/Cargo.lock`.
  The latter also pins the published crate whose `Error` type appears
  in the optimizer API. Keep that dependency separate from the local
  interpreter used for testing. Check both drivers from `rust/` and keep
  the changelog's release comparison links current.

  ```sh
  cargo check --locked --manifest-path ../tests/wasm/Cargo.toml
  cargo test --locked --manifest-path ../tests/superoptimize/Cargo.toml
  ```

- For [shikaku-sat](../rust/shikaku-sat/CHANGELOG.md), run the
  [proof replay](../lean/lrat/README.md#replay-and-regenerate).
  Check both licenses and upstream attribution in the archive.

- For [superoptimize](../rust/superoptimize/CHANGELOG.md), update all
  three versions, the dependencies between them, and their entries in
  `tests/superoptimize/Cargo.lock`. Review the
  [proofs](../lean/superoptimize/), [target measurements](../tests/superoptimize/probes/),
  and [BINSEC checks](../tests/superoptimize/binsec/). Check both licenses
  in each archive and the generated `policy.rs` and `checker.rs` in
  `superoptimize-core/src/`. The bytecode listings belong only in
  `tests/superoptimize/`. From `rust/`, verify the three archives together
  before any of the new versions is available on crates.io.

  ```sh
  cargo +stable package --locked -p superoptimize-core -p superoptimize-derive -p superoptimize
  ```

  Release [superoptimize-core](../rust/superoptimize-core/) first, then
  [superoptimize-derive](../rust/superoptimize-derive/), and finally
  [superoptimize](../rust/superoptimize/). Repeat the steps below for
  each package at the same commit. Wait for each dependency to appear in
  the crates.io index before the next dry run and tag.

From `rust/` on a clean checkout, set `package` to the crate being
released. Review the archive and run the publishing checks.

```sh
package=superoptimize
cargo package --locked --list -p "$package"
cargo publish --locked --dry-run --registry crates-io -p "$package"
```

After merging, tag the reviewed commit on `main` with the full Cargo
version. For example, to release `superoptimize` 0.0.2, run

```sh
git tag -s rust/superoptimize/v0.0.2 -m "Release superoptimize v0.0.2"
git push origin refs/tags/rust/superoptimize/v0.0.2
```

The [publish workflow](https://github.com/shikaku-lang/shikaku/actions/workflows/publish.yml)
checks that the commit is on `main`, verifies the tag against the selected
package's version, and dry runs that package. Full CI runs on the tagged
commit, including the machine-code checks for any of the three optimizer crates.
Only the final job can request a short-lived token.

Before retrying an upload, check the published versions of
[shikaku](https://crates.io/crates/shikaku/versions),
[shikaku-sat](https://crates.io/crates/shikaku-sat/versions),
[superoptimize-core](https://crates.io/crates/superoptimize-core/versions),
[superoptimize-derive](https://crates.io/crates/superoptimize-derive/versions), or
[superoptimize](https://crates.io/crates/superoptimize/versions).
Rerun the failed job for a transient failure. Do not move an existing tag.
