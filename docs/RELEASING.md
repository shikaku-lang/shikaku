# Releasing the Rust crates

Each new release tag selects one workspace package. The interpreter
is the default member of [the workspace](../rust/Cargo.toml). Its major
and minor versions identify the [language and bytecode](GRAMMAR.md).
The [SAT solver](../rust/shikaku-sat/) has its own version. The first
releases of the interpreter and solver were published manually.

The [procedural macro](../rust/superoptimize/) also has its own version.
See [the manual release instructions](#publish-superoptimize-manually)
for `superoptimize`. The tag workflow covers only the interpreter and solver.

## One-time setup

Use the same [workflow](../.github/workflows/publish.yml) for the
interpreter and solver. Give each crate its own environment and
matching tag rule.

| Crate and crates.io setup link | GitHub environment | Allowed tags |
| --- | --- | --- |
| [shikaku](https://crates.io/crates/shikaku/settings/new-trusted-publisher) | `publish` | `rust/shikaku/v*` |
| [shikaku-sat](https://crates.io/crates/shikaku-sat/settings/new-trusted-publisher) | `publish-sat` | `rust/shikaku-sat/v*` |

1. In [GitHub environments](https://github.com/shikaku-lang/shikaku/settings/environments),
   create or check the environment for the crate. Under **Deployment
   branches and tags**, select **Selected branches and tags**. Add a
   **Tag** rule with only that crate's pattern. Restrict who can create,
   update, and delete release tags with a [tag ruleset](https://github.com/shikaku-lang/shikaku/settings/rules).
2. As a crate owner, open the corresponding crates.io setup link above.
   For [Trusted Publishing](https://crates.io/docs/trusted-publishing/),
   choose GitHub, owner `shikaku-lang`, repository `shikaku`, and workflow
   filename `publish.yml`. Set the environment exactly as shown in the table.
   For an existing publisher, check the configuration before adding another.

A [crates.io token](https://github.com/rust-lang/crates.io/blob/18ce7c5c148b2719a4818378d3dc9ae680a829c0/src/controllers/trustpub/tokens/exchange/mod.rs#L180-L243)
covers every crate whose publisher matches the job. A blank environment
matches either job. Check both registrations for that broader permission.
The environment rules protect deployment and the tag rules protect who
can select a release commit. No long-lived registry token is needed.

## Cut a release

For the interpreter or solver, update the selected crate's manifest
and its entry in `rust/Cargo.lock`.
Move the corresponding changelog entries from `Unreleased` to a dated
version heading, using the UTC release date. Leave an empty `Unreleased`
heading for the next change.

- For [shikaku](../rust/CHANGELOG.md), update the local interpreter's
  version in `tests/wasm/Cargo.lock` and `tests/superoptimize/Cargo.lock`.
  The latter also contains the published VM used by the macro. Keep
  that dependency separate. Check both drivers from `rust/` and keep
  the changelog's release comparison links current.

  ```sh
  cargo check --locked --manifest-path ../tests/wasm/Cargo.toml
  cargo test --locked --manifest-path ../tests/superoptimize/Cargo.toml
  ```

- For [shikaku-sat](../rust/shikaku-sat/CHANGELOG.md), run the
  [proof replay](../lean/lrat/README.md#replay-and-regenerate).
  Check both licenses and upstream attribution in the archive.

From `rust/`, review the archive and dry run on a clean checkout.
Set `package=shikaku` for an interpreter release.

```sh
package=shikaku-sat
cargo package --locked --list -p "$package"
cargo publish --locked --dry-run --registry crates-io -p "$package"
```

After merging, tag the reviewed commit on `main`. Use the full Cargo
version. This example assumes a future solver release at `0.1.1`.

```sh
git tag -s rust/shikaku-sat/v0.1.1 -m "Release shikaku-sat v0.1.1"
git push origin refs/tags/rust/shikaku-sat/v0.1.1
```

The [publish workflow](https://github.com/shikaku-lang/shikaku/actions/workflows/publish.yml)
checks that the commit is on `main`, verifies the tag against the selected
package's version, and dry runs that package. Full CI runs on the tagged
commit. Only the final job can request a short-lived token. Before retrying
an upload, check the published versions of [shikaku](https://crates.io/crates/shikaku/versions)
or [shikaku-sat](https://crates.io/crates/shikaku-sat/versions). Rerun the
failed job for a transient failure. Do not move an existing tag.

## Publish superoptimize manually

For the first release, check the version in
[`rust/superoptimize/Cargo.toml`](../rust/superoptimize/Cargo.toml),
`rust/Cargo.lock`, and `tests/superoptimize/Cargo.lock`. Date the
[changelog](../rust/superoptimize/CHANGELOG.md) as described above.
Review the [proofs](../tests/superoptimize/), [target measurements](../tests/superoptimize/probes/),
and [BINSEC checks](../tests/superoptimize/binsec/) for the release commit.

From `rust/` on a clean checkout, check that the archive includes both
licenses and the generated `src/checker.rs` and `src/policy.rs` modules.

```sh
cargo package --locked --list -p superoptimize
cargo publish --locked --dry-run --registry crates-io -p superoptimize
```
