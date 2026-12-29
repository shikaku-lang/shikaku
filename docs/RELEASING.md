# Releasing the Rust crates

The workspace in `rust/` has two independent packages. The interpreter
is the default member. Its release workflow selects only `shikaku`.

## SAT solver

The [solver](../rust/shikaku-sat/) has its own version and
[changelog](../rust/shikaku-sat/CHANGELOG.md). Its version has no
effect on the policy language or bytecode. For its first manual release,
review the contents and dry run from `rust/` on a clean checkout.

```sh
cargo package --locked -p shikaku-sat --list
cargo publish --locked -p shikaku-sat --dry-run --registry crates-io
```

Check both licenses and the upstream attribution in the packaged README.
Run the [proof replay](../lean/lrat/README.md#replay-and-regenerate).
The interpreter's tag does not publish this package.

## Interpreter

Each new `rust/shikaku/v<VERSION>` tag publishes the `shikaku` crate from
[`rust/`](../rust/). Use the full Cargo version for the tag. The
[language and bytecode](GRAMMAR.md) follow the crate's major and minor
versions. For example, `0.1.0` and `0.1.1` both correspond to Shikaku
v0.1. The first release, `0.1.0`, was published manually.

## One-time setup

1. Create a [GitHub environment](https://github.com/shikaku-lang/shikaku/settings/environments)
   named `publish`. Under **Deployment branches and tags**, select
   **Selected branches and tags** and add a **Tag** rule for
   `rust/shikaku/v*`. Limit who can create, update, and delete those tags
   using a [tag ruleset](https://github.com/shikaku-lang/shikaku/settings/rules).
2. As a crate owner, [add a trusted publisher](https://crates.io/crates/shikaku/settings/new-trusted-publisher)
   on crates.io using the values below. The workflow lookup uses a public
   URL. For a private repository, check [publish.yml](../.github/workflows/publish.yml)
   while signed in if the form reports that it cannot find the file.

| Field | Value |
| --- | --- |
| Publisher | GitHub |
| Repository owner | `shikaku-lang` |
| Repository name | `shikaku` |
| Workflow filename | `publish.yml` |
| Environment name | `publish` |

The environment name must match in both places. This setup requires a
GitHub plan that supports environments for the repository. No crates.io
API token needs to be stored in GitHub.

## Cut a release

Update `rust/Cargo.toml` and the `shikaku` entry in both `rust/Cargo.lock`
and `tests/wasm/Cargo.lock`. The Wasm test driver depends on the local
crate, and CI builds it with `--locked`. From `rust/`, check the driver,
review the archive contents, and verify that Cargo can build the package:

```sh
cargo check --locked --manifest-path ../tests/wasm/Cargo.toml
cargo package --locked --list
cargo publish --locked --dry-run --registry crates-io
```

In the release PR, move the entries under `Unreleased` in the
[crate changelog](../rust/CHANGELOG.md) to a new `## [VERSION] - YYYY-MM-DD`
heading. Use the full Cargo version and the UTC release date. Leave an
empty `Unreleased` heading at the top. Link the release to the comparison
between the previous and new tags, and update the `Unreleased` link to
compare the new tag with `main`.

After merging, tag the reviewed commit on `main`. For example, if the
manifest version is `0.1.1` and the checkout is at that commit:

```sh
git tag -s rust/shikaku/v0.1.1 -m "Release shikaku v0.1.1"
git push origin refs/tags/rust/shikaku/v0.1.1
```

The [publish workflow](https://github.com/shikaku-lang/shikaku/actions/workflows/publish.yml)
checks the tag against Cargo metadata, checks that the commit is on
`main`, and runs a dry run. It then runs the full Lean and Rust CI suite
on the tagged commit. Only the final job can request a short-lived
crates.io token. Check the [published versions](https://crates.io/crates/shikaku/versions)
before retrying a failed upload. Rerun the failed job for a transient
failure. Do not move an existing tag.
