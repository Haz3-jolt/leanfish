# Contributing to Leanfish

Start by [checking a small proof](README.md#check-a-proof). The
[walkthrough](docs/walkthrough.md) shows how to turn it into a failing
example without editing a fixture. A small export that exposes a discrepancy
is useful even if you don't yet know which rule is responsible.

## Build and test

Use x86-64 Linux, Bash, a system linker and Rust 1.100.0 with Cargo, rustfmt
and Clippy, as in [CI](.github/workflows/ci.yml). Run from the repository
root with Cargo's default target directory. These checks don't require Lean:

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked
cargo build --release --locked
bash scripts/check-release.sh target/release/leanfish
```

The last command reruns the [stdin tests](tests/cli.rs) against the actual
release executable. The tests clear the child's environment and set an empty
`PATH`. A passing suite includes deliberate rejections and declines. Ignored
tests aren't passes; some need extra inputs or a reference toolchain.

## Report a failing example

Open an issue with the smallest shareable NDJSON stream that reproduces the
problem, or the Lean source and exact commands to generate it. Keep the
header and referenced records. If you edited the stream, show the edit and
distinguish it from genuine exporter output. Include the Leanfish revision
(`git rev-parse HEAD`), OS and architecture, `rustc -Vv`, build command and,
when relevant, Lean, exporter and format versions.

Give the exact invocation, expected result and why, actual exit status and
both output streams, even if empty. For example, the [wrong-body
variant](docs/walkthrough.md#is-the-last-variable-a-proof-of-the-goal) should
exit 1 with empty stdout and `invalid: proof type mismatch` on stderr.
An exit 2 instead would mean the checker declined to decide it. A crash or
timeout isn't a verdict either.

## Propose a change

Keep a pull request focused on one rule or problem. Explain the old and new
behavior, identify which inputs can now reach acceptance, and update the
[rule and trust boundary](docs/soundness.md) and relevant [guide](docs/README.md).
Include a passing example, a nearby adversarial case and a regression test
for each discrepancy. For a new rule, test what happens just outside its
scope. Preserve the distinction between invalid and unsupported. Never use
external checker output, filenames, hashes or benchmark labels to decide a
proof.

**Agent-authored pull requests are welcome when agents formally verify
their work.** For every behavior change, include a machine-checkable proof
covering the changed implementation. Link the Rust source and proof harness,
state the property, bounds and assumptions, and report the exact verification
command and result on the submitted revision. Identify unverified paths and
close gaps in coverage of the change before requesting merge. Tests, review
and benchmark gains cannot replace a proof.

For prose-only changes, link existing proof evidence for correctness claims.
Run the examples, check links and heading anchors, and render and inspect
changed diagrams at reading width. Report what you ran and anything you
couldn't verify.

## Choose additional checks

**Implementation proofs.** With rustup, Cargo's bin directory on `PATH`,
`flock`, GNU `timeout` and network access for setup, run:

```sh
bash scripts/setup-kani.sh
bash scripts/check-proof.sh
```

[Setup](scripts/setup-kani.sh) installs Kani 0.69.0 under `target/kani`
and uses `target/rustup`. The [runner](scripts/check-proof.sh) checks
individual harnesses, not the entire executable. Compare your result with
the [properties, assumptions and cover goals](docs/soundness.md#machine-checked-obligations).

**Lean differentials.** To regenerate `propId`, follow the
[fixture instructions](tests/fixtures/README.md) with elan and the pinned
Lean 4.38.0-rc1 distribution. After selecting that toolchain, put its `bin`
directory on `PATH` for the [structures](docs/structures.md),
[enumerations](docs/enumerations.md), [indexed families](docs/indexed.md),
[quotient](docs/quotient.md#verification) and [definition unfolding](docs/delta.md#compare-with-lean)
comparisons. These scripts call Lean tools directly, and elan's shims alone
may not expose `leanexport`:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
```

The Rust checks above and these fixture-only runs need neither Lean nor the
`PATH` change. The fixture scripts require Python 3.10 or newer:

```sh
bash scripts/check-structures.sh --fixtures
bash scripts/check-enumerations.sh --fixtures
```

**Performance.** Follow the [benchmark guide](bench/README.md) for the
separate helper workspace and synthetic inputs. Report the measured
revisions, workload, units and sample counts. Check verdicts before comparing
costs. See [how to interpret a local Arena replay](docs/performance.md#local-arena-replay).
