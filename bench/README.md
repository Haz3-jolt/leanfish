# leanfish local proof workload v1.0.0

These are synthetic [Lean export records (§28.1)](https://lean-lang.org/doc/reference/latest/External-Kernels/)
in NDJSON 3.2.0, constructed directly by `generate.py`. They are not output
from Lean, the genuine integration fixture, a proof of soundness, Mathlib
coverage or an Arena result. Keep results private. No external checker,
corpus name, digest or expected verdict belongs in the kernel.

From the repository root on Linux (Python 3.10+, GNU `/usr/bin/time`, optional
`perf`; Rust and Cargo for the test double). The helper has its own Cargo
workspace and lockfile. Root workspace checks skip it, so run these checks
explicitly before the Python tests, which build the helper through Cargo:

```sh
cargo fmt --manifest-path bench/Cargo.toml --all -- --check
cargo clippy --manifest-path bench/Cargo.toml --locked --offline --workspace --all-targets -- -D warnings
cargo test --manifest-path bench/Cargo.toml --locked --offline --workspace
python3 -B -m unittest discover -s bench -v
mkdir -p bench/out
python3 -B bench/generate.py bench/out > bench/out/manifest.json
sha256sum bench/out/manifest.json
```

The corpus SHA-256 is `25aca31c52fc9a024b2717d5062696139eb1c5744e2d469d35be7c77be45a1f8`.
Hash the manifest bytes including the final LF: sorted compact JSON keys,
ordered cases with name, expected exit and SHA-256 of each exact `.ndjson`
stream. Version and re-pin any change; never compare across digests. Keep
generated files out of Git. The runner regenerates in a private temporary
directory and checks the pin, not a candidate-supplied manifest.

## Proof construction

For each `n = 1..32`, build one proof for each of the `n` hypotheses, using
the same domains for products and lambdas. Indices count from the innermost
binder starting at zero. Intern terms per stream. Each family has 528 proof
roots, each referenced by 32 distinctly named theorems (16,896 per stream).

- `projections` (exit 0): alternate `Pᵢ : Prop, hᵢ : Pᵢ` at depths 2–64.
  For choice `k` from the end, return variable `2k` at type `2k+1`.
- `shared` (exit 0): one `P : Prop`, then `n` hypotheses of `P` at depths
  2–33. Return variable `k` at type `n`.
- `wrong` (exit 1): after a valid projection, require the newer proposition
  but return the older hypothesis in a two-pair context.
- `scope` (exit 1): reuse variable 4 checked at depth 6, now out of scope
  at depth 4.
- `axiom` (exit 2): append an unsupported axiom of type `Prop` after a valid theorem.

The tests reconstruct binder positions independently from the records, check
sharing and the deliberate errors, and run a scripted Rust process **only**
to test the harness. No double provides a checker score.

## Sampling

After the [release build](../README.md#check-a-proof), pass the executable path:

```sh
python3 -B bench/run.py target/release/leanfish --samples 10 > bench/out/release.json
```

Each invocation receives one complete stream on stdin, no arguments. First
gate **every** stream for **every** binary. Then each sample runs both valid
streams once each per metric, in manifest order, as fresh processes. Controls,
generation, hashing, preflight, compilation and profiling are not scored.
All measured invocations must still exit 0. A wrong exit, crash, 60-second
invocation timeout, nonpositive sample count or missing required measurement
fails the run without a partial JSON report. Check the runner exit status.

Stdout is one JSON object with `corpus`, `corpus_sha256`, `checkers` (paths,
binary SHA-256 and observed preflight `verdicts` by stream), `counter` and
ordered `samples`. Each sample identifies
`side` and zero-based `pair`, includes `raw` by valid stream, and reports:

- `instructions_u`: sum of retired user instructions from unscaled
  `perf stat -e instructions:u`, not normalized by bytes or declarations.
- `elapsed_ns`: sum of monotonic wall times in nanoseconds including process
  startup and the GNU time wrapper, without perf.
- `peak_rss_kib`: maximum checker high-water RSS in KiB from GNU time `%M`
  during the wall runs.

The separate instruction pass runs only if an unprivileged probe returns one
usable full-coverage count. Otherwise `counter` is `unavailable` and **all**
instruction fields are `null`, never zero or estimates. If the probe succeeds,
even one missing, ambiguous or partial count aborts. Never adjust permissions.

## Paired release guard

Use one trusted copy of `bench/` outside the builds. Record its revision, both
checker revisions, lockfiles, `rustc -Vv`, target, profile, flags, CPU, OS and
tool versions. On the same quiet host and toolchain, use identical environment
and flags in each clean checkout. For example, with `BASE` and `HEAD` pointing
to those roots and the same `RUSTFLAGS` (empty here). Run
[Kani setup](../CONTRIBUTING.md#choose-additional-checks) in each tree first:

```sh
set -eu
export RUSTFLAGS=''
unset CARGO_TARGET_DIR
for tree in "$BASE" "$HEAD"; do
  (cd "$tree" && cargo fmt --all -- --check &&
    cargo clippy --locked --workspace --all-targets -- -D warnings &&
    cargo test --locked --workspace && bash scripts/check-proof.sh &&
    cargo build --release --locked && bash scripts/check-release.sh target/release/leanfish)
done
mkdir -p bench/out
for batch in 1 2; do
  python3 -B bench/run.py "$BASE/target/release/leanfish" \
    --head "$HEAD/target/release/leanfish" --samples 10 > "bench/out/pair-$batch.json"
done
```

Keep both raw reports. Pair by `pair` (base/head then head/base alternately).
Require identical trusted inputs, flags, counter availability and correct
verdicts. Review the checked rules, coverage, proof obligations, assumptions
and release path for regressions; passing a weakened suite is not enough.
Use whole-workload instructions as primary, or elapsed time **only as a local
signal** when unavailable on both. Predeclare the noise floor using unchanged
base/base pairs. Require a median paired reduction beyond that floor and
at least 9 of 10 improving pairs in **each** batch. Report time and RSS
separately; investigate regressions rather than hiding them in a composite.
Reject incomplete, mixed, noisy or losing results. The runner never awards a win.

Profile separately from scored builds, then try one change justified by
the profile. The [performance notes](../docs/performance.md) show an example
of measuring the effect of one optimization without mistaking fewer domain
checks for a wall-clock speedup.
