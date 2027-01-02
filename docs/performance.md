# What does a check cost?

Separate the cost of reading a stream, the work the kernel performs and
how much of the input it actually checks. A faster decline on a valid file
isn't a faster verification. The examples here use locked builds on x86-64
Linux with Rust 1.100.0. These are local observations, not official Arena results.

## Why share work?

[`Decoder::next_record`](../src/export.rs) reuses its line buffer. The
decoder recognizes common binder records directly and has a general JSON
path for other spellings. This avoids trying many possible record variants
in turn, but means both paths must enforce the same format. The
[stdin tests](../tests/cli.rs) cover reordered and escaped keys, duplicate
fields and malformed suffixes. Parsing remains outside the end-to-end proof.

The kernel [pairs binders](soundness.md#paired-binders) within a
theorem and can [reuse a prefix](soundness.md#binder-prefix-reuse)
between theorems. How much does that second optimization buy? Generate
the [v1.0.0 synthetic streams](../bench/README.md) and run the test-only
counter from the repository root with Bash and Python 3.10 or later:

```sh
mkdir -p bench/out
python3 -B bench/generate.py bench/out > bench/out/manifest.json
for fixture in tests/fixtures/identity.ndjson bench/out/{shared,projections}.ndjson; do
  LEANFISH_DIAGNOSTIC_INPUT=$fixture cargo test --locked --lib prefix_cache_diagnostics -- --ignored --nocapture
done
```

At `33c54438ad98691354c79accf37a49d319593d74`,
[`prefix_cache_diagnostics`](../src/kernel.rs) runs each entire stream
twice, first with zero cache capacity, then with the default. Both walks
still pair binders. The single `propId` theorem needs two domain checks
either way: there's no earlier theorem to reuse. On `shared`, domain
checks fell from 382,976 to 33; on `projections`, from 732,160 to 64.
Each synthetic stream has 16,896 theorems with deliberately repeated
prefixes. `projections` selects hypotheses, not structure fields.

Those counts aren't time, retired instructions or a prediction for Lean
libraries. The cache reserves space even for a single theorem. The counter's
byte figure measures the cache and its backing allocation, not peak process
memory. The expression arena and checked declarations can keep growing.

## Local Arena replay

The [Arena download](https://arena.lean-lang.org/lean-arena-tests.tar.gz)
changes as cases are added. This replay uses the **frozen `cb9adefe`**
copy of `lean-arena-tests.tar.gz`. Set `ARCHIVE` to the file's path and
check it before running the comparison:

```sh
printf '%s  %s\n' 724fa9f521ab5dfe29cae682312253dbb7eb2a58fb99bf2445771cd2145e5d6a "$ARCHIVE" | sha256sum --check
```

If the checksum differs, ask for the `cb9adefe` copy rather than treating
the latest suite as the same workload. For the snapshot at
`61faa1a5388083e8221919538f86070d2e0d1b76`, build that revision and give the
[comparison script](../scripts/check-arena.py) the same binary twice.

```sh
cargo build --release --locked
python3 scripts/check-arena.py "$ARCHIVE" target/release/leanfish target/release/leanfish
```

Count each input once, not once per invocation. Across the 493 files:

- Of 258 labeled good, 172 were accepted and 86 declined.
- Of 235 labeled bad, 128 returned `invalid:`, 29 returned `malformed:`
  and 78 declined. Rejecting malformed data doesn't demonstrate that the
  checker detected a particular typing error.

The labels belong to the runner, never the checker. All 164 declines are
undecided. The most common reason was [recursion on a positive natural
literal](naturals.md) (45 good and 34 bad inputs). The archive omits large
inputs and doesn't include full Mathlib.
A [prefix probe](structures.md#independent-operator-replay) can identify
the first obstacle in a separate Mathlib stream. More parsed records or
published signatures before exit 2 still don't amount to a checked file.

## Comparing revisions

Record the two commits, toolchain, binaries, workload revision and input
digests. Compare complete verdicts first, including wrong or lost decisions,
declines, crashes and timeouts. Run the same controls on both binaries and
keep synthetic streams separate from genuine exports. Report per-workload
sample counts, retired user instructions, elapsed time and peak RSS. If a
counter is unavailable, say so rather than substituting a timing estimate.
The [paired release procedure](../bench/README.md#paired-release-guard)
describes alternating samples and measuring noise. A release comparison
also needs independent runs on the full suite and Mathlib for that exact
pair, alongside the [proof obligations](soundness.md#machine-checked-obligations).

For historical context, the original dispatcher comparison covered
`43df77be5209b6047017b23d5f627f6c9316ffb4` versus
`38dfd371d460b8070575bcff9728d48ab49c7743`. The original samples, rebuild
hashes and separate binder experiments are preserved in Git at
`eef75463ee4932f5950d07bb4b23786732f87c82:docs/performance.md`. Those
measurements don't describe the current release binary.
