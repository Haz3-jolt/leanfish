# Nested group integration (LEAN-64)

**Stacked delta, not enabled on eef7546.** That base lacks the shared
validator and both isolated prerequisites. Per Factory P-7450, the new
sources live at their destination paths and `scripts/nested-production.patch`
contains only the wiring, moves and updates to prerequisite files. It is not
a runtime patch loader. Apply it in the integrated tree, not on the old
base. Keep #53 → #54 → #55 order; merge neither a duplicate validator nor
a second copy of the probes. Recheck conflicts and gates on the actual pair.

The coherent test stack used #53 `284ae183`, #39 `59979581` (including the
visibility change in `examples/recursive/main.rs`) and #34 `ddfeda5f`,
retaining both sets of probe tests and proof registrations. From a stack
containing those prerequisites and these new files:

```bash
git apply --check scripts/nested-production.patch
git apply scripts/nested-production.patch
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
bash scripts/check-nested.sh
bash scripts/check-nested-production.sh
bash scripts/test-kani-concurrency.sh
bash scripts/check-proof.sh
```

The patch moves the shared rules and specialization sources under `src`.
This matters: the frozen release collector copies only `Cargo.toml`,
`Cargo.lock` and `src`. The examples import the same implementation, not
vice versa. For the operator's private trial-326, which already includes
the checked field reduction from P-7259 but only intermediate test scripts,
the following reproduces the source-only build in an ignored directory:

```bash
set -euo pipefail
inputs=$PWD/target/operator-inputs
trial=$(mktemp -d target/nested-trial.XXXXXXXX)
cp -R "$inputs"/trial-326/{Cargo.toml,Cargo.lock,src} "$trial/"
cp -R "$inputs"/prerequisites/examples "$trial/"
cp -R src/export/inductive/formation "$trial/src/export/inductive/"
git apply --directory="$trial" --include='*/src/*' scripts/nested-production.patch
export CARGO_TARGET_DIR=$PWD/$trial/target
cargo build --locked --release --manifest-path "$trial/Cargo.toml"
cp -R "$inputs"/trial-326/tests "$trial/"
cp -R "$inputs"/prerequisites/tests "$trial/"
cp tests/fixtures/NestedProduction.lean "$trial/tests/fixtures/"
mkdir "$trial/scripts"
cp scripts/check-nested-production.sh "$trial/scripts/"
export PATH="$inputs/official/bin:$PATH"
bash "$trial/scripts/check-nested-production.sh" "$inputs/mathlib-9824.ndjson"
```

## Checked fragment

One unindexed, safe, large-eliminating data family with zero to two type
parameters, in `Type` or `Type u`. The parameters and result have the same
sort. Walk constructor types in declared order. A nested occurrence uses
one recursive argument, fully applied to the origin parameters in order;
other arguments must be origin parameters. Check the level instance before
encoding the single base level and its successor as tokens 0 and 1. No
cumulativity or cross-universe coercion is assumed.

Only earlier checked single families supply container signatures and
ordered constructors. Require one or two uniform parameters, no indices,
and fields that are parameters or uniform applications to all parameters.
Follow those applications transitively, including nonrecursive wrappers.
The classifier checks the lifted argument spine and eligible slot. Repeated
uses share a specialization; distinct prefixes of the same container,
negative or unresolved uses, nested mutual blocks, and more general Pi or
index substitutions are not admitted. Limits include eight containers,
eight constructors and fields per container, 64 origin constructors,
and the existing specialization, traversal and product budgets.

Reserve private identities and specialize the whole closure before
checking any recursor. Restore each residual constructor telescope and
require a forward round trip. Recheck these constructors with the same
formation, positivity and universe checks as the origin. The schema strips
only checked field variables from constructed majors, then compares the
restored prefix with origin parameters relocated past intervening binders.
The normal eliminator check verifies every motive, minor, hypothesis and
ordered computation rule, including levels and the operand of each call.
Canonical recursor names locate candidates; neither spelling, physical
order, exported counts nor an exported auxiliary type is evidence.

Temporary expressions are truncated on success and error. Only original
signatures, original constructor metadata and validated recursor signatures
survive; the existing checked group preflights every name before publication.
Auxiliary recursors receive **no** ordinary iota descriptor: the original
container's parameters are not the recursor's parameter prefix. This checks
declarations, not general nested computation or all of Lean's kernel.

## Verification

- AC-1: Verify uniformity, restored prefixes, relocation, recursive calls,
  complete rules and rollback including a collision at the last auxiliary.
  Test: `cargo test --locked --lib export::inductive::formation::nested::tests`
- AC-2: Compare Tree, Grove, Rose, Diagram and Canopy with Lean 4.38.0-rc1
  `4b0b4e96`; both checkers reject altered calls. The external prefix also
  checks Syntax and failed-group rollback without committing the input.
  Test: `bash scripts/check-nested-production.sh "$MATHLIB_PREFIX"`
- AC-3: Replay both release binaries, failing on lost decisions, wrong
  verdicts or errors. Require the paired VM coverage, full Mathlib and
  performance gates separately, not a synthetic score for a prefix.
  Test: `python3 scripts/check-arena.py "$FROZEN_493" "$BASE" "$HEAD"`

The two new Kani harnesses check the actual two-field prefix peeling
operation (arbitrary operands, ordered slots at depth ≤12) and arena rollback
with two temporary nodes on either return path. They complement the existing
classifier, private identity, lifting, inverse and schema harnesses, not an
unbounded proof of traversal, publication, typing or soundness.

## Measured results

The trial release accepted through Mathlib record 9823 and declined record
9824 at nested recursors. With the delta, `Lean.Syntax` checks with two
auxiliaries (Array then List), three recursors, three motives and seven
minors each. The unchanged input stores `rec_2` first. The operator's full
Mathlib replay (P-7569, P-7575) checked through record 11085, then declined
`_private.Init.Prelude.0.isValidChar_UInt32` at 11086, expression 8852,
**work budget**. This is not a full Mathlib acceptance.

On the 493 frozen inputs (`cb9adefe`), the locked integrated release went
from 178 to 182 valid accepts and 148 to 150 invalid rejections: 326 → 332
correct, 167 → 161 declines, no wrong verdicts, errors or losses. Gains:
`nested-empty-container`, `099_NTree`, `101_NBTree`, `102_NBProj`,
`nested-rec-hijack` and `103_NBEta`. On #53 alone the pair was 200 → 204,
also without losses or wrong verdicts. Do not attribute the integration
stack's other gains to this change. The lab checkout's intermediate tests
have the same 16 failures and existing lint issues on both arms; the
coherent #53 stack passes formatting, strict Clippy and 186 workspace tests.

Operator P-7575, isolated VM trial `319c88f9` → `48907c81`, six controls,
12 alternating observations per arm. These are integration measurements,
not an exact final merge-head gate or a claim of a speedup.

| Workload | Retired instructions | Peak KiB | Milliseconds |
| --- | ---: | ---: | ---: |
| Genuine | 70,988,264 → 70,947,770 | 4644 → 4764 | 8.0400 → 7.9748 |
| Synthetic | 371,582,605 → 371,278,831.5 | 8448 → 8500 | 39.3735 → 39.4170 |
