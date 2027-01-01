# Nested group integration (LEAN-64)

**Stacked delta, not enabled on eef7546.** That base lacks the shared
validator and both isolated prerequisites. Per Factory P-7450, the new
sources live at their destination paths and `scripts/nested-production.patch`
contains only the wiring, moves and updates to prerequisite files. It is not
a runtime patch loader. Apply it in the integrated tree, not on the old
base. Keep #53 → #54 → #55 order; merge neither a duplicate validator nor
a second copy of the probes. Recheck conflicts and gates on the actual pair.

The tested stack is #53 `f48cce46`, #39 `264023d2`, #34 `27b7b63d`.
The older #53 revisions lack `Checker::push_parameter`. Both container and
origin discovery check the constructor prefix in a fresh family universe
scope, pushing each verified parameter before checking the next one. A
short prefix fails before field slicing. Unresolved conversions decline.
Include the #39 visibility change in `examples/recursive/main.rs`, both sets
of probes and all proof registrations.
The new differential runs after enumerations with the full pinned prefix;
the indexed gate still starts in its isolated prefix. From a stack containing
the prerequisites and these new files:

```bash
git apply --check scripts/nested-production.patch
git apply scripts/nested-production.patch
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo build --locked --release
bash scripts/check-release.sh target/release/leanfish
bash scripts/check-nested.sh
bash scripts/check-nested-production.sh
bash scripts/test-kani-concurrency.sh
bash scripts/check-proof.sh
```

The patch moves the shared rules and specialization sources under `src`.
This matters: the frozen release collector copies only `Cargo.toml`,
`Cargo.lock` and `src`. The examples import the same implementation, not
vice versa.

## Private replay

The operator's `319c88f9` includes checked field reduction (P-7259) but
predates the scoped checker API. Per P-7839 keep the baseline untouched.
Apply only #53's `product.rs` diff to a separate control and the candidate.
Verify the helper against `f48cce46`; if the overlay doesn't apply cleanly
or the API differs, stop and request an updated operator stack. The baseline
comparison measures **both** changes; only the control isolates nesting.
Run from the published #58 revision with `FROZEN_493` set to the archive:

```bash
set -euo pipefail
inputs=$PWD/target/operator-inputs
prefix=$inputs/mathlib-9824.ndjson
git rev-parse HEAD
git diff --exit-code HEAD -- src scripts tests
sha256sum scripts/nested-production.patch "$prefix"
work=$(mktemp -d target/nested-trial.XXXXXXXX)
trial=$work/candidate
mkdir "$work/base" "$work/control" "$trial"
cp -R "$inputs"/trial-326/{Cargo.toml,Cargo.lock,src} "$work/base/"
cp -R "$work/base/." "$work/control/"
git diff -U1 e148c69a f48cce46 -- src/kernel/product.rs > "$work/product.patch"
git apply --check --directory="$work/control" "$work/product.patch"
git apply --directory="$work/control" "$work/product.patch"
cp -R "$work/control/." "$trial/"
cp -R "$inputs"/prerequisites/examples "$trial/"
cp -R src/export/inductive/formation "$trial/src/export/inductive/"
git apply --directory="$trial" --include='*/src/*' scripts/nested-production.patch
for arm in "$work/base" "$work/control" "$trial"; do
    cargo build --locked --release --manifest-path "$arm/Cargo.toml" --target-dir "$arm/target"
done
export CARGO_TARGET_DIR=$PWD/$trial/target
base=$work/base/target/release/leanfish
control=$work/control/target/release/leanfish
candidate=$CARGO_TARGET_DIR/release/leanfish
sha256sum "$base" "$control" "$candidate" | tee "$work/releases.sha256"
head -n 9823 "$prefix" > "$work/before.ndjson"
for binary in "$base" "$control"; do
    "$binary" < "$work/before.ndjson"
    status=0
    "$binary" < "$prefix" 2> "$work/reason" || status=$?
    test "$status" = 2
    grep -Fx 'unsupported: nested inductive recursors' "$work/reason"
done
cp -R "$inputs"/trial-326/tests "$trial/"
cp -R "$inputs"/prerequisites/tests "$trial/"
cp tests/fixtures/NestedProduction.lean "$trial/tests/fixtures/"
mkdir "$trial/scripts"
cp scripts/check-nested-production.sh "$trial/scripts/"
export PATH="$inputs/official/bin:$PATH"
bash "$trial/scripts/check-nested-production.sh" "$prefix"
sha256sum --check "$work/releases.sha256"
python3 scripts/check-arena.py "$FROZEN_493" "$base" "$candidate"
python3 scripts/check-arena.py "$FROZEN_493" "$control" "$candidate"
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

After discovering this unindexed closure, check recursor counts against it
before checking telescope length. An extra index contradicts the derived
family even when the telescope ends in an application. With consistent
counts, a short telescope that may require reduction still declines.
Reserve private identities and specialize the whole closure before checking
recursor types and rules. Restore each residual constructor telescope and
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
- AC-2: Compare Tree, Grove, Rose, Diagram, Canopy and Outline with Lean
  4.38.0-rc1 `4b0b4e96`. For each Tree, Outline and Syntax
  recursor, require `Invalid`, release exit 1 and unchanged declarations on
  forged `numIndices`. The shortened Tree telescope must instead exit 2.
  The pinned gate always runs Outline with real Array and List, including
  release rollback checks on all three indices and a forged recursive call.
  Syntax runs the same assertions only with the external prefix (argument
  or `MATHLIB_PREFIX`); Outline does not substitute for that private run.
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

## Replay status

**R-1172: private verification outstanding (P-7831, P-7839, P-7840).**
The wiring patch SHA-256 is
`4294c1158365ee192e6862a414439a2a2dc42f236846f79a7ebfc1a9e973476b`.
On the current #53/#39/#34 stack, formatting, strict Clippy, 189 workspace
tests, the release gate, public pinned differentials, Kani concurrency and
all 52 proof harnesses passed. The source-only
and full builds produced identical release binaries (`cmp`), SHA-256
`fbc8e6d20450f15e2f2af9842aae6651b6251a4379920b60f0c85e3302464750`.
The helper overlay and public differential also passed on `284ae183` with
`59979581`/`ddfeda5f`. Neither tree is trial-326. Running
`leanexport Init -- Lean.Syntax` emits 9739 records; the current stack declines at
`unsupported: expression`. This is not the private 9824-record input.

On the operator VM, record the published commit and release digest from
the recipe above. Report all 493 transitions, errors, the full Mathlib stop
and the paired retired instructions and peak RSS on comparable completed
genuine and synthetic workloads (six controls, 12 alternating samples per
arm). The baseline, private inputs and hardware measurements are unavailable
here. Do not transfer measurements across builds based on verdicts.

## Earlier VM results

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
had the same 16 failures and existing lint issues on both arms of that trial.

P-7666 replayed published `669451bf11a8` on `319c88f9` as `ce6c864f` and
confirmed all 493 decisions and the same Mathlib stop. It did not establish
binary identity with `48907c81` or supply paired performance for `ce6c864f`.
The table is **only** P-7575's isolated VM trial `319c88f9` → `48907c81`,
six controls, 12 alternating observations per arm, not a gate for R-1172.

| Workload | Retired instructions | Peak KiB | Milliseconds |
| --- | ---: | ---: | ---: |
| Genuine | 70,988,264 → 70,947,770 | 4644 → 4764 | 8.0400 → 7.9748 |
| Synthetic | 371,582,605 → 371,278,831.5 | 8448 → 8500 | 39.3735 → 39.4170 |
