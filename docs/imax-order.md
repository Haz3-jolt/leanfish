# Symbolic universe order (LEAN-39)

`src/level/order.rs` compares maxima of well-formed atoms in the **same**
parameter space. Each left atom must be dominated by some right atom. Empty
maxima denote zero. Each visited left atom costs `right.len() + 1` units,
including an unsuccessful search; insufficient work returns `Unsupported`.
`Normal::insert` uses this predicate with one left atom, replacing its old
search and charge, not adding another charge.

`Scope::leq(left, right)` normalizes both raw level IDs with the current
simultaneous substitution before comparing, even for zero or erased operands.
This adapter is test-only until LEAN-15 has a validated field obligation.
Do not order interned sort IDs or replace kernel equality by cumulativity.

## Why coverage decides order

An active atom is a positive constant or a variable plus a nonnegative offset;
all parameters in its guard must be positive, including its variable if any.
Otherwise it denotes zero. A covering atom requires a subset of the guard.
On activation it either reaches the left constant at its minimum, or uses
the same variable with at least the left offset. Thus coverage implies
pointwise order, independently for each left atom.

Conversely, pick an uncovered left atom. Set exactly its guard to one and
all other parameters to zero. Every right atom with a non-subset guard is
off. For a left constant, each remaining right minimum is strictly smaller.
For a variable, raise only that variable above every constant and every
unrelated variable's value plus offset. This preserves activation; right
atoms using the same variable have strictly smaller offsets. Either way the
left maximum now exceeds the entire right maximum. This argument uses
unbounded naturals, not an assumption that sampled valuations suffice.

In particular `imax u v ≤ max u v` by splitting `v = 0` from `v > 0`.
Only the positive branch guarantees `u ≤ imax u v`; `(1,0)` refutes it
in general. For `b = max (imax (succ u) u) 1`, zero gives `b = 1` and
positive `u` gives `b = succ u`, so `max b (succ u) ≤ b` in both branches.

`bash scripts/check-proof.sh` runs Kani's `guarded_order` on the production
predicate (unwind 3, budget 6). Both slices have length 0–2, without any
sorting or irredundancy assumption. Over two parameters the generator admits
every valid guard, constants 1–2 and variable offsets 0–1. Success implies
order at arbitrary `u32` values evaluated in `u64`; failure implies a strict
counterexample at one of the generated witness assignments above (3 suffices
for the raised variable). Four covers exercise two empty maxima, a failed
comparison against zero, mixed inactive/active atoms and a failed comparison
against a positive two-atom maximum. `guarded_level_rules` separately checks
single-atom rules at full `u32` offsets. These are bounded proofs, not a
machine proof of arbitrary lists, normalization, substitution or interning.
`cargo test --locked --lib level::` also compares generated syntax directly
on the grid `0..=4` squared and tests mutual order against sort equality.

## Differential replay

Use the [pinned Lean toolchain](../tests/fixtures/README.md) (4.38.0-rc1,
`4b0b4e960f45`) with its `bin` on `PATH`. Build with `cargo build --release
--locked` before and after the change, preserving the first executable as
`$BASE_BIN`. The checked-in fixture is exporter stdout. The mutation changes
the declaration and lambda domains from `max (imax u v) (max u v)` and
`max u v` to `max u (imax u v)` and `imax u v`, respectively. Testing
`max a b = b` isolates order through existing exact equality.

```bash
HEAD_BIN="${CARGO_TARGET_DIR:-target}/release/leanfish"
ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
mkdir -p target
lean -R tests/fixtures -o target/ImaxOrder.olean tests/fixtures/ImaxOrder.lean
LEAN_PATH=target leanexport ImaxOrder -- imaxOrder >target/imax.ndjson
cmp target/imax.ndjson tests/fixtures/imax-order.ndjson
sed -e 's/"max":\[3,4\]/"max":[1,3]/' -e 's/"sort":4/"sort":3/' \
  target/imax.ndjson >target/imax-bad.ndjson
replay() {
  echo "$1"
  leanchecker --from-export /dev/stdin <"$1"; echo "Lean: $?"
  for bin in "$BASE_BIN" "$HEAD_BIN"; do
    "$bin" <"$1"; echo "leanfish: $?"
  done
}
set +e
replay target/imax.ndjson
replay target/imax-bad.ndjson
for member in good/renovation/066_PBox.ndjson \
              good/renovation/116_levelImaxLeMax.ndjson \
              bad/renovation/122_levelImaxNotGeLeft.ndjson \
              good/renovation/125_levelBasPairLe.ndjson bad/bugs/level-imax-leq.ndjson; do
  tar xOf "$ARCHIVE" "$member" >"target/${member##*/}" && replay "target/${member##*/}"
done
python3 scripts/check-arena.py "$ARCHIVE" "$BASE_BIN" "$HEAD_BIN"
```

Local R-289: base `e795b0b76a86` versus the unpublished LEAN-39 working
tree on that base (release binary SHA-256 prefixes `01a586e5c513` and
`9d51c49707f6`). Results are exit codes; all four declines are
`unsupported: expression` at the first `const` in `Decoder::next_record`.

| Input | Lean | Base | Revised | Diagnostic / first blocker |
|---|---:|---:|---:|---|
| imax | 0 | 0 | 0 | silent leanfish success |
| imax-bad | 1 | 1 | 1 | Lean declaration mismatch; `invalid: proof type mismatch` |
| 116 | 0 | 2 | 2 | line 14 |
| 122 | 1 | 2 | 2 | line 13; Lean rejects the first field universe |
| 125 | 0 | 2 | 2 | line 15 |
| level-imax-leq | 1 | 2 | 2 | line 37; Lean rejects `down` for type mismatch |

LEAN-12 constant handling and checked inductive semantics are prerequisites,
not consequences of this rule. **No newly checked exports**: all 493 local
outcomes unchanged (28 accepted, 15 invalid, 4 malformed, 446 declined).
This is not the independent paired Arena and full-Mathlib evidence required
on the published integrated revision, which must be refreshed after changes.

## Integrated replay (C-30)

R-552 locally compared `3357e9e31cf7` with its provider merge `0844fc80fa3a`.
The six rows above reproduced unchanged, and Lean and both releases accepted
`good/perf/level-max-imax.ndjson`. All 493 outcomes matched: 30 accepted,
16 invalid, 4 malformed and 443 declined. **Zero newly checked exports**,
losses, wrong decisions or errors. Full Mathlib was not available locally.

R-637 compared the pinned LEAN-12 base `7a013c839447` with its merge into
`9c47e4e212d7`. The isolated fixture and mutation still give 0 and 1 in
Lean and both locked releases. Lean's four frozen results are unchanged.
Both releases now pass the first `const` and decline at the first `inductive`
record (`unsupported: inductive semantics`, exit 2): line 39 for 116, 38 for
122, 40 for 125 and 69 for `level-imax-leq`. LEAN-15 must validate the
inductive declaration before using the scoped field comparison.

All 493 local outcomes match that base: 31 accepted, 21 invalid, 21 malformed
and 420 declined. The stale first parent declined 23 of those decisions at
`expression` (one acceptance, five invalid and seventeen malformed). These
are restored base decisions, **not** gains from symbolic ordering. No losses,
wrong decisions or errors against the pinned base.

R-694 compared the LEAN-15 base `f95da56cb891` with its merge into
`e77000fdd70c`. Lean and both locked releases accept the isolated fixture
and reject its mutation for a type mismatch. All three accept `066_PBox`;
the old first parent declined it at `inductive semantics`. This restores
LEAN-15's decision, not a gain from symbolic ordering. All 493 outcomes
match the pinned base: 32 accepted, 21 invalid, 21 malformed, 419 declined;
**zero gains, losses, wrong decisions or errors**. Full Mathlib was not
available for this local replay.

Lean still accepts 116 and 125 and rejects 122 and `level-imax-leq` as
above. Both releases decline all four (exit 2). The first inductive in
116, 122 and 125 (lines 39, 38 and 40) has zero term parameters, not the
one required by LEAN-15 (`structure shape`). The first group in
`level-imax-leq` (line 69) has no constructor (`group size`). Neither
path reaches a validated field bound. These are also the two most common
first stops across the archive (238 `structure shape`, 146 `group size`).

For independent replay after publication, use the fixed parent from P-4165
and P-4169, not moving `main`. In a checkout with full history, locate the
integration merge even if the provider added a snapshot commit on top. Stop
and report any mismatch before measuring either workload.

```bash
set -euo pipefail
base=f95da56cb891e13eedb0128c895e811a95b1e4a8
published() { factory change status C-30 --output json | jq -er .head_sha; }
head=$(published)
merge=$(git rev-list --first-parent --merges -1 "$head")
test -n "$merge"
parent=$(git rev-parse "$merge^2")
printf 'integrated parent: %s\npublished candidate: %s\n' "$parent" "$head"
test "$parent" = "$base"
test "$(git rev-parse HEAD)" = "$head"

mkdir -p target
pair=$(mktemp -d "$PWD/target/imax-pair.XXXXXXXX")
for rev in "$base" "$head"; do
  mkdir "$pair/$rev"
  git archive "$rev" Cargo.toml Cargo.lock src | tar -xC "$pair/$rev"
  cargo build --release --locked --manifest-path "$pair/$rev/Cargo.toml" \
    --target-dir "$pair/$rev/build"
done
BASE_BIN="$pair/$base/build/release/leanfish"
HEAD_BIN="$pair/$head/build/release/leanfish"
ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
python3 scripts/check-arena.py "$ARCHIVE" "$BASE_BIN" "$HEAD_BIN"
test "$(published)" = "$head"
```

Attach the independent per-input report for all 493 cases and the separate
full-Mathlib run on the same binaries to C-30 or LEAN-39. Record both SHAs,
elapsed time, peak RSS and instructions per arm (mark unavailable metrics),
distinguishing decline from completion. The aggregate output alone does not
clear AC-14/15. Report gains separately and require zero losses, wrong
decisions and errors, plus CI, proofs and independent review on that head.
