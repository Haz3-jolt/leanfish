set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
export LEANFISH_PROJECTIONS="$work/pairs.ndjson"
lean -R tests/fixtures -o "$work/Projections.olean" tests/fixtures/Projections.lean
leanexport Projections -- CargoPair.second RenamedPair.right reduceSecond reduceRight > "$LEANFISH_PROJECTIONS"
grep -q '"githash":"4b0b4e960f459d46bcc702df65fcda065cba602f"' "$LEANFISH_PROJECTIONS"
leanchecker --from-export /dev/stdin < "$LEANFISH_PROJECTIONS"
status=0
lean tests/fixtures/BadProjections.lean > "$work/bad.log" 2>&1 || status=$?
test "$status" = 1
test "$(grep -c 'error: (kernel) invalid projection' "$work/bad.log")" = 3
test_name=export::projection::tests::lean::exported_reductions
cargo test --locked --lib "$test_name" -- --exact --ignored | tee "$work/differential.log"
grep -Fq "test $test_name ... ok" "$work/differential.log"
cargo build --release --locked
export LEANFISH_TEST_BIN="${CARGO_TARGET_DIR:-target}/release/leanfish"
frontier=$(bash scripts/check-structures.sh --frontier "$LEANFISH_PROJECTIONS" "$LEANFISH_TEST_BIN")
grep -F 'accepted_inductive_prefix=' <<< "$frontier"
grep -F 'variant=proj reason=unchecked projection' <<< "$frontier"
leanexport Projections -- CargoPair.second RenamedPair.right > "$work/accessors.ndjson"
leanchecker --from-export "$work/accessors.ndjson"
"$LEANFISH_TEST_BIN" < "$work/accessors.ndjson"
status=0
"$LEANFISH_TEST_BIN" < "$LEANFISH_PROJECTIONS" 2> "$work/decline" || status=$?
test "$status" = 2
grep -Fx 'unsupported: product requires conversion' "$work/decline"
cargo test --locked --test cli projection
