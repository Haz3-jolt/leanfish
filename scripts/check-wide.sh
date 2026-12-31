set -euo pipefail
cd "$(dirname "$0")/.."
archive=${1:?usage: bash scripts/check-wide.sh ARENA_ARCHIVE}
bin=$(lean --print-prefix)/bin
[[ $("$bin/lean" --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
"$bin/lean" --version
git rev-parse HEAD
cargo build --locked --release
export LEANFISH_TEST_BIN="${CARGO_TARGET_DIR:-target}/release/leanfish"
export LEANFISH_TEST_LEANCHECKER="$bin/leanchecker"
out=target/wide
mkdir -p "$out"
cargo test --locked --release --test cli wide::wide_universe_domains -- --exact --nocapture \
    2>&1 | tee "$out/domains.log"
[[ $(grep -c 'Lean default kernel accepts the solution' "$out/domains.log") == 5 ]]
[[ $(grep -c 'Lean default kernel rejects the solution' "$out/domains.log") == 9 ]]

tar xOf "$archive" good/perf/level-max-imax.ndjson > "$out/original.ndjson"
sed '0,/"imax"/s/"imax"/"max"/' "$out/original.ndjson" > "$out/mutated.ndjson"
"$LEANFISH_TEST_BIN" < "$out/original.ndjson"
"$LEANFISH_TEST_LEANCHECKER" --from-export /dev/stdin < "$out/original.ndjson"
rust=0
lean=0
"$LEANFISH_TEST_BIN" < "$out/mutated.ndjson" 2> "$out/rust.log" || rust=$?
"$LEANFISH_TEST_LEANCHECKER" --from-export /dev/stdin < "$out/mutated.ndjson" > "$out/lean.log" 2>&1 || lean=$?
[[ $rust == 1 && $lean == 1 ]]
grep -Fx 'invalid: definition type mismatch' "$out/rust.log"
grep -F 'declaration type mismatch' "$out/lean.log"
