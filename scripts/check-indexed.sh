set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p target/indexed
export LEAN_PATH=target/indexed
lean -R tests/fixtures -o target/indexed/Indexed.olean tests/fixtures/Indexed.lean
leanexport Indexed -- compute Compass.follow HiddenAt > target/indexed/export.ndjson
cmp tests/fixtures/indexed.ndjson target/indexed/export.ndjson
errors=target/indexed/errors
if lean tests/fixtures/BadIndexed.lean > "$errors" 2>&1; then
    echo 'Unexpected success for BadIndexed.lean' >&2
    exit 1
fi
[[ $(grep -c 'error:' "$errors") == 8 ]]
for message in '(kernel) application type mismatch' 'WrongIndex a A' \
    "(kernel) invalid occurrence of datatype 'WrongLevel'" \
    '(kernel) type is incorrectly marked as having large elimination' \
    '(kernel) type is incorrectly marked as K-like: Its constructor has arguments' \
    'TraceAt a b' 'M b h' 'TraceAt.rec seed ⋯ = other' 'Type 1'; do
    grep -F -- "$message" "$errors"
done
cargo test --locked --test indexed
