set -euo pipefail
cd "$(dirname "$0")/.."
archive=${1:-/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lean --version | grep -F '4b0b4e960f459d46bcc702df65fcda065cba602f'
lean -R tests/fixtures -o "$work/RecursiveOccurrence.olean" tests/fixtures/RecursiveOccurrence.lean
for family in Branch Sprout Grove; do
    LEAN_PATH="$work" leanexport RecursiveOccurrence -- "$family" >"$work/$family.ndjson"
    cmp "tests/fixtures/$family.ndjson" "$work/$family.ndjson"
done
if lean tests/fixtures/BadRecursiveOccurrence.lean >"$work/negative.log" 2>&1; then
    echo 'expected Lean positivity rejection' >&2
    exit 1
fi
grep -F "'Branch.node' has a non positive occurrence" "$work/negative.log"
sed 's/"body":7,"name":11,"type":3/"body":6,"name":11,"type":4/' \
    "$work/Branch.ndjson" >"$work/negative.ndjson"

cargo build --locked --release --bin leanfish --example recursive
release=${CARGO_TARGET_DIR:-target}/release
probe=$release/examples/recursive
expect() {
    local code=0
    "$1" <"$2" >"$work/stdout" 2>"$work/stderr" || code=$?
    printf '%s %s: %s %s\n' "${1##*/}" "${2##*/}" "$code" "$(cat "$work/stderr")"
    [[ $code == "$3" && $(cat "$work/stderr") == "$4" ]]
}
expect "$probe" "$work/Branch.ndjson" 0 'prerequisite only: 1 groups, 0 folds'
expect "$probe" "$work/Grove.ndjson" 0 'prerequisite only: 1 groups, 0 folds'
expect "$probe" "$work/Sprout.ndjson" 2 'unsupported: indexed or nested inductive'
expect "$probe" "$work/negative.ndjson" 1 'invalid: negative recursive occurrence'
cargo test --locked --test recursive_occurrence
for input in Branch Sprout Grove negative; do
    expect "$release/leanfish" "$work/$input.ndjson" 2 'unsupported: expression'
done

tar -tzf "$archive" >"$work/members"
grep -E '^(good|bad)/tutorial/(11[6-9]|12[0-2])_' "$work/members" >"$work/targets"
[[ $(wc -l <"$work/targets") == 7 ]]
if ! grep -E '^(good|bad)/corner-cases/positivity-whnf(\.ndjson)?$' "$work/members" >>"$work/targets"; then
    echo 'Missing frozen input: corner-cases/positivity-whnf (P-813)'
fi
negative_control=bad/bugs/open-term-cache-context.ndjson
lambda_control=good/tutorial/029_defEqLambda.ndjson
level_control=good/perf/level-max-imax.ndjson
tar -xzf "$archive" -C "$work" -T "$work/targets" \
    "$negative_control" "$lambda_control" "$level_control"
for binary in "$release/leanfish" "${@:2}"; do
    printf 'cb9adefe retention controls: %s\n' "$binary"
    expect "$binary" "$work/$negative_control" 1 'invalid: product type mismatch'
    expect "$binary" "$work/$lambda_control" 0 ''
    expect "$binary" "$work/$level_control" 0 ''
done
while read -r member; do
    printf 'cb9adefe expected %s: ' "${member%%/*}"
    expect "$release/leanfish" "$work/$member" 2 'unsupported: expression'
done <"$work/targets"
