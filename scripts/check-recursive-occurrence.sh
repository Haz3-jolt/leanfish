set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
verify_pair() {
    if [[ $base_sha != "$(git rev-parse origin/main)" ||
          $head_sha != "$(git rev-parse origin/factory/lean-35)" ||
          $head_sha != "$(git rev-parse HEAD)" ]] ||
        ! git merge-base --is-ancestor "$base_sha" "$head_sha"; then
        echo 'Stale or unpublished LEAN-35 pair; refresh and remeasure' >&2
        exit 1
    fi
    git diff --quiet HEAD -- || { echo 'Expected a clean checkout' >&2; exit 1; }
}
pair_bin=
if [[ ${1:-} == --published-pair ]]; then
    [[ $# == 4 ]] || { echo 'Expected --published-pair BASE_SHA HEAD_SHA ARCHIVE' >&2; exit 1; }
    base_sha=$2
    head_sha=$3
    verify_pair
    mkdir "$work/base"
    git archive "$base_sha" | tar -x -C "$work/base"
    cargo build --locked --release --bin leanfish --manifest-path "$work/base/Cargo.toml" \
        --target-dir "$work/build"
    pair_bin=$work/build/release/leanfish
    set -- "$4" "$pair_bin"
fi
archive=${1:-/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz}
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
    [[ $code == "$3" && $(cat "$work/stderr") == "$4" && ! -s $work/stdout ]]
}
lean_expect() {
    local code=0
    leanchecker --from-export "$1" >"$work/lean.log" 2>&1 || code=$?
    printf 'Lean %s: %s\n' "${1##*/}" "$code"
    [[ $code == "$2" ]]
    grep -F "$3" "$work/lean.log"
}
expect "$probe" "$work/Branch.ndjson" 0 'prerequisite only: 1 groups, 0 folds'
expect "$probe" "$work/Grove.ndjson" 0 'prerequisite only: 1 groups, 0 folds'
expect "$probe" "$work/Sprout.ndjson" 2 'unsupported: indexed or nested inductive'
expect "$probe" "$work/negative.ndjson" 1 'invalid: negative recursive occurrence'
cargo test --locked --test recursive_occurrence
for input in Branch Sprout Grove; do
    lean_expect "$work/$input.ndjson" 0 'Lean default kernel accepts'
done
lean_expect "$work/negative.ndjson" 1 'non positive occurrence'

tar -tzf "$archive" >"$work/members"
grep -E '^(good|bad)/tutorial/(11[6-9]|12[0-2])_' "$work/members" >"$work/targets"
[[ $(wc -l <"$work/targets") == 7 ]]
if ! grep -E '^(good|bad)/corner-cases/positivity-whnf(\.ndjson)?$' "$work/members" >>"$work/targets"; then
    echo 'Missing frozen input: corner-cases/positivity-whnf (P-813)'
fi
negative_control=bad/bugs/open-term-cache-context.ndjson
lambda_control=good/tutorial/029_defEqLambda.ndjson
level_control=good/perf/level-max-imax.ndjson
nat_control=good/tutorial/044_natDef.ndjson
tar -xzf "$archive" -C "$work" -T "$work/targets" \
    "$negative_control" "$lambda_control" "$level_control" "$nat_control"
lean_expect "$work/$nat_control" 0 'Lean default kernel accepts'
while read -r member; do
    case "$member" in
        bad/tutorial/116_*) lean_expect "$work/$member" 1 'non positive occurrence' ;;
        bad/tutorial/117_*) lean_expect "$work/$member" 1 'non valid occurrence' ;;
        good/*) lean_expect "$work/$member" 0 'Lean default kernel accepts' ;;
        *) echo "No verified Lean verdict for $member" >&2; exit 1 ;;
    esac
done <"$work/targets"
for binary in "$release/leanfish" "${@:2}"; do
    if [[ $binary == "$release/leanfish" ]]; then
        for family in Branch Grove Sprout; do
            expect "$binary" "$work/$family.ndjson" 0 ''
        done
    else
        expect "$binary" "$work/Branch.ndjson" 2 'unsupported: constructor field type'
        expect "$binary" "$work/Grove.ndjson" 2 'unsupported: constructor field type'
        expect "$binary" "$work/Sprout.ndjson" 2 'unsupported: inductive semantics'
    fi
    expect "$binary" "$work/negative.ndjson" 1 'invalid: negative recursive occurrence'
    printf 'cb9adefe retention controls: %s\n' "$binary"
    expect "$binary" "$work/$negative_control" 1 'invalid: product type mismatch'
    expect "$binary" "$work/$lambda_control" 0 ''
    expect "$binary" "$work/$level_control" 0 ''
    expect "$binary" "$work/$nat_control" 0 ''
    while read -r member; do
        if [[ $binary == "$release/leanfish" ]]; then
            case "$member" in
                */tutorial/11[89]_*) expect "$binary" "$work/$member" 2 'unsupported: parameter requires conversion'; continue ;;
                */tutorial/12[02]_*) expect "$binary" "$work/$member" 0 ''; continue ;;
                */tutorial/121_*) expect "$binary" "$work/$member" 2 'unsupported: product requires conversion'; continue ;;
            esac
        fi
        case "$member" in
            */tutorial/11[67]_*) expect "$binary" "$work/$member" 1 'malformed: inconsistent recursor parameters'; continue ;;
            */tutorial/11[89]_*) blocker='structure elimination mode' ;;
            */tutorial/12[01]_*)
                # Enumeration support advances through Bool to the recursive field.
                blocker='constructor field type'
                if [[ $binary == "$pair_bin" ]]; then blocker='group size'; fi
                ;;
            */tutorial/122_*) blocker='inductive semantics' ;;
            *) echo "No verified first blocker for $member" >&2; exit 1 ;;
        esac
        expect "$binary" "$work/$member" 2 "unsupported: $blocker"
    done <"$work/targets"
done
if [[ -n $pair_bin ]]; then
    python3 scripts/check-arena.py "$archive" "$pair_bin" "$release/leanfish"
    verify_pair
    printf 'cb9adefe public cross-check: base %s head %s\n' "$base_sha" "$head_sha"
fi
