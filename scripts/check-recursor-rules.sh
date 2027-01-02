set -euo pipefail
cd "$(dirname "$0")/.."
verify_pair() {
    if [[ $base_sha != "$(git rev-parse --verify origin/main)" ||
          $head_sha != "$(git rev-parse --verify origin/factory/lean-83)" ||
          $head_sha != "$(git rev-parse --verify HEAD)" ]] ||
        ! git merge-base --is-ancestor "$base_sha" "$head_sha"; then
        echo 'Stale or unpublished LEAN-83 pair; refresh and remeasure' >&2
        exit 1
    fi
    git diff --exit-code HEAD --
}
base_sha=
if [[ ${1:-} == --published-pair ]]; then
    [[ $# == 3 || $# == 4 ]] || { echo 'Expected --published-pair BASE_SHA HEAD_SHA [ARCHIVE]' >&2; exit 1; }
    base_sha=$2
    head_sha=$3
    verify_pair
    shift 3
fi
archive=${1:-/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
tools=$(lean --print-prefix)/bin
[[ $("$tools/lean" --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
export LEAN_PATH="$work"
"$tools/lean" -R tests/fixtures -o "$work/RecursorRules.olean" tests/fixtures/RecursorRules.lean
status=0
"$tools/lean" tests/fixtures/BadRecursorRules.lean >"$work/negative" 2>&1 || status=$?
[[ $status == 1 && $(grep -c 'error:' "$work/negative") == 4 ]]
for line in 4 6 10; do
    grep -E "BadRecursorRules.lean:$line:[0-9]+: error: Type mismatch" "$work/negative"
done
grep -E 'BadRecursorRules.lean:12:[0-9]+: error: fail to show termination' "$work/negative"

cargo build --release --locked
cargo build --release --locked --example recursive
release=${CARGO_TARGET_DIR:-target}/release
check_release() {
    local code=0
    "$release/leanfish" <"$1" >"$work/out" 2>"$work/err" || code=$?
    printf '%s: leanfish exit %s, %s\n' "${1##*/}" "$code" "$(cat "$work/err")"
    [[ $code == "$2" && ! -s $work/out && $(cat "$work/err") == "$3" ]]
}

for name in Token Flag Fork West; do
    input="$work/$name.ndjson"
    "$tools/leanexport" RecursorRules -- "$name" >"$input"
    cmp "tests/fixtures/rule-$name.ndjson" "$input"
    "$tools/leanchecker" --from-export "$input"
    check_release "$input" 0 ''
done
"$release/examples/recursive" <"$work/Fork.ndjson"
LEANFISH_RULE_LEANCHECKER="$tools/leanchecker" cargo test --release --locked --test recursor_rules

for name in unit-rec-rule rec-rule-wrong-arg rec-rule-ill-founded nested-rec-rule-nfields; do
    input="$work/$name.ndjson"
    tar -xOf "$archive" "bad/bugs/$name.ndjson" >"$input"
    status=0
    "$tools/leanchecker" --from-export "$input" >"$work/reference" || status=$?
    [[ $status == 1 ]]
    grep '^Lean default kernel rejects the solution: while replaying declaration' "$work/reference"
    case $name in
        unit-rec-rule) stop=26; code=1; reason='invalid: inductive eliminator or rule' ;;
        rec-rule-wrong-arg) stop=276; code=1; reason='invalid: inductive eliminator or rule' ;;
        rec-rule-ill-founded) stop=249; code=2; reason='unsupported: axiom' ;;
        nested-rec-rule-nfields) stop=651; code=2; reason='unsupported: nested inductive recursors' ;;
    esac
    head -n "$((stop - 1))" "$input" >"$work/before.ndjson"
    if [[ $name == unit-rec-rule ]]; then
        check_release "$work/before.ndjson" 1 'malformed: no checked declaration'
    else
        check_release "$work/before.ndjson" 0 ''
    fi
    head -n "$stop" "$input" >"$work/stop.ndjson"
    check_release "$work/stop.ndjson" "$code" "$reason"
    check_release "$input" "$code" "$reason"
done

if [[ -n $base_sha ]]; then
    mkdir "$work/base"
    git archive "$base_sha" Cargo.toml Cargo.lock src | tar -x -C "$work/base"
    cargo build --locked --release --bin leanfish --manifest-path "$work/base/Cargo.toml" \
        --target-dir "$work/build"
    python3 scripts/check-arena.py "$archive" "$work/build/release/leanfish" "$release/leanfish" --counts
    verify_pair
    printf 'cb9adefe 493-case replay: base %s head %s\n' "$base_sha" "$head_sha"
fi
