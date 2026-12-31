set -euo pipefail
cd "$(dirname "$0")/.."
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
    case $name in
        Token|Fork) check_release "$input" 0 '' ;;
        Flag) check_release "$input" 2 'unsupported: structure shape' ;;
        West) check_release "$input" 2 'unsupported: group size' ;;
    esac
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
        unit-rec-rule)
            head -n 26 "$input" >"$work/PUnit.ndjson"
            check_release "$work/PUnit.ndjson" 1 'invalid: recursor computation rule'
            check_release "$input" 1 'invalid: recursor computation rule'
            continue ;;
        rec-rule-wrong-arg) stop=120; reason='constant in scoped product' ;;
        rec-rule-ill-founded) stop=137; reason='group size' ;;
        nested-rec-rule-nfields) stop=139; reason='structure formation or field' ;;
    esac
    check_release "$input" 2 "unsupported: $reason"
    python3 scripts/structure-frontier.py "$input" "$release/leanfish" | grep -F "first_unsupported=$stop "
done
