set -euo pipefail
[[ $# -le 1 ]]
cd "$(dirname "$0")/.."
lean --version | grep -F '4b0b4e960f459d46bcc702df65fcda065cba602f'
mkdir -p target
work=$(mktemp -d target/nested-production.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
cargo build --locked --release --bin leanfish
checker=${CARGO_TARGET_DIR:-target}/release/leanfish

accept() {
    leanchecker --from-export "$1"
    "$checker" <"$1"
}

check_failure() {
    local status=0
    "$checker" <"$work/forged.ndjson" 2>"$work/checker.log" || status=$?
    test "$status" = "$1"
    grep -Fx "$2" "$work/checker.log"
}

reject() {
    local status=0
    sed "$2" "$1" >"$work/forged.ndjson"
    leanchecker --from-export "$work/forged.ndjson" >"$work/lean.log" 2>&1 || status=$?
    test "$status" = 1
    grep -F "Invalid recursor $3" "$work/lean.log"
    check_failure 1 "invalid: $4"
}

reject_indices() {
    local input=$1 family=$2 name
    shift 2
    for name in "$@"; do
        reject "$input" "s/\"name\":$name,\"numIndices\":0/\"name\":$name,\"numIndices\":1/" \
            "$family.rec" 'nested inductive recursor'
    done
}

check_atomic() {
    cargo test --release --locked --lib "export::inductive::formation::nested::tests::$1" \
        -- --ignored --exact | grep -F 'test result: ok. 1 passed;'
}

for module in Nested NestedAux NestedProduction; do
    lean -R tests/fixtures -o "$work/$module.olean" "tests/fixtures/$module.lean" >"$work/$module.log"
done
for pair in Nested:Tree Nested:Grove NestedAux:Rose NestedProduction:Diagram NestedProduction:Canopy NestedProduction:Outline; do
    name=${pair#*:}
    leanexport "${pair%:*}" -- "$name" >"$work/$name.ndjson"
    accept "$work/$name.ndjson"
done
cmp tests/fixtures/nested.ndjson "$work/Tree.ndjson"
reject_indices "$work/Tree.ndjson" Tree 25 29
sed 's/"type":153/"type":152/' "$work/Tree.ndjson" >"$work/forged.ndjson"
check_failure 2 'unsupported: inductive arity requires reduction'
reject "$work/Tree.ndjson" 's/"arg":6,"fn":168/"arg":3,"fn":168/' Tree.rec_1 'inductive eliminator or rule'
cargo test --locked --lib export::inductive::formation::nested::tests
reject_indices "$work/Outline.ndjson" Outline 30 45 46
reject "$work/Outline.ndjson" 's/"arg":3,"fn":291/"arg":6,"fn":291/' Outline.rec_2 'inductive eliminator or rule'
OUTLINE_EXPORT="$work/Outline.ndjson" check_atomic outline_registration_is_atomic

if [[ $# == 1 || -n ${MATHLIB_PREFIX:-} ]]; then
    export MATHLIB_PREFIX=${1-$MATHLIB_PREFIX}
    test "$(wc -l <"$MATHLIB_PREFIX")" = 9824
    accept "$MATHLIB_PREFIX"
    reject_indices "$MATHLIB_PREFIX" Lean.Syntax 1658 1669 1670
    reject "$MATHLIB_PREFIX" 's/"arg":2,"fn":7856/"arg":4,"fn":7856/' Lean.Syntax.rec_1 'inductive eliminator or rule'
    check_atomic syntax_registration_is_atomic
else
    echo 'Private Lean.Syntax differential not run: supply the Mathlib record 9824 prefix.' >&2
fi
