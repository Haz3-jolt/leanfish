set -euo pipefail
cd "$(dirname "$0")/.."
binary=${LEANFISH_TEST_BIN:-${CARGO_TARGET_DIR:-target}/release/leanfish}
export PATH="$(lean --print-prefix)/bin:$PATH"
[[ $(lean --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
mkdir -p target
work=$(mktemp -d target/inference.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"

compare() {
    local input=$work/$1.ndjson lean_code=0 fish_code=0
    leanchecker --from-export "$input" > "$work/lean" 2>&1 || lean_code=$?
    "$binary" < "$input" 2> "$work/verdict" || fish_code=$?
    printf '%s: Lean %s, leanfish %s\n' "$1" "$lean_code" "$fish_code"
    [[ $lean_code == "$2" && $fish_code == "$2" ]]
    if [[ $2 == 0 ]]; then
        [[ ! -s $work/verdict ]]
    else
        grep -Fq "${3:-(kernel)}" "$work/lean"
        grep -q '^invalid:' "$work/verdict"
    fi
}

forge() {
    sed "$3" "$work/$1.ndjson" > "$work/$2.ndjson"
    if cmp -s "$work/$1.ndjson" "$work/$2.ndjson"; then
        echo "Mutation $2 did not change the export" >&2
        exit 1
    fi
    compare "$2" "${4:-1}" "${5:-(kernel)}"
}

lean -R tests/fixtures -o "$work/Inference.olean" tests/fixtures/Inference.lean
leanexport Inference -- recover transportProof recoverAlias > "$work/shared.ndjson"
compare shared 0
forge shared field 's/"idx":0/"idx":1/'
forge shared let 's/"type":4,"value":40/"type":4,"value":4/'
forge shared level 's/"name":13,"us":\[2\]/"name":13,"us":[1]/'
forge shared scope 's/"arg":2,"fn":61/"arg":12,"fn":61/'
forge shared body 's/"body":36,"name":3/"body":33,"name":3/'

leanexport Inference -- recoverAbbrev > "$work/abbrev.ndjson"
compare abbrev 0
forge abbrev direct 's/"body":41,"name":15/"body":34,"name":15/' 0
forge direct badProjection 's/"idx":0/"idx":1/'

leanexport Inference -- Sealed > "$work/sealed.ndjson"
compare sealed 0
forge sealed projected 's/{"app":{"arg":\([0-9]*\),"fn":46},"ie":\([0-9]*\)}/{"ie":\2,"proj":{"idx":0,"struct":\1,"typeName":1}}/' 0
forge projected badConstructor '/"ie":47,/s/"idx":0/"idx":1/'
forge projected badMinor '/"ie":55,/s/"struct":4/"struct":2/' 1 'Invalid recursor Sealed.rec'
forge projected badRule '/"ie":67,/s/"idx":0/"idx":1/' 1 'Invalid recursor Sealed.rec'

if [[ $# == 0 ]]; then exit 0; fi
[[ $1 == --structures || $1 == --combined ]]
leanexport Init.Prelude -- instHAdd > "$work/instance.ndjson"
compare instance 0
forge instance badInstance 's/"arg":111,"fn":104/"arg":110,"fn":104/'
lean -R tests/fixtures -o "$work/Projections.olean" tests/fixtures/Projections.lean
leanexport Projections -- chooseRight > "$work/renamed.ndjson"
compare renamed 0
forge renamed wrongFieldType 's/"body":9,"name":8,"type":5/"body":7,"name":8,"type":5/'
if [[ -n ${MATHLIB_PREFIX:-} ]]; then
    head -244 "$MATHLIB_PREFIX" > "$work/prefix.ndjson"
    compare prefix 0
    forge prefix wrongArgument 's/"arg":175,"fn":168/"arg":174,"fn":168/'
fi
if [[ $1 == --combined ]]; then
    leanexport Projections -- chooseRightEq > "$work/equation.ndjson"
    compare equation 0
fi
