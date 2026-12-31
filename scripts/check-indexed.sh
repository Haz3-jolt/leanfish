set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p target
work=$(mktemp -d target/indexed.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
export PATH="$(lean --print-prefix)/bin:$PATH"
[[ $(lean --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
lean -R tests/fixtures -o "$work/Indexed.olean" tests/fixtures/Indexed.lean
leanexport Indexed -- compute Compass.follow HiddenAt > "$work/export.ndjson"
cmp tests/fixtures/indexed.ndjson "$work/export.ndjson"
lean -R tests/fixtures -o "$work/WeakIndexed.olean" tests/fixtures/WeakIndexed.lean
leanexport WeakIndexed -- SmallAt > "$work/weak.ndjson"
errors=$work/errors
if lean tests/fixtures/BadIndexed.lean > "$errors" 2>&1; then
    echo 'Unexpected success for BadIndexed.lean' >&2
    exit 1
fi
[[ $(grep -c 'error:' "$errors") == 10 ]]
for message in '(kernel) application type mismatch' 'WrongIndex a A' \
    "(kernel) invalid occurrence of datatype 'WrongLevel'" \
    'impredicative types only eliminate to Prop' 'neither a K-like type or eta-expandable' \
    '(kernel) type is incorrectly marked as K-like: Its constructor has arguments' \
    'TraceAt a b' '@TraceAt.rec α a M seed M' 'M b h' 'TraceAt.rec seed ⋯ = other' 'Type 1'; do
    grep -F -- "$message" "$errors"
done
leanexport Init.Prelude -- Eq > "$work/eq.ndjson"
leanexport Indexed -- TraceAt > "$work/minimal.ndjson"
leanexport Indexed -- compute Compass.follow > "$work/calls.ndjson"
sed '/"ie":59/,$d' "$work/calls.ndjson" > "$work/conversion.ndjson"
cat >> "$work/conversion.ndjson" <<'EOF'
{"ie":59,"lam":{"binderInfo":"default","body":1,"name":4,"type":25}}
{"ie":60,"app":{"fn":59,"arg":13}}
{"ie":61,"app":{"fn":46,"arg":60}}
{"ie":62,"app":{"fn":58,"arg":61}}
{"ie":63,"lam":{"binderInfo":"default","body":62,"name":19,"type":24}}
{"ie":64,"lam":{"binderInfo":"default","body":63,"name":17,"type":44}}
{"ie":65,"lam":{"binderInfo":"default","body":64,"name":4,"type":1}}
{"ie":66,"lam":{"binderInfo":"implicit","body":65,"name":3,"type":0}}
{"def":{"all":[15],"hints":{"regular":1},"levelParams":[2,16],"name":15,"safety":"safe","type":52,"value":66}}
EOF
sed '/"ie":60/,$d' "$work/calls.ndjson" > "$work/seed-conversion.ndjson"
cat >> "$work/seed-conversion.ndjson" <<'EOF'
{"ie":60,"lam":{"binderInfo":"default","body":1,"name":4,"type":13}}
{"ie":61,"app":{"fn":60,"arg":2}}
{"ie":62,"app":{"fn":1,"arg":61}}
{"ie":63,"app":{"fn":62,"arg":23}}
{"ie":64,"lam":{"binderInfo":"default","body":59,"name":19,"type":63}}
{"ie":65,"lam":{"binderInfo":"default","body":64,"name":17,"type":44}}
{"ie":66,"lam":{"binderInfo":"default","body":65,"name":4,"type":1}}
{"ie":67,"lam":{"binderInfo":"implicit","body":66,"name":3,"type":0}}
{"def":{"all":[15],"hints":{"regular":1},"levelParams":[2,16],"name":15,"safety":"safe","type":52,"value":67}}
EOF
sed 's/"arg":13,"fn":57/"arg":2,"fn":57/' "$work/calls.ndjson" > "$work/index.ndjson"
sed 's/"body":1,"name":14/"body":2,"name":14/' "$work/minimal.ndjson" > "$work/rule.ndjson"
sed 's/"arg":1,"fn":9}/"arg":2,"fn":9}/' "$work/minimal.ndjson" > "$work/constructor.ndjson"
sed 's/"isK":true/"isK":false/;s/"k":true/"k":false/' "$work/minimal.ndjson" > "$work/large.ndjson"
binary="${CARGO_TARGET_DIR:-target}/release/leanfish"
compare() {
    local input=$work/$1.ndjson lean_code=0 fish_code=0
    leanchecker --from-export "$input" || lean_code=$?
    env -i PATH='' "$binary" < "$input" > "$work/stdout" 2> "$work/stderr" || fish_code=$?
    echo "$1: Lean $lean_code, leanfish $fish_code"
    [[ $lean_code == "$2" && $fish_code == "$3" && ! -s $work/stdout ]]
    case $fish_code in
        0) [[ ! -s $work/stderr ]] ;;
        1) grep -q '^invalid:' "$work/stderr" ;;
        2) grep -q '^unsupported:' "$work/stderr" ;;
    esac
}
for input in eq minimal calls; do
    compare "$input" 0 0
done
for input in index rule constructor large; do
    compare "$input" 1 1
done
compare weak 0 2
compare conversion 0 2
compare seed-conversion 0 2
compare export 0 2
LEANFISH_TEST_BIN="$binary" cargo test --locked --test cli indexed::
