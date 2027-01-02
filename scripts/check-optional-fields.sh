set -euo pipefail
[[ $# == 4 ]]
base=$1
candidate=$2
mathlib=$3
archive=$4
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

decline() {
    local status=0
    "$1" < "$2" > "$work/stdout" 2> "$work/stderr" || status=$?
    [[ $status == 2 && ! -s $work/stdout ]]
    grep -Fx "unsupported: $3" "$work/stderr"
}

frontier() {
    head -n "$(($2 - 1))" "$mathlib" > "$work/prefix"
    "$1" < "$work/prefix"
    jq -en --argjson expected "$4" '
        reduce inputs as $row (0; . + (
            if $row.def or $row.thm then 1
            elif $row.inductive then ($row.inductive | (.types + .ctors + .recs) | length)
            else 0 end)) == $expected' < "$work/prefix" > /dev/null
    head -n "$2" "$mathlib" > "$work/prefix"
    decline "$1" "$work/prefix" "$3"
    decline "$1" "$mathlib" "$3"
}

reject() {
    local reference=0 actual=0
    sed "$1" "$work/prefix" > "$work/forged"
    leanchecker --from-export "$work/forged" > "$work/lean" 2>&1 || reference=$?
    "$candidate" < "$work/forged" > "$work/stdout" 2> "$work/stderr" || actual=$?
    [[ $reference == 1 && $actual == 1 && ! -s $work/stdout ]]
    grep -F "$2" "$work/lean"
    grep -Fx "invalid: $3" "$work/stderr"
}

frontier "$base" 9466 'optional constructor field' 347
[[ $(lean --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
leanchecker --from-export "$work/prefix"
"$candidate" < "$work/prefix"
reject '/"ie":7503}/s/"arg":1630/"arg":1632/' 'application type mismatch' 'product type mismatch'
reject '/"ie":7504}/s/"arg":1632/"arg":1630/' 'application type mismatch' 'product type mismatch'
reject '/"ie":7524}/s/"type":1630/"type":7460/' 'Invalid recursor Lean.SourceInfo.rec' 'inductive eliminator or rule'
reject '/"ie":7546,/s/"type":1630/"type":7460/' 'Invalid recursor Lean.SourceInfo.rec' 'inductive eliminator or rule'
frontier "$candidate" 9824 'nested inductive recursors' 362

python3 "$(dirname "$0")/check-arena.py" "$archive" "$base" "$candidate" | tee "$work/transitions"
for group in good bad; do
    grep -Fxq "  1 $group: unsupported: optional constructor field -> unsupported: nested inductive recursors" "$work/transitions"
done
grep -Fxq '178 good: accepted -> accepted' "$work/transitions"
grep -Fxq '132 bad: invalid -> invalid' "$work/transitions"
grep -Fxq ' 29 bad: malformed -> malformed' "$work/transitions"
