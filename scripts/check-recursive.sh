set -euo pipefail
cd "$(dirname "$0")/.."
base=${1:?usage: bash scripts/check-recursive.sh BASE_BINARY RELEASE_BINARY ARENA_ARCHIVE}
binary=${2:?missing release binary}
archive=${3:?missing cb9adefe archive}
out=target/direct
mkdir -p "$out"
lean --version | grep -F 4b0b4e960f459d46bcc702df65fcda065cba602f
tools=$(lean --print-prefix)/bin
lean -R tests/fixtures -o "$out/Recursive.olean" tests/fixtures/Recursive.lean
export LEAN_PATH="$out"
"$tools/leanexport" Recursive -- tallyFold strandFold Canopy > "$out/recursive.ndjson"
cmp tests/fixtures/recursive.ndjson "$out/recursive.ndjson"

compare() {
    local input=$1 expected=$2 reference=0 status=0
    "$tools/leanchecker-paranoid" --from-export "$input" > "$out/lean.log" 2>&1 || reference=$?
    "$binary" < "$input" > "$out/stdout" 2> "$out/stderr" || status=$?
    printf '%s: Lean %s, leanfish %s\n' "$input" "$reference" "$status"
    [[ $reference == "$expected" && $status == "$expected" && ! -s $out/stdout ]]
    if [[ $expected == 1 ]]; then
        grep -F 'Lean default kernel rejects' "$out/lean.log"
        grep '^invalid:' "$out/stderr"
    else
        [[ ! -s $out/stderr ]]
    fi
}

for name in Tally Strand Canopy Nat List; do
    "$tools/leanexport" Recursive -- "$name" > "$out/$name.ndjson"
    compare "$out/$name.ndjson" 0
done
"$tools/leanexport" Recursive -- Tally Zero Strand > "$out/mixed.ndjson"
compare "$out/mixed.ndjson" 0
unary=$out/Tally.ndjson
before=0
"$base" < "$unary" 2> "$out/base.log" || before=$?
[[ $before == 2 ]]
grep '^unsupported:' "$out/base.log"
sed 's/Tally/Height/g; s/tick/next/g' "$unary" > "$out/renamed.ndjson"
compare "$out/renamed.ndjson" 0
jq -c 'if .inductive then .inductive.ctors |= reverse else . end' "$unary" > "$out/reordered.ndjson"
compare "$out/reordered.ndjson" 0
jq -c 'if .inductive then .inductive.recs[0].rules |= reverse else . end' "$unary" > "$out/wrongOrder.ndjson"
sed 's/"arg":5,"fn":29/"arg":6,"fn":29/' "$unary" > "$out/forgedCall.ndjson"
sed 's/"arg":5,"fn":10/"arg":8,"fn":10/' "$unary" > "$out/forgedType.ndjson"
sed 's/"body":1,"name":4/"body":0,"name":4/' "$unary" > "$out/wrongResult.ndjson"
sed 's/"arg":6,"fn":2/"arg":3,"fn":2/' "$out/Strand.ndjson" > "$out/nonuniform.ndjson"
sed '/^{"inductive":/i {"ie":36,"forallE":{"binderInfo":"default","name":4,"type":2,"body":1}}' "$unary" |
    sed '/^{"inductive":/s/"type":2}/"type":36}/' > "$out/negative.ndjson"
for name in forgedCall forgedType wrongResult nonuniform negative wrongOrder; do
    compare "$out/$name.ndjson" 1
done
python3 scripts/check-arena.py "$archive" "$base" "$binary"
