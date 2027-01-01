set -euo pipefail
cd "$(dirname "$0")/.."
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
[[ $(lean --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
mkdir -p target
out=$(mktemp -d target/conversion.XXXXXXXX)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH=$out
lean -R tests/fixtures -o "$out/Conversion.olean" tests/fixtures/Conversion.lean
lean -R tests/fixtures -o "$out/Eta.olean" tests/fixtures/Eta.lean

compare() {
    local input=$out/$1.ndjson expected=$2 reference=0 status=0
    leanchecker-paranoid --from-export "$input" > "$out/lean.log" 2>&1 || reference=$?
    env -i PATH='' "$binary" < "$input" > "$out/stdout" 2> "$out/stderr" || status=$?
    echo "$1: Lean $reference, leanfish $status"
    [[ $reference == "$expected" && $status == "$expected" && ! -s $out/stdout ]]
    if [[ $expected == 0 ]]; then
        [[ ! -s $out/stderr ]]
    else
        grep -Eq 'declaration type mismatch|application type mismatch' "$out/lean.log"
        grep -q '^invalid:' "$out/stderr"
    fi
}

for name in composed repack proofs dataControl recursiveReduction neutralK neutralEta; do
    leanexport Conversion -- "$name" > "$out/$name.ndjson"
    compare "$name" 0
done
for name in neutralFields partialRec partialCtor; do
    leanexport Conversion -- "$name" > "$out/$name.ndjson"
    compare "$name" 0
    sed 's/"hasEta":true/"hasEta":false/' "$out/$name.ndjson" > "$out/disabled$name.ndjson"
    compare "disabled$name" 1
done
sed 's/"idx":1/"idx":0/' "$out/neutralFields.ndjson" > "$out/otherField.ndjson"
compare otherField 1
for name in etaPlain etaDependent etaOuter; do
    leanexport Eta -- "$name" > "$out/$name.ndjson"
    compare "$name" 0
done
sed 's/"arg":12,"fn":44/"arg":4,"fn":44/' "$out/composed.ndjson" > "$out/wrongField.ndjson"
sed 's/"name":11,"us":\[4\]/"name":11,"us":[0]/' "$out/composed.ndjson" > "$out/wrongLevel.ndjson"
sed 's/"arg":7,"fn":2/"arg":3,"fn":2/' "$out/dataControl.ndjson" > "$out/notProofs.ndjson"
sed 's/"arg":5,"fn":9/"arg":6,"fn":9/' "$out/etaOuter.ndjson" > "$out/capture.ndjson"
sed 's/"arg":2,"fn":45/"arg":1,"fn":45/; s/"arg":26,"fn":58/"arg":25,"fn":58/' "$out/neutralK.ndjson" > "$out/distinctEndpoints.ndjson"
sed 's/"hasEta":true/"hasEta":false/' "$out/neutralEta.ndjson" > "$out/noEta.ndjson"
sed 's/"arg":7,"fn":18/"arg":15,"fn":18/' "$out/neutralEta.ndjson" > "$out/wrongMinor.ndjson"
for name in wrongField wrongLevel notProofs capture distinctEndpoints noEta wrongMinor; do
    compare "$name" 1
done
