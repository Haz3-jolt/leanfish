set -euo pipefail
cd "$(dirname "$0")/.."
binary=${1:?usage: bash scripts/check-eta.sh RELEASE_BINARY ARENA_ARCHIVE}
archive=${2:?missing cb9adefe archive}
out=target/eta
mkdir -p "$out"
lean --version | grep -F 4b0b4e960f459d46bcc702df65fcda065cba602f
lean -R tests/fixtures -o "$out/Eta.olean" tests/fixtures/Eta.lean
if lean tests/fixtures/BadEta.lean > "$out/bad.log" 2>&1; then
    exit 1
fi
grep -F 'Type mismatch' "$out/bad.log"

compare() {
    local input=$1 expected=$2 blocker=$3 reference=0 status=0
    leanchecker-paranoid --from-export "$input" > "$out/lean.log" 2>&1 || reference=$?
    [[ $reference == "$expected" ]]
    if [[ $expected == 1 ]]; then
        grep -q 'declaration type mismatch' "$out/lean.log"
    fi
    "$binary" < "$input" > "$out/stdout" 2> "$out/stderr" || status=$?
    printf '%s: Lean %s, leanfish %s\n' "$input" "$reference" "$status"
    [[ $status == 2 && ! -s $out/stdout ]]
    grep -Fx "unsupported: $blocker" "$out/stderr"
}

for name in etaPlain etaDependent etaOuter; do
    LEAN_PATH="$out" leanexport Eta -- "$name" > "$out/$name.ndjson"
    compare "$out/$name.ndjson" 0 'product requires conversion'
done
sed 's/"arg":5,"fn":9/"arg":6,"fn":9/' "$out/etaOuter.ndjson" > "$out/etaCaptured.ndjson"
compare "$out/etaCaptured.ndjson" 1 'product requires conversion'

for name in good/tutorial/113_funEta good/tutorial/114_funEtaDep bad/tutorial/115_funEtaBad; do
    input="$out/${name##*/}.ndjson"
    tar -xOzf "$archive" "$name.ndjson" > "$input"
    if [[ $name == bad/* ]]; then
        compare "$input" 1 'product requires conversion'
    else
        compare "$input" 0 'application in a type'
    fi
done
