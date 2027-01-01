set -euo pipefail
cd "$(dirname "$0")/.."
archive=${1:-/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lean --version | grep -F '4.38.0-rc1' | grep -F '4b0b4e960f459d46bcc702df65fcda065cba602f'
export LEAN_PATH="$work"
timeout 30s lean -R tests/fixtures -o "$work/StructureEta.olean" tests/fixtures/StructureEta.lean
timeout 30s leanexport StructureEta -- rebuild > "$work/rebuild.ndjson"
grep -q '"proj"' "$work/rebuild.ndjson"
grep -q '"thm"' "$work/rebuild.ndjson"
status=0
timeout 30s lean tests/fixtures/BadStructureEta.lean > "$work/errors" 2>&1 || status=$?
cat "$work/errors"
[[ $status == 1 && $(grep -c 'error:' "$work/errors") == 3 ]]
[[ $(grep -c 'error: Type mismatch' "$work/errors") == 3 ]]
for goal in '{ value := other } = x' 'IndexedParcel.mk (unpack x) = x' 'Parcel.mk = f'; do
    grep -Fxq "  $goal" "$work/errors"
done

cargo test --locked --lib --no-run
for test in structure_eta_alias_terminates structure_eta_lean_differential; do
    timeout 30s cargo test --locked --lib "kernel::structure_eta::tests::$test" -- --exact --nocapture | tee "$work/result"
    grep -q '1 passed' "$work/result"
done
grep -Fxq 'eta: rebuilt=true unequal=false indexed=false' "$work/result"
cargo build --release --locked
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
LEANFISH_TEST_BIN="$binary" cargo test --locked --test cli structure_eta_release_boundary

compare() {
    local file=$1 expected=$2 blocker=$3 position=$4 variant=$5 status=0 prefix
    shift 5
    echo "$file"
    timeout 30s leanchecker --from-export "$work/$file" > "$work/lean" 2>&1 || status=$?
    cat "$work/lean"
    [[ $status == "$expected" ]]
    if [[ $expected == 1 ]]; then
        grep -Fq '(kernel) declaration type mismatch' "$work/lean"
    fi
    status=0
    timeout 30s "$binary" < "$work/$file" > "$work/fish" 2>&1 || status=$?
    cat "$work/fish"
    [[ $status == 2 && $(cat "$work/fish") == "unsupported: $blocker" ]]
    bash scripts/check-structures.sh --frontier "$work/$file" "$binary" > "$work/frontier"
    for prefix in "$@"; do
        grep " accepted_inductive_prefix=$prefix$" "$work/frontier"
    done
    grep -F "first_unsupported=$position variant=$variant reason=$blocker" "$work/frontier"
}

compare rebuild.ndjson 0 'expression' 96 proj 43 91
cases=(good/tutorial/111_structEta.ndjson bad/tutorial/112_indexedStructEta.ndjson
       bad/bugs/eta-ctor-alias.ndjson good/renovation/136_etaCtor.ndjson)
tar -xzf "$archive" -C "$work" "${cases[@]}"
compare "${cases[0]}" 0 'structure formation or field' 104 inductive 64
compare "${cases[1]}" 1 'structure shape' 83 inductive 35 52
compare "${cases[2]}" 1 'constant in a type' 59 def 35 57
compare "${cases[3]}" 0 'expression' 131 proj 24 52 78 127
