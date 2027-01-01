set -euo pipefail
cd "$(dirname "$0")/.."
archive=${1:-/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz}
lean --version | grep -F 'version 4.38.0-rc1,'
cargo build --release --locked
cargo build --release --locked --example recursive_indexed
release=${CARGO_TARGET_DIR:-target}/release
mkdir -p target
cases=$(mktemp -d target/recursive-indexed.XXXXXXXX)
trap 'rm -rf "$cases"' EXIT
lean -R tests/fixtures -o "$cases/RecursiveIndexed.olean" tests/fixtures/RecursiveIndexed.lean
for family in Shift Carry Stride; do
    LEAN_PATH=$cases leanexport RecursiveIndexed -- "$family" >"$cases/$family"
done
cmp tests/fixtures/recursive-indexed.ndjson "$cases/Shift"
cmp tests/fixtures/recursive-indexed-dependent.ndjson "$cases/Carry"
tar -xOzf "$archive" bad/tutorial/053_inductInIndex.ndjson >"$cases/053"
tar -xOzf "$archive" good/tutorial/095_projDataIndexRec.ndjson >"$cases/095"
tar -xOzf "$archive" bad/tutorial/096_projIndexData.ndjson >"$cases/096"
tar -xOzf "$archive" bad/tutorial/097_projIndexData2.ndjson >"$cases/097"
LEANFISH_INDEXED_CASES=$cases cargo test --locked --test recursive_indexed

expect() {
    local code=$1 reason=$2 status=0 output
    shift 2
    output=$("$@" <"$cases/$case_name" 2>&1) || status=$?
    printf '%s %s (%s): %s\n' "$case_name" "${1##*/}" "$status" "$output"
    [[ $status == "$code" ]]
    if [[ $1 == leanchecker ]]; then
        [[ $output == *"$reason"* ]]
    else
        [[ $output == "$reason" ]]
    fi
}

compare() {
    local case_name=$1
    expect "$2" "$3" leanchecker --from-export /dev/stdin
    expect "$4" "$5" "$release/examples/recursive_indexed"
    expect "$6" "$7" "$release/leanfish"
}

for family in Shift Carry Stride; do
    compare "$family" 0 'accepts the solution' 0 'prerequisite only: indexed constructors' 0 ''
done
for case_id in result-parameter field-parameter; do
    compare "$case_id" 1 'must be applied to the parameters' 1 'invalid: nonuniform parameter' 1 'invalid: inductive eliminator or rule'
done
compare result-index 1 'invalid return type' 1 'invalid: recursive occurrence in index' 1 'invalid: recursive family in index'
compare field-index 1 'non valid occurrence' 1 'invalid: recursive occurrence in index' 1 'invalid: recursive family in index'
compare dependent-index 1 'application type mismatch' 1 'invalid: index type' 1 'invalid: product type mismatch'
compare recursion-flag 1 'Invalid inductive type' 0 'prerequisite only: indexed constructors' 2 'unsupported: inconsistent recursion flag'
compare 053 1 'invalid return type' 1 'invalid: recursive occurrence in index' 1 'malformed: inconsistent recursor parameters'
compare 095 0 'accepts the solution' 2 'unsupported: additional records' 0 ''
for case_id in 096 097; do
    compare "$case_id" 1 'invalid projection' 2 'unsupported: additional records' 1 'invalid: projection receiver type mismatch'
done
