set -euo pipefail
cd "$(dirname "$0")/.."
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
mkdir -p target
work=$(mktemp -d target/products.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
lean -R tests/fixtures -o "$work/Products.olean" tests/fixtures/Products.lean
if lean tests/fixtures/BadProducts.lean > "$work/errors" 2>&1; then
    exit 1
fi
for line in 1 3 5 8; do
    grep -q "BadProducts.lean:$line:.*error:" "$work/errors"
done

compare() {
    local input=$work/$1.ndjson lean_code=0 fish_code=0
    leanchecker --from-export "$input" || lean_code=$?
    "$binary" < "$input" 2> "$work/verdict" || fish_code=$?
    printf '%s: Lean %s, leanfish %s\n' "$1" "$lean_code" "$fish_code"
    [[ $lean_code == "$2" && $fish_code == "$3" ]]
    if [[ $fish_code == 0 ]]; then
        [[ ! -s $work/verdict ]]
    else
        grep -q "^$4:" "$work/verdict"
    fi
}

for name in useProduct underProduct productLevel proofConversion keepPredicate appliedDomain appliedBody; do
    LEAN_PATH=$work leanexport Products -- "$name" > "$work/$name.ndjson"
done
compare useProduct 0 0
compare underProduct 0 0
compare productLevel 0 0
compare proofConversion 0 2 unsupported
compare keepPredicate 0 0
compare appliedDomain 0 0
compare appliedBody 0 0
sed 's/"arg":10,"fn":9/"arg":7,"fn":9/' "$work/appliedDomain.ndjson" > "$work/badDomain.ndjson"
sed 's/"arg":1,"fn":9/"arg":7,"fn":9/' "$work/appliedBody.ndjson" > "$work/badBody.ndjson"
compare badDomain 1 1 invalid
compare badBody 1 1 invalid
sed 's/"body":1,"name":2/"body":0,"name":2/' "$work/keepPredicate.ndjson" > "$work/wrongResult.ndjson"
compare wrongResult 1 1 invalid
sed 's/"arg":2,"fn":6/"arg":7,"fn":6/' "$work/useProduct.ndjson" > "$work/forward.ndjson"
sed 's/"arg":2,"fn":6/"arg":1,"fn":6/' "$work/useProduct.ndjson" > "$work/wrongArgument.ndjson"
sed 's/"body":2,"name":8/"body":1,"name":8/' "$work/useProduct.ndjson" > "$work/wrongBody.ndjson"
sed 's/"imax"/"max"/' "$work/productLevel.ndjson" > "$work/wrongLevel.ndjson"
compare forward 1 1 malformed
compare wrongArgument 1 1 invalid
compare wrongBody 1 1 invalid
compare wrongLevel 1 1 invalid
