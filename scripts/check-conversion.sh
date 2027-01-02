set -euo pipefail
cd "$(dirname "$0")/.."
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
[[ $(lean --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
mkdir -p target
out=$(mktemp -d target/conversion.XXXXXXXX)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH=$out
lean -R tests/fixtures -o "$out/Conversion.olean" tests/fixtures/Conversion.lean
lean -R tests/fixtures -o "$out/Recursive.olean" tests/fixtures/Recursive.lean

compare() {
    local input=$out/$1.ndjson expected=$2 reference=0 status=0
    leanchecker-paranoid --from-export "$input" > "$out/lean.log" 2>&1 || reference=$?
    env -i PATH='' "$binary" < "$input" > "$out/stdout" 2> "$out/stderr" || status=$?
    echo "$1: Lean $reference, leanfish $status"
    [[ $reference == "$expected" && $status == "$expected" && ! -s $out/stdout ]]
    if [[ $expected == 0 ]]; then
        [[ ! -s $out/stderr ]]
    else
        grep -Eq "${3:-declaration type mismatch|application type mismatch}" "$out/lean.log"
        grep -q '^invalid:' "$out/stderr"
    fi
}

leanexport Recursive -- Strand > "$out/Strand.ndjson"
compare Strand 0
wrap_domain() {
    jq -sc --argjson path "$2" --argjson body "$3" '
        .[-1] as $group | ($group.inductive | getpath($path)) as $id |
        .[:-1][], {il:4,succ:2}, {ie:56,sort:4},
        {ie:57,letE:{name:3,type:56,value:0,body:$body,nondep:false}},
        (.[] | select(.ie == $id) | .ie = 58 |
            if .lam then .lam.type = 57 else .forallE.type = 57 end),
        ($group | .inductive |= setpath($path; 58))
    ' "$out/Strand.ndjson" > "$out/$1.ndjson"
}
wrap_domain ctorLet '["ctors",1,"type"]' 3
wrap_domain wrongCtorLevel '["ctors",1,"type"]' 56
wrap_domain recLet '["recs",0,"type"]' 3
wrap_domain ruleLet '["recs",0,"rules",0,"rhs"]' 3
compare ctorLet 0
compare wrongCtorLevel 1 'application type mismatch'
compare recLet 1 'Invalid recursor Strand.rec'
compare ruleLet 1 'Invalid recursor Strand.rec'

LEANFISH_TEST_BIN="$binary" LEANFISH_TEST_LEANCHECKER=leanchecker-paranoid \
    cargo test --locked --test cli inductives::let_ -- --nocapture --test-threads=1 \
    2>&1 | tee "$out/lets.log"
[[ $(grep -c 'Lean default kernel accepts the solution' "$out/lets.log") == 4 ]]
[[ $(grep -Fc 'Invalid recursor NBox.rec' "$out/lets.log") == 4 ]]

LEANFISH_TEST_BIN="$binary" LEANFISH_TEST_LEANCHECKER=leanchecker-paranoid \
    cargo test --locked --test cli recursive::selector_ -- --nocapture --test-threads=1 \
    2>&1 | tee "$out/selectors.log"
[[ $(grep -c 'Lean default kernel accepts the solution' "$out/selectors.log") == 3 ]]
[[ $(grep -Fc 'Invalid recursor Branch.rec' "$out/selectors.log") == 3 ]]

LEANFISH_TEST_BIN="$binary" LEANFISH_TEST_LEANCHECKER=leanchecker-paranoid \
    cargo test --locked --test cli -- lets::let_type lets::let_reduction --nocapture --test-threads=1 \
    2>&1 | tee "$out/ordinary-lets.log"
[[ $(grep -Fc 'Lean default kernel accepts the solution' "$out/ordinary-lets.log") == 4 ]]
[[ $(grep -Fc 'Lean default kernel rejects the solution' "$out/ordinary-lets.log") == 4 ]]

bash scripts/check-eta.sh "$binary" --generated-only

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
sed 's/"arg":12,"fn":44/"arg":4,"fn":44/' "$out/composed.ndjson" > "$out/wrongField.ndjson"
sed 's/"name":11,"us":\[4\]/"name":11,"us":[0]/' "$out/composed.ndjson" > "$out/wrongLevel.ndjson"
sed 's/"arg":7,"fn":2/"arg":3,"fn":2/' "$out/dataControl.ndjson" > "$out/notProofs.ndjson"
sed 's/"arg":2,"fn":45/"arg":1,"fn":45/; s/"arg":26,"fn":58/"arg":25,"fn":58/' "$out/neutralK.ndjson" > "$out/distinctEndpoints.ndjson"
sed 's/"hasEta":true/"hasEta":false/' "$out/neutralEta.ndjson" > "$out/noEta.ndjson"
sed 's/"arg":7,"fn":18/"arg":15,"fn":18/' "$out/neutralEta.ndjson" > "$out/wrongMinor.ndjson"
for name in wrongField wrongLevel notProofs distinctEndpoints noEta wrongMinor; do
    compare "$name" 1
done
