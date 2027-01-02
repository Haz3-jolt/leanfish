set -euo pipefail
cd "$(dirname "$0")/.."
work=target/naturals
mkdir -p "$work"
export LEAN_PATH="$work"
[[ $(lean --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
lean tests/fixtures/NaturalChecks.lean
lean -R tests/fixtures -o "$work/Naturals.olean" tests/fixtures/Naturals.lean
leanexport Naturals -- rawZero rawOne rawTwo rawBig rawNext ctorZero ctorOne ctorTwo > "$work/literals.ndjson"
cmp tests/fixtures/naturals.ndjson "$work/literals.ndjson"
leanexport Naturals -- beforeNat transportZero > "$work/equality.ndjson"
leanexport Naturals -- recZero recDependent recLarge recBoundary > "$work/recursors.ndjson"
leanexport Naturals -- recPositive > "$work/positive.ndjson"
cargo build --locked --release --bin leanfish
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
for input in literals equality recursors positive; do
    leanchecker --from-export "$work/$input.ndjson"
    "$binary" < "$work/$input.ndjson"
done
sed 's/"natVal":"0"/"natVal":"1"/' "$work/equality.ndjson" > "$work/unequal.ndjson"
sed 's/"type":1,"value":39/"type":0,"value":39/' "$work/literals.ndjson" > "$work/wrong-type.ndjson"
sed 's/"natVal":"5"/"natVal":"4"/' "$work/positive.ndjson" > "$work/wrong-result.ndjson"
sed 's/"arg":47,"fn":44/"arg":43,"fn":44/' "$work/positive.ndjson" > "$work/bad-minor.ndjson"
sed 's/"rhs":35/"rhs":24/' "$work/positive.ndjson" > "$work/bad-rule.ndjson"
for input in unequal wrong-type wrong-result bad-minor bad-rule; do
    status=0
    leanchecker --from-export "$work/$input.ndjson" > "$work/lean.log" 2>&1 || status=$?
    [[ $status == 1 ]]
    case $input in
        bad-minor) grep -F '(kernel) application type mismatch' "$work/lean.log" ;;
        bad-rule) grep -F 'Invalid recursor Nat.rec' "$work/lean.log" ;;
        *) grep -F '(kernel) declaration type mismatch' "$work/lean.log" ;;
    esac
    status=0
    "$binary" < "$work/$input.ndjson" 2> "$work/rust.log" || status=$?
    [[ $status == 1 ]]
    grep -F 'invalid:' "$work/rust.log"
done
leanexport Naturals -- OptionalField > "$work/optional.ndjson"
leanchecker --from-export "$work/optional.ndjson"
status=0
"$binary" < "$work/optional.ndjson" 2> "$work/rust.log" || status=$?
[[ $status == 2 ]]
grep -Fx 'unsupported: optional constructor field' "$work/rust.log"
forged="$work/forged.ndjson"
leanexport Naturals -- Pretender | sed 's/"str":"Pretender"/"str":"Nat"/' > "$forged"
"$binary" < "$forged"
index=$(grep -c '"ie":' "$forged")
name=$(($(grep -c '"in":' "$forged") + 1))
cat >> "$forged" <<EOF
{"in":$name,"str":{"pre":0,"str":"forgedValue"}}
{"ie":$index,"natVal":"1"}
{"def":{"all":[$name],"hints":"abbrev","levelParams":[],"name":$name,"safety":"safe","type":1,"value":$index}}
EOF
leanchecker --from-export "$forged"
status=0
"$binary" < "$forged" 2> "$work/rust.log" || status=$?
[[ $status == 2 ]]
grep -Fx 'unsupported: unchecked natural type' "$work/rust.log"
