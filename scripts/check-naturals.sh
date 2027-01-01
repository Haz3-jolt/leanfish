set -euo pipefail
cd "$(dirname "$0")/.."
work=target/naturals
mkdir -p "$work"
export LEAN_PATH="$work"
[[ $(lean --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
lean -R tests/fixtures -o "$work/Naturals.olean" tests/fixtures/Naturals.lean
leanexport Naturals -- rawZero rawOne rawTwo rawBig rawNext ctorZero ctorOne ctorTwo > "$work/literals.ndjson"
cmp tests/fixtures/naturals.ndjson "$work/literals.ndjson"
leanexport Init.Prelude -- Nat > "$work/nat.ndjson"
leanexport Naturals -- beforeNat transportZero transportTwo transportBig > "$work/equality.ndjson"
leanexport Naturals -- applyTwo > "$work/application.ndjson"
lean tests/fixtures/NaturalChecks.lean
if lean tests/fixtures/BadNaturals.lean > "$work/bad.log" 2>&1; then
    exit 1
fi
grep -F "error: (kernel) declaration type mismatch, 'badType'" "$work/bad.log"
[[ $(grep -c 'error: Type mismatch' "$work/bad.log") == 2 ]]
cargo build --locked --release --bin leanfish
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
for input in nat literals equality application; do
    leanchecker --from-export "$work/$input.ndjson"
    "$binary" < "$work/$input.ndjson"
done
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
sed 's/"natVal":"2"/"natVal":"1"/' "$work/equality.ndjson" > "$work/unequal.ndjson"
sed 's/"natVal":"2"/"natVal":"1"/' "$work/application.ndjson" > "$work/wrong-argument.ndjson"
sed 's/"type":1,"value":36/"type":0,"value":36/' "$work/literals.ndjson" > "$work/wrong-type.ndjson"
for input in unequal wrong-type wrong-argument; do
    status=0
    leanchecker --from-export "$work/$input.ndjson" > "$work/lean.log" 2>&1 || status=$?
    [[ $status == 1 ]]
    if [[ $input == wrong-argument ]]; then
        grep -F '(kernel) application type mismatch' "$work/lean.log"
    else
        grep -F '(kernel) declaration type mismatch' "$work/lean.log"
    fi
    status=0
    "$binary" < "$work/$input.ndjson" 2> "$work/rust.log" || status=$?
    [[ $status == 1 ]]
    grep -F 'invalid:' "$work/rust.log"
done
LEANFISH_TEST_BIN="$binary" cargo test --locked --test cli naturals
