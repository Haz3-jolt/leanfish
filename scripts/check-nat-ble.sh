set -euo pipefail
cd "$(dirname "$0")/.."
inputs=$(realpath "${1:-target/operator-inputs}")
prefix=$inputs/mathlib-11260.ndjson
[[ -s $prefix && -d $inputs/trial332/src ]]
bin=$(lean --print-prefix)/bin
[[ $("$bin/lean" --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
base=$(bash scripts/stage-nat-ble.sh "$inputs/trial332" --baseline)
work=$(bash scripts/stage-nat-ble.sh "$inputs/trial332")
trap 'rm -rf "$base" "$work"' EXIT
run() {
    local tree=$1
    shift
    printf '%s\n' "$@" | cargo test --manifest-path "$tree/Cargo.toml" --target-dir "$tree/target" --release --locked --lib \
        structures::frozen_progress -- --ignored --exact --nocapture > "$tree/progress" 2> "$tree/trace" || {
        cat "$tree/trace" >&2
        return 1
    }
}

run "$base" "$prefix"
grep -F 'verified=413 first unsupported 11086 thm: work budget' "$base/progress"
grep -F 'declaration NameId(1817) remaining=0 Err(Unsupported("work budget"))' "$base/trace"
run "$work" "$prefix"
grep -F 'verified=415 first unsupported 11108 def: work budget' "$work/progress"
grep -E '^declaration NameId\(1817\) remaining=[1-9][0-9]+ Ok' "$work/trace"
for left in 55297 1114113; do
    grep -E "^ble $left <= 4294967296: true work=[0-9]{1,4}$" "$work/trace"
done

"$bin/lean" -R tests/fixtures -o "$work/NatBle.olean" tests/fixtures/NatBle.lean
export LEAN_PATH=$work
"$bin/leanexport" NatBle -- bleFirst bleSecond bleReverse bleEqual bleWide bleBase bleOther bleOpen \
    bleCarry bleClosedZero > "$work/ok.ndjson"
"$bin/leanchecker" --from-export "$work/ok.ndjson"
cargo build --manifest-path "$work/Cargo.toml" --target-dir "$work/target" --release --locked --bin leanfish
binary=$work/target/release/leanfish
env -i PATH='' "$binary" < "$work/ok.ndjson"
run "$work" "$work/ok.ndjson"
grep -F 'ok.ndjson: Ok(())' "$work/progress"
[[ $(grep -c '^ble .* <= ' "$work/trace") == 7 ]]
grep -F 'ble 18446744073709551616 <= 18446744073709551615: false' "$work/trace"
grep -F 'ble 100000000000000000000 <= 99999999999999999999: false' "$work/trace"
grep -F 'ble 0 <= 1: true' "$work/trace"
"$bin/leanexport" NatBle -- bleBase bleOther bleOpen > "$work/open.ndjson"
run "$work" "$work/open.ndjson"
grep -F 'open.ndjson: Ok(())' "$work/progress"
if grep -q '^ble ' "$work/trace"; then exit 1; fi

mutate() {
    local label=$1 edit=$2 expected=$3 reference=${4:-1} status=0
    sed "$edit" "$work/ok.ndjson" > "$work/$label.ndjson"
    if cmp -s "$work/ok.ndjson" "$work/$label.ndjson"; then return 1; fi
    "$bin/leanchecker" --from-export "$work/$label.ndjson" > "$work/reference" 2>&1 || status=$?
    [[ $status == "$reference" ]]
    status=0
    env -i PATH='' "$binary" < "$work/$label.ndjson" 2> "$work/reason" || status=$?
    if [[ $expected == Err* ]]; then
        [[ $status == 1 ]] && grep -q '^invalid:' "$work/reason" || return 1
    else
        [[ $status == 2 ]] && grep -q '^unsupported:' "$work/reason" || return 1
    fi
    run "$work" "$work/$label.ndjson"
    grep -F "$expected" "$work/progress"
    case $label in
        wrong-result) grep -q '^ble 55297 <= 4294967296: true' "$work/trace"; return ;;
        forged|base|other|step|swapped-bool) grep -q '^ble auth=false' "$work/trace" ;;
    esac
    if grep -q '^ble .* <= ' "$work/trace"; then exit 1; fi
}
invalid='Err(Invalid("product type mismatch"))'
mutate forged 's/"body":313,/"body":45,/' "$invalid"
mutate base 's/"body":47,"name":87/"body":45,"name":87/' 'thm: work budget'
mutate other 's/"body":45,"name":87/"body":47,"name":87/' 'thm: work budget'
mutate step 's/"arg":2,"fn":297/"arg":63,"fn":297/' "$invalid"
mutate matcher 's/"body":126,"name":83/"body":125,"name":83/' "$invalid"
mutate swapped-bool '64s/"false"/"true"/;65s/"true"/"false"/' 'thm: work budget'
mutate swapped-nat '88s/"zero"/"succ"/;89s/"succ"/"zero"/' 'natVal: unchecked Nat' 0
mutate bad-rule 's/"rhs":56}/"rhs":59}/' 'Err(Invalid("inductive eliminator or rule"))'
mutate wrong-result 's/"arg":47,"fn":389/"arg":45,"fn":389/' "$invalid"
run "$work" "$work"/{ok,forged,ok}.ndjson
[[ $(grep -Fc 'ok.ndjson: Ok(())' "$work/progress") == 2 ]]
grep -F "forged.ndjson: $invalid" "$work/progress"
grep -F 'ble auth=false' "$work/trace"
