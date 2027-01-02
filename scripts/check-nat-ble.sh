set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:---fixtures}
run() {
    local tree=$1
    shift
    local options=()
    if [[ $mode == --paired ]]; then
        options=(--manifest-path "$tree/Cargo.toml" --target-dir "$tree/target")
    fi
    printf '%s\n' "$@" | cargo test "${options[@]}" --release --locked --lib \
        structures::frozen_progress -- --ignored --exact --nocapture > "$tree/progress" 2> "$tree/trace" || {
        cat "$tree/trace" >&2
        return 1
    }
}

check_comparisons() {
    local left
    grep -E '^ble auth=true work=[0-9]+$' "$work/trace"
    for left in 55297 1114113; do
        grep -E "^ble $left <= 4294967296: true work=[0-9]{1,4}$" "$work/trace"
    done
}

check_prefix() {
    local prefix=$1 status=0 stop
    if [[ ! -f $prefix || $(awk 'END {print NR}' < "$prefix") != 11260 ]]; then
        echo "Expected the 11260-record Mathlib prefix at $prefix" >&2
        exit 1
    fi
    env -i PATH='' "$binary" < "$prefix" || status=$?
    echo "Mathlib prefix: release exit $status"
    run "$work" "$prefix"
    cat "$work/progress"
    case $status in
        0)
            grep -Fxq -- "$prefix: Ok(())" "$work/progress"
            grep -Eq '^inputs=1 parsed=11260 verified=[1-9][0-9]* ' "$work/progress"
            ;;
        2)
            stop=$(sed -nE 's/^.*: parsed=[0-9]+ verified=[1-9][0-9]* first unsupported ([0-9]+) .*/\1/p' "$work/progress")
            [[ $stop =~ ^[1-9][0-9]*$ ]] && (( stop > 11086 && stop <= 11260 )) || {
                echo 'Expected first unsupported record after 11086' >&2
                exit 1
            }
            ;;
        *) exit 1 ;;
    esac
    check_comparisons
}

if [[ $mode == --paired ]]; then
    inputs=$(realpath -m "${2:-target/operator-inputs}")
    prefix=$inputs/mathlib-11260.ndjson
    if [[ ! -s $prefix || ! -d $inputs/trial332/src ]]; then
        echo "Missing paired inputs: need mathlib-11260.ndjson and trial332/src under $inputs" >&2
        exit 1
    fi
    base=$(bash scripts/stage-nat-ble.sh "$inputs/trial332" --baseline)
    work=$(bash scripts/stage-nat-ble.sh "$inputs/trial332")
    trap 'rm -rf "$base" "$work"' EXIT
    run "$base" "$prefix"
    grep -F 'verified=413 first unsupported 11086 thm: work budget' "$base/progress"
    grep -F 'declaration NameId(1817) remaining=0 Err(Unsupported("work budget"))' "$base/trace"
    run "$work" "$prefix"
    grep -F 'verified=415 first unsupported 11108 def: work budget' "$work/progress"
    remaining=$(sed -nE 's/^declaration NameId\(1817\) remaining=([1-9][0-9]+) Ok.*/\1/p' "$work/trace")
    [[ $remaining =~ ^[0-9]+$ ]] && (( remaining < 100000 )) || exit 1
    echo "isValidChar_UInt32 work=$((100000 - remaining))/100000"
    check_comparisons
    exit 0
fi

[[ $mode == --fixtures || $mode == --integrated ]]
bin=$(lean --print-prefix)/bin
[[ $("$bin/lean" --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
mkdir -p target
work=$(mktemp -d "$PWD/target/ble-fixtures.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
"$bin/lean" -R tests/fixtures -o "$work/NatBle.olean" tests/fixtures/NatBle.lean
export LEAN_PATH=$work
"$bin/leanexport" NatBle -- bleFirst bleSecond bleReverse bleEqual bleWide bleBase bleOther bleOpen \
    bleCarry bleClosedZero > "$work/ok.ndjson"
"$bin/leanchecker" --from-export "$work/ok.ndjson"
cargo build --release --locked --bin leanfish
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
env -i PATH='' "$binary" < "$work/ok.ndjson"
run "$work" "$work/ok.ndjson"
grep -F 'ok.ndjson: Ok(())' "$work/progress"
[[ $(grep -c '^ble .* <= ' "$work/trace") == 7 ]]
[[ $(grep -c '^ble auth=true ' "$work/trace") == 7 ]]
check_comparisons
grep -F 'ble 18446744073709551616 <= 18446744073709551615: false' "$work/trace"
grep -F 'ble 100000000000000000000 <= 99999999999999999999: false' "$work/trace"
grep -F 'ble 0 <= _: true' "$work/trace"
oversized=1$(printf '%0100000d' 0)
"$bin/leanexport" NatBle -- bleLazyRight bleLazyLeft bleLazyStep bleMixedRight bleMixedSteps \
    bleMixedLeft bleMixedEqual bleMixedShort > "$work/lazy-small.ndjson"
grep -qF '"natVal":"37"' "$work/lazy-small.ndjson"
sed 's/"natVal":"37"/"natVal":"'"$oversized"'"/' "$work/lazy-small.ndjson" > "$work/lazy.ndjson"
"$bin/leanchecker" --from-export "$work/lazy.ndjson"
env -i PATH='' "$binary" < "$work/lazy.ndjson"
run "$work" "$work/lazy.ndjson"
grep -F 'lazy.ndjson: Ok(())' "$work/progress"
[[ $(grep -Fc 'ble 0 <= _: true' "$work/trace") == 4 ]]
[[ $(grep -Fc 'ble succ _ <= 0: false' "$work/trace") == 2 ]]
grep -F 'ble 1 <= 1: true' "$work/trace"
grep -F 'ble 2 <= 1: false' "$work/trace"
"$bin/leanexport" NatBle -- blePredecessor > "$work/predecessor.ndjson"
"$bin/leanchecker" --from-export "$work/predecessor.ndjson"
env -i PATH='' "$binary" < "$work/predecessor.ndjson"
run "$work" "$work/predecessor.ndjson"
grep -F 'predecessor.ndjson: Ok(())' "$work/progress"
grep -F 'ble 100000000000000000000 <= 99999999999999999999: false' "$work/trace"
"$bin/leanexport" NatBle -- bleBase bleOther bleOpen > "$work/open.ndjson"
"$bin/leanchecker" --from-export "$work/open.ndjson"
env -i PATH='' "$binary" < "$work/open.ndjson"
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
        over-budget) grep -q '^ble auth=true' "$work/trace" ;;
        forged|base|other|step|swapped-bool) grep -q '^ble auth=false' "$work/trace" ;;
    esac
    if grep -q '^ble .* <= ' "$work/trace"; then exit 1; fi
}
invalid='Err(Invalid("product type mismatch"))'
fallback='thm: scoped product limit'
mutate forged 's/"body":313,/"body":45,/' "$invalid"
mutate base 's/"body":47,"name":87/"body":45,"name":87/' "$fallback"
mutate other 's/"body":45,"name":87/"body":47,"name":87/' "$fallback"
mutate step 's/"arg":2,"fn":297/"arg":63,"fn":297/' "$invalid"
mutate matcher 's/"body":126,"name":83/"body":125,"name":83/' "$invalid"
mutate swapped-bool '64s/"false"/"true"/;65s/"true"/"false"/' "$fallback"
mutate swapped-nat '88s/"zero"/"succ"/;89s/"succ"/"zero"/' 'natVal: unchecked natural type' 0
mutate bad-rule 's/"rhs":56}/"rhs":59}/' 'Err(Invalid("inductive eliminator or rule"))'
mutate wrong-result 's/"arg":47,"fn":389/"arg":45,"fn":389/' "$invalid"
mutate over-budget "s/4294967296/$oversized/" 'thm: scoped product limit' 0
run "$work" "$work"/{ok,forged,ok}.ndjson
[[ $(grep -Fc 'ok.ndjson: Ok(())' "$work/progress") == 2 ]]
grep -F "forged.ndjson: $invalid" "$work/progress"
grep -F 'ble auth=false' "$work/trace"
if [[ $mode == --integrated ]]; then
    echo 'Pinned Nat.ble fixtures passed'
    check_prefix "${2:-target/operator-inputs/mathlib-11260.ndjson}"
fi
