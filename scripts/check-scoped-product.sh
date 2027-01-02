set -euo pipefail
cd "$(dirname "$0")/.."
bin=$(lean --print-prefix)/bin
[[ $("$bin/lean" --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
cargo build --locked --release --bin leanfish
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
mkdir -p target
work=$(mktemp -d "$PWD/target/scoped.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
"$bin/lean" -R tests/fixtures -o "$work/ScopedProduct.olean" tests/fixtures/ScopedProduct.lean
export LEAN_PATH=$work
"$bin/leanexport" ScopedProduct -- scopedZero scopedZeroBase scopedSmall scopedAliasResult \
    scopedBoundary scopedWide scopedLocal scopedOpen > "$work/powers.ndjson"
"$bin/leanexport" ScopedProduct -- scopedSmall > "$work/small.ndjson"
"$bin/leanexport" ScopedProduct -- scopedOverflow > "$work/overflow.ndjson"
"$bin/leanexport" Init -- Char.ofNatAux > "$work/char.ndjson"
python3 scripts/check-scoped-product.py fixtures "$work" "${ARENA_ARCHIVE:-}" "${1:---all}"

while read -r label expected reference; do
    file="$work/$label.ndjson"
    status=0
    "$bin/leanchecker" --from-export "$file" > "$work/lean" 2>&1 || status=$?
    echo "$label: Lean=$status"
    if [[ $status != "$reference" ]]; then cat "$work/lean"; exit 1; fi
    case $label in
        unequal|wrong-proof) grep -Fq '(kernel) declaration type mismatch' "$work/lean" ;;
        forged) grep -Fq '(kernel) application type mismatch' "$work/lean" ;;
    esac
    status=0
    env -i PATH='' "$binary" < "$file" 2> "$work/reason" || status=$?
    echo "$label: release=$status $(cat "$work/reason")"
    [[ $status == "$expected" ]]
    case $status in
        0) [[ ! -s $work/reason ]] ;;
        1) grep -q '^invalid:' "$work/reason" ;;
        2) grep -q '^unsupported:' "$work/reason" ;;
    esac
done < "$work/cases"
