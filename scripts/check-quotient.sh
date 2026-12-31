set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p target
cargo build --locked --release
bin="${CARGO_TARGET_DIR:-target}/release/leanfish"
LEANFISH_TEST_BIN="$bin" cargo test --locked quotient

lean -R tests/fixtures -o target/Quotient.olean tests/fixtures/Quotient.lean
for name in makeClass liftClass indClass; do
    export_file="target/$name.ndjson"
    LEAN_PATH=target leanexport Quotient -- "$name" > "$export_file"
    head -n 1 "$export_file" | grep -Fq '4b0b4e960f459d46bcc702df65fcda065cba602f'
    status=0
    "$bin" < "$export_file" 2>target/quotient-stderr || status=$?
    [[ $status == 2 ]]
    grep '^unsupported:' target/quotient-stderr
done

status=0
lean tests/fixtures/BadQuotient.lean >target/quotient-errors 2>&1 || status=$?
[[ $status == 1 ]]
grep -F 'error:' target/quotient-errors
grep -F 'rfl' target/quotient-errors
grep -F 'Forged.Quot.mk' target/quotient-errors
