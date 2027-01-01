set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p target
lean --version | grep -F 4b0b4e960f459d46bcc702df65fcda065cba602f
if [[ ${1:-} == --width ]]; then
    python3 scripts/string-width.py
    cargo test --release --locked --lib export::string::prelude::tests::checked_byte_export \
        -- --ignored --exact --nocapture
    exit 0
fi
lean tests/fixtures/StringChecks.lean
for module in Strings ForgedStrings; do
    lean -R tests/fixtures -o "target/$module.olean" "tests/fixtures/$module.lean"
done
check_decline() {
    local status=0
    "$binary" < "$1" 2> target/string-decline.log || status=$?
    test "$status" = 2
    grep -Fx "unsupported: $2" target/string-decline.log
}
if [[ ${1:-} == --typing ]]; then
    LEAN_PATH=target leanexport Strings -- sampleText > target/string-typing.ndjson
    grep -q '"strVal":"aé"' target/string-typing.ndjson
    leanchecker-paranoid --from-export target/string-typing.ndjson
    sed -E 's/"ie":([0-9]+),"strVal":"aé"/"byteArrayVal":"61c3a9","ie":\1/' target/string-typing.ndjson > target/string-confusion.ndjson
    grep -q '"byteArrayVal":"61c3a9"' target/string-confusion.ndjson
    status=0
    leanchecker-paranoid --from-export target/string-confusion.ndjson || status=$?
    test "$status" = 1
    test "$(grep -c '"natVal":"8"' target/string-typing.ndjson)" = 1
    sed 's/"natVal":"8"/"natVal":"16"/' target/string-typing.ndjson > target/string-wide.ndjson
    leanchecker-paranoid --from-export target/string-wide.ndjson
    cargo build --release --locked
    binary="${CARGO_TARGET_DIR:-target}/release/leanfish"
    "$binary" < target/string-typing.ndjson
    check_decline target/string-confusion.ndjson 'byte array literal'
    check_decline target/string-wide.ndjson 'unchecked string prelude'
    cargo test --release --locked --lib export::string::prelude::tests::checked_string_export \
        -- --ignored --exact --nocapture < target/string-typing.ndjson
    exit 0
fi
LEAN_PATH=target leanexport Strings -- sampleBytes escapedBytes emptyBytes > target/strings.ndjson
grep -E '"(strVal|byteArrayVal)"' target/strings.ndjson | sed -E 's/"ie":[0-9]+/"ie":7/' | cmp tests/fixtures/string-literals.ndjson -
LEAN_PATH=target leanexport --export-unsafe ForgedStrings -- String impossible ByteArray impossibleBytes > target/forged-strings.ndjson
test "$(grep -c '"safety":"unsafe"' target/forged-strings.ndjson)" = 2
grep -q '"strVal":"x"' target/forged-strings.ndjson
grep -q '"byteArrayVal":"ff"' target/forged-strings.ndjson
leanchecker-paranoid --from-export target/strings.ndjson
status=0
leanchecker-paranoid --from-export target/forged-strings.ndjson > target/forged-strings.log 2>&1 || status=$?
test "$status" = 1
grep -F "(kernel) unknown constant 'String'" target/forged-strings.log
if lean tests/fixtures/BadStrings.lean > target/bad-strings.log 2>&1; then exit 1; fi
test "$(grep -c 'error: Type mismatch' target/bad-strings.log)" = 3

cargo build --release --locked
binary="${CARGO_TARGET_DIR:-target}/release/leanfish"
LEANFISH_TEST_BIN="$binary" cargo test --locked string
frontier=$(bash scripts/check-structures.sh --frontier target/strings.ndjson "$binary")
grep -F 'accepted_inductive_prefix=149' <<< "$frontier"
grep -F 'first_unsupported=221 variant=proj reason=expression' <<< "$frontier"
check_decline target/strings.ndjson 'expression'
check_decline target/forged-strings.ndjson 'definition safety'
