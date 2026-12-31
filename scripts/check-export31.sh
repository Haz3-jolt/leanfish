set -euo pipefail
old=$(realpath "${1:?pass Lean 4.37.1 bin directory}")
current=$(realpath "${2:?pass Lean 4.38.0-rc1 bin directory}")
binary=$(realpath "${3:-${CARGO_TARGET_DIR:-target}/release/leanfish}")
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

generate() {
    lean -R tests/fixtures -o "$work/$1.olean" "tests/fixtures/$1.lean"
    LEAN_PATH="$work" leanexport "$1" -- "$2" > "$work/$2.$profile"
    leanchecker --from-export "$work/$2.$profile"
    "$binary" < "$work/$2.$profile"
}

expect_mismatch() {
    local status=0
    "$1/leanchecker" --from-export "$2" > "$work/log" || status=$?
    [[ $status == 1 ]]
    grep -F '(kernel) declaration type mismatch' "$work/log"
}

for profile in 31 32; do
    if [[ $profile == 31 ]]; then
        tools=$old
        fixture=identity31
    else
        tools=$current
        fixture=identity
    fi
    export PATH="$tools:$PATH"
    generate Identity propId
    cmp "tests/fixtures/$fixture.ndjson" "$work/propId.$profile"
    generate Definitions sortAtSucc
    sed 's/"body":1,"name":3/"body":2,"name":3/' "$work/propId.$profile" > "$work/wrong"
    expect_mismatch "$tools" "$work/wrong"
    status=0
    "$binary" < "$work/wrong" 2> "$work/log" || status=$?
    [[ $status == 1 ]]
    grep -Fx 'invalid: proof type mismatch' "$work/log"
done
cmp <(tail -n +2 "$work/sortAtSucc.31") <(tail -n +2 "$work/sortAtSucc.32")
generate Universes polyId
generate Export31 polyArrow
expect_mismatch "$old" "$work/polyId.32"
expect_mismatch "$old" "$work/polyArrow.32"
