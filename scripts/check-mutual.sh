set -euo pipefail
cd "$(dirname "$0")/.."
cargo build --release --locked
binary=$(realpath "${CARGO_TARGET_DIR:-target}/release/leanfish")
LEANFISH_TEST_BIN="$binary" cargo test --locked --test mutual
cargo test --locked --test cli inductives

mkdir -p target
scratch=$(mktemp -d target/mutual.XXXXXX)
trap 'rm -rf "$scratch"' EXIT
lean -R tests/fixtures -o "$scratch/Mutual.olean" tests/fixtures/Mutual.lean
LEAN_PATH="$scratch" leanexport Mutual -- Twig PathA > "$scratch/good"
cmp tests/fixtures/mutual.ndjson "$scratch/good"
leanchecker --from-export /dev/stdin < "$scratch/good"

sed 's/"body":1,"name":7,"type":2/"body":2,"name":7,"type":2/' "$scratch/good" > "$scratch/bad"
reject_owner() {
    local status=0
    "$@" > "$scratch/error" 2>&1 || status=$?
    [[ $status == 1 ]]
    grep -F "(kernel) invalid return type for 'Bud.sprout'" "$scratch/error"
}
reject_owner lean tests/fixtures/BadMutual.lean
reject_owner leanchecker --from-export /dev/stdin < "$scratch/bad"

for case in good bad; do
    status=0
    env -i PATH= "$binary" < "$scratch/$case" > "$scratch/out" 2> "$scratch/error" || status=$?
    [[ $status == 2 && ! -s $scratch/out ]]
    printf 'leanfish %s: ' "$case"
    grep '^unsupported:' "$scratch/error"
done
