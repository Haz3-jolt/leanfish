set -euo pipefail
cd "$(dirname "$0")/.."

mkdir -p target
mkdir target/replay
trap 'rm -r target/replay' EXIT
mkdir target/replay/{base,fixtures}
git archive HEAD | tar -x -C target/replay/base
cp tests/fixtures/{nbox,magma}.ndjson target/replay/fixtures/

printf '%s\n' target/replay/fixtures/{nbox,magma}.ndjson |
    bash scripts/replay-inputs.sh > target/replay/inputs
printf '%s\n' "$PWD"/target/replay/fixtures/{magma,nbox}.ndjson > target/replay/expected
diff -u target/replay/expected target/replay/inputs

check_paths() {
    cargo test "$@" --release --locked --lib structures::frozen_progress -- \
        --ignored --exact --nocapture < target/replay/inputs |
        sed -n 's|^[^/]*\(/.*\.ndjson\): .*|\1|p' |
        diff -u target/replay/expected -
}

check_paths
CARGO_TARGET_DIR="$PWD/target/replay-base-build" check_paths --manifest-path target/replay/base/Cargo.toml
