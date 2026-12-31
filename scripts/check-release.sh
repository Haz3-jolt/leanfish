set -euo pipefail
binary=${1:?usage: bash scripts/check-release.sh target/release/leanfish}
if [[ $binary == target/release/leanfish && ! -e $binary && ! -L $binary && -n ${CARGO_TARGET_DIR:-} ]]; then
    binary="$CARGO_TARGET_DIR/release/leanfish"
fi
[[ -f $binary && -x $binary ]]
LEANFISH_TEST_BIN=$(realpath "$binary")
export LEANFISH_TEST_BIN
cd "$(dirname "$0")/.."
cargo test --locked --test cli
