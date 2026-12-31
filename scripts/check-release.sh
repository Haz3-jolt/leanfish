set -euo pipefail
binary=${1:?usage: bash scripts/check-release.sh target/release/leanfish}
[[ -f $binary && -x $binary ]]
LEANFISH_TEST_BIN=$(realpath "$binary")
export LEANFISH_TEST_BIN
cd "$(dirname "$0")/.."
cargo test --locked --test cli
