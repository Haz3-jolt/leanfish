set -euo pipefail
cd "$(dirname "$0")/.."
cargo test --locked --lib enumeration
cargo build --locked --release
python3 scripts/check-enumerations.py "${CARGO_TARGET_DIR:-target}/release/leanfish" "$@"
