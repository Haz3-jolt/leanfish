set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/kani-lock.sh
sysroot=$(rustc --print sysroot)
cargo install kani-verifier --version 0.69.0 --locked --root "$PWD/target/kani"

source scripts/kani-env.sh
rustup toolchain link provisioned "$sysroot"
rustup default provisioned
rustup set auto-self-update disable
rustup set profile minimal
kani setup
