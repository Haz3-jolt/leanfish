set -euo pipefail
cd "$(dirname "$0")/.."
bash scripts/test-kani-concurrency.sh
source scripts/kani-lock.sh
sysroot=$(rustc --print sysroot)
(
    work=$(mktemp -d)
    trap 'chmod u+w "$work"; rm -rf "$work"' EXIT
    export RUSTUP_HOME="$work"
    unset RUSTUP_TOOLCHAIN
    rustup toolchain link provisioned "$sysroot"
    rustup default provisioned
    chmod a-w "$work"

    bash scripts/setup-kani.sh
    git check-ignore -q target/rustup
    [[ -w target/rustup ]]
    [[ $(RUSTUP_HOME="$PWD/target/rustup" rustc --print sysroot) == "$sysroot" ]]
    bash scripts/check-proof.sh
)
[[ $(rustc --print sysroot) == "$sysroot" ]]
cargo check --locked --workspace
