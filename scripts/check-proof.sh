set -euo pipefail
cd "$(dirname "$0")/.."
version=$(kani --version)
if [[ ${version%%$'\n'*} != 'Kani Rust Verifier 0.69.0 (standalone)' ]]; then
    echo 'Install kani-verifier 0.69.0 and run kani setup first' >&2
    exit 1
fi
kani src/context.rs --target-dir target/proof --harness lookup_selection_and_lift --exact --output-format terse
