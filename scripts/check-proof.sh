set -euo pipefail
cd "$(dirname "$0")/.."
version=$(kani --version)
if [[ ${version%%$'\n'*} != 'Kani Rust Verifier 0.69.0 (standalone)' ]]; then
    echo 'Install kani-verifier 0.69.0 and run kani setup first' >&2
    exit 1
fi
ulimit -v 4194304
for harness in lookup_selection_and_lift application_and_substitution; do
    timeout -k 10s 120s kani src/context.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
timeout -k 10s 120s kani src/level/atom.rs --target-dir target/proof --harness guarded_level_rules --exact --output-format terse
for harness in kernel::definition::complete_signature level::product_universes; do
    timeout -k 10s 120s cargo kani --lib --target-dir target/proof --harness "$harness" --exact --output-format terse
done
