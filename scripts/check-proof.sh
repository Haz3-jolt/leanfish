set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/kani-lock.sh
source scripts/kani-env.sh
if [[ ! -x $KANI_HOME/bin/kani ]] || ! version=$(kani --version) ||
    [[ ${version%%$'\n'*} != 'Kani Rust Verifier 0.69.0 (standalone)' ]]; then
    echo 'Run bash scripts/setup-kani.sh to install Kani 0.69.0' >&2
    exit 1
fi
ulimit -v 4194304
timeout -k 10s 120s kani src/export/inductive/arity.rs --target-dir target/proof --harness counts_leading_products --exact --output-format terse
for harness in enumeration_telescope enumeration_elimination; do
    timeout -k 10s 120s kani src/export/inductive/enumeration/rules.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in lookup_selection_and_lift application_and_substitution; do
    timeout -k 10s 120s kani src/context.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
timeout -k 10s 120s kani src/level/atom.rs --target-dir target/proof --harness wide_parameter_rules --exact --output-format terse
timeout -k 10s 120s kani src/level/atom.rs --target-dir target/proof --harness guarded_level_rules --exact --output-format terse
timeout -k 10s 120s kani src/level/substitution.rs --target-dir target/proof --harness exact_simultaneous_bindings --exact --output-format terse
for harness in auxiliary_freshness auxiliary_binder_shift auxiliary_uniform_arguments auxiliary_inverse; do
    timeout -k 10s 120s kani examples/nested_aux/term.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in export::projection::parameter_selection_and_lift export::projection::two_field_projection \
               kernel::prefix_reuse_matches_validation kernel::borrowed_tail_checks_both_variables \
               export::v31::proofs::exact_version export::v31::proofs::polymorphic_values \
               export::recursive::direct_call_operand \
               export::inductive::motive_universes \
               export::structure::singleton::singleton_elimination \
               kernel::eta::proofs::fresh_index kernel::eta::proofs::typed_expansion \
               kernel::definition::complete_signature level::product_universes \
               kernel::structure::structure_application \
               kernel::enumeration::{enumeration_application,enumeration_forwarding} \
               kernel::product::proofs::{formation,scoped_lookup,application,binder_cutoffs,variable_edits}; do
    timeout -k 10s 120s cargo kani --lib --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in lifted_field structure_rule; do
    timeout -k 10s 120s kani src/export/structure/schema.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in only_uniform_direct_fields recursive_calls_in_field_order; do
    timeout -k 10s 120s kani src/export/recursive/field.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in proof::indexed_{constructor,elimination,computation}; do
    timeout -k 10s 120s kani src/indexed/schema.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in strictly_positive_function_fields occurrence::higher_order_ih_preserves_bindings; do
    RUSTFLAGS=--edition=2024 timeout -k 10s 120s kani examples/recursive/proofs.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
