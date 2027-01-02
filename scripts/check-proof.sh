{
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
projection=(cargo kani --lib --target-dir target/proof --harness export::projection::two_field_projection --exact --output-format terse)
timeout -k 10s 120s "${projection[@]}" --only-codegen
timeout -k 10s 120s "${projection[@]}" |
    awk '{ print }
         /^ *\*\* 2 of 2 cover properties satisfied$/ { covered = 1 }
         /^VERIFICATION:- SUCCESSFUL$/ { verified = 1 }
         END { exit !(covered && verified) }' || {
    status=${PIPESTATUS[0]}
    if (( status != 0 )); then
        echo "two_field_projection: verifier exited with status $status" >&2
        exit "$status"
    fi
    echo 'two_field_projection: expected successful verification and both covers' >&2
    exit 1
}
timeout -k 10s 120s kani src/export/inductive/arity.rs --target-dir target/proof --harness counts_leading_products --exact --output-format terse
for harness in prerequisite_gate provenance_and_universes computation; do
    timeout -k 10s 120s kani src/quotient.rs --target-dir target/proof --harness "proofs::$harness" --exact --output-format terse
done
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
timeout -k 10s 120s kani src/kernel/product/native/ble.rs --target-dir target/proof --harness decimal_comparison --exact --output-format terse
for harness in export::inductive::{motive_universes,schema::binder_relocation,formation::elimination_permissions} \
               export::projection::parameter_selection_and_lift \
               kernel::prefix_reuse_matches_validation kernel::borrowed_tail_checks_both_variables \
               kernel::beta::checked_head_step{,_short,_under_binder,_under_two_binders} \
               export::v31::proofs::exact_version export::v31::proofs::polymorphic_values \
               export::recursive::direct_call_operand \
               export::inductive::formation::{singleton_elimination,saturated_selector,optional_field_annotation} \
               export::inductive::schema::proofs::{prefix_application,structure_formation,structure_rule} \
               export::structure::natural::natural_identity natural::{decimal_and_typing,decimal_overflow} \
               indexed::schema::proof::indexed_{constructor,elimination,computation} \
               kernel::eta::proofs::fresh_index kernel::eta::proofs::typed_expansion \
               kernel::safety::safety_permissions kernel::safety::safe_prefix_publication \
               kernel::definition::complete_signature level::product_universes \
               kernel::delta::checked_delta_step \
               nat_eligibility::proof::{addition_and_scope,multiplication_dependency,ordered_equality} \
               kernel::recursor_key kernel::saturated_spine kernel::structure::structure_application \
               kernel::enumeration::{enumeration_application,enumeration_forwarding} \
               export::inductive::elim::proof::{prop_elimination_scope,prop_motive_matches_scope} \
               kernel::product::conversion::proofs::{natural_successor,beta_zeta,projection_and_iota,structure_eta_guard,proof_irrelevance} \
               kernel::product::conversion::proofs::whnf_budget \
               kernel::product::native::power::proofs::{authorization,power_step,power_bounds} \
               kernel::product::proofs::{formation,scoped_lookup,application,binder_cutoffs,aligned_binders,variable_lift,variable_edits} \
               kernel::product::proofs::{spine_edits,let_and_projection_cutoffs,projection_selection,let_lookup,nested_zeta}; do
    timeout -k 10s 120s cargo kani --lib --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in lifted_field structure_rule field_parameters telescope_arguments; do
    timeout -k 10s 120s kani src/export/structure/schema.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in only_uniform_direct_fields recursive_calls_in_field_order; do
    timeout -k 10s 120s kani src/export/recursive/field.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in strictly_positive_function_fields occurrence::higher_order_ih_preserves_bindings; do
    RUSTFLAGS=--edition=2024 timeout -k 10s 120s kani examples/recursive/proofs.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in eligibility multiplication division gcd; do
    timeout -k 10s 120s cargo kani --lib --target-dir target/proof --harness "kernel::nat_mul_div::proof::$harness" --exact --output-format terse
done
for harness in uniform_prefix_at_depth no_family_in_indices; do
    timeout -k 10s 120s kani examples/recursive_indexed/spine.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
for harness in eligible_positions nested_spines; do
    timeout -k 10s 120s kani examples/nested/rules.rs --target-dir target/proof --harness "$harness" --exact --output-format terse
done
exit
}
