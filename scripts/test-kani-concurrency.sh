set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R scripts "$work/"
cd "$work"
mkdir -p target/kani/bin
ln -s "$BASH" target/kani/bin/kani

cargo() {
    [[ $1 == install ]]
}
rustc() { echo "$PWD"; }
rustup() { :; }
kani() {
    local archive="$KANI_HOME/kani-release.tar.gz" contents
    if [[ $1 == setup ]]; then
        echo "$$" > "bundle-$$"
        tar czf "$archive" "bundle-$$"
        sleep 0.2
        if ! contents=$(tar xOzf "$archive" "bundle-$$") || [[ $contents != "$$" ]]; then
            echo 'Concurrent setup damaged the release archive' >&2
            return 1
        fi
        rm "$archive"
    else
        [[ $1 == --version && ! -e $archive ]] || return 1
        echo 'Kani Rust Verifier 0.69.0 (standalone)'
    fi
}
timeout() {
    local projection='-k 10s 120s cargo kani --lib --target-dir target/proof --harness export::projection::two_field_projection --exact --output-format terse'
    [[ $1 == -k && $2 == 10s && $3 == 120s ]]
    [[ $(ulimit -v) == 4194304 ]]
    [[ ! -e $KANI_HOME/kani-release.tar.gz ]]
    mkdir target/proving
    sleep 0.01
    if [[ $* == "$projection --only-codegen" ]]; then
        rmdir target/proving
        touch "target/compiled-$$"
        return "${build_status:-0}"
    fi
    echo "$*" >> "target/harnesses-$$"
    if [[ -f target/edited && $* == *'--harness application_and_substitution --exact'* ]]; then
        cat target/edited > scripts/check-proof.sh
        rm target/edited
    fi
    rmdir target/proving
    if [[ $* == "$projection" ]]; then
        echo 'Checking harness export::projection::two_field_projection...'
        if [[ ! -e target/compiled-$$ || -n ${no_verdict:-} ]]; then
            return "${projection_status:-124}"
        fi
        echo " ** ${projection_covers:-2} of 2 cover properties satisfied"
        echo "VERIFICATION:- ${projection_verdict:-SUCCESSFUL}"
        return "${projection_status:-0}"
    elif [[ $* == *application_and_substitution* ]]; then
        echo ' ** 0 of 1 failed'
        echo " ** ${substitution_covers:-6 of 6} cover properties satisfied"
        echo 'VERIFICATION:- SUCCESSFUL'
    fi
}
export -f cargo rustc rustup kani timeout

pids=()
for script in setup-kani setup-kani check-proof check-proof; do
    bash "scripts/$script.sh" >/dev/null &
    pids+=("$!")
done
status=0
for pid in "${pids[@]}"; do
    wait "$pid" || status=1
done
[[ $status == 0 && ! -e target/kani/kani-release.tar.gz ]]
application_command() {
    echo "-k 10s 120s kani src/context.rs --target-dir target/proof --harness $1 --exact --output-format terse"
}
application_command application_and_substitution > target/one-shot
for pid in "${pids[@]:2}"; do
    log="target/harnesses-$pid"
    [[ $(sort -u "$log" | wc -l) -ge 94 ]]
    grep -F application_and_substitution "$log" | diff -u target/one-shot -
    for harness in kernel::recursor_key kernel::saturated_spine kernel::structure::structure_application lifted_field structure_rule \
                   auxiliary_{freshness,binder_shift,uniform_arguments,inverse} decimal_comparison \
                   kernel::product::proofs::{let_lookup,nested_zeta} \
                   kernel::product::conversion::proofs::{natural_successor,beta_zeta,projection_and_iota,structure_eta_guard,proof_irrelevance} \
                   kernel::product::proofs::{aligned_binders,variable_lift,variable_edits,spine_edits,let_and_projection_cutoffs,projection_selection} \
                   export::inductive::formation::{singleton_elimination,saturated_selector,optional_field_annotation} \
                   field_parameters telescope_arguments export::projection::{parameter_selection_and_lift,two_field_projection} \
                   export::inductive::schema::proofs::{prefix_application,structure_formation,structure_rule} \
                   kernel::prefix_reuse_matches_validation kernel::delta::checked_delta_step \
                   nat_eligibility::proof::{addition_and_scope,multiplication_dependency,ordered_equality} \
                   proofs::{prerequisite_gate,provenance_and_universes,computation} \
                   enumeration_telescope enumeration_elimination \
                   export::inductive::{motive_universes,schema::binder_relocation,formation::elimination_permissions} \
                   kernel::enumeration::{enumeration_application,enumeration_forwarding} \
                   kernel::safety::{safety_permissions,safe_prefix_publication} \
                   kernel::nat_mul_div::proof::{eligibility,multiplication,division,gcd} \
                   export::inductive::elim::proof::{prop_elimination_scope,prop_motive_matches_scope} \
                   export::structure::natural::natural_identity natural::{decimal_and_typing,decimal_overflow} \
                   indexed::schema::proof::indexed_{constructor,elimination,computation} export::recursive::direct_call_operand \
                   strictly_positive_function_fields occurrence::higher_order_ih_preserves_bindings; do
        grep -Fq -- "--harness $harness --exact" "$log"
    done
    grep -Fxq -- '-k 10s 120s cargo kani --lib --target-dir target/proof --harness kernel::definition::complete_signature --exact --output-format terse' "$log"
    grep -Fxq -- '-k 10s 120s kani src/kernel/product/native/ble.rs --target-dir target/proof --harness decimal_comparison --exact --output-format terse' "$log"
    for harness in kernel::beta::checked_head_step{,_short,_under_binder,_under_two_binders}; do
        grep -Fxq -- "-k 10s 120s cargo kani --lib --target-dir target/proof --harness $harness --exact --output-format terse" "$log"
    done
    for harness in uniform_prefix_at_depth no_family_in_indices; do
        grep -Fxq -- "-k 10s 120s kani examples/recursive_indexed/spine.rs --target-dir target/proof --harness $harness --exact --output-format terse" "$log"
    done
    for harness in equation_binder_slots equation_recursive_arguments; do
        grep -Fxq -- "-k 10s 120s cargo kani --lib --target-dir target/proof --harness export::inductive::equation::proof::$harness --exact --output-format terse" "$log"
    done
    for harness in eligible_positions nested_spines; do
        grep -Fxq -- "-k 10s 120s kani examples/nested/rules.rs --target-dir target/proof --harness $harness --exact --output-format terse" "$log"
    done
done

for run in 1 2 3; do
    application_command short_application_and_substitution
    application_command full_application_and_substitution
done > target/partitions
check_regression() {
    local pid
    bash "$1" >/dev/null &
    pid=$!
    wait "$pid"
    diff -u "$2" "target/harnesses-$pid"
}
check_regression scripts/test-application-and-substitution.sh target/one-shot
check_regression scripts/test-application-partitions.sh target/partitions

expect_projection_failure() {
    local status=0
    bash scripts/check-proof.sh >target/projection.log 2>&1 || status=$?
    if [[ $status != "$1" ]]; then
        cat target/projection.log >&2
        echo "Expected projection status $1, got $status" >&2
        exit 1
    fi
}
build_status=1 expect_projection_failure 1
no_verdict=1 expect_projection_failure 124
no_verdict=1 projection_status=0 expect_projection_failure 1
projection_covers=1 expect_projection_failure 1
projection_verdict=FAILED expect_projection_failure 1
projection_status=124 expect_projection_failure 124

for script in scripts/test-application-{and-substitution,partitions}.sh; do
    if substitution_covers='5 of 6' bash "$script" >/dev/null ||
        substitution_covers='5 of 5' bash "$script" >/dev/null; then
        echo "$script accepted incomplete substitution coverage" >&2
        exit 1
    fi
done

original="target/harnesses-${pids[2]}"
[[ -z $(sort "$original" | uniq -d) ]]
sed 's/ application_and_substitution/& snapshot_probe/' scripts/check-proof.sh > target/edited
bash scripts/check-proof.sh >/dev/null &
active=$!
wait "$active"
diff -u "$original" "target/harnesses-$active"

bash scripts/check-proof.sh >/dev/null &
fresh=$!
wait "$fresh"
grep -Fq -- '--harness snapshot_probe --exact' "target/harnesses-$fresh"
sed '/--harness application_and_substitution --exact/{p;s/application_and_substitution/snapshot_probe/;}' "$original" > target/expected
diff -u target/expected "target/harnesses-$fresh"
