# Closed singletons (3.2.0)

`Inductive::check_structure` validates the complete group, names, level lists,
owner, tag, rule references, counts and telescope lengths first. After the
single-owner, single-recursor and single-constructor checks, `check_semantics`
dispatches only zero parameters, zero indices and zero fields to `singleton`.
Unsafe, recursive, nested and non-literal family sorts requiring reduction are
outside this rule. There is no dispatch on the name of a family or constructor.

## Declaration rule

For the distinct declared universe parameters `p`, require `T.{p} : Sort l`
with `l` in scope, and `c.{p} : T.{p}`. The constructor result must use exactly
the declared parameters in order. There are no fields, recursive premises or
indices to recover. Reuse `Scope` to distinguish a level identically zero
from one that can be zero: all supported level operations are monotone, so
substituting zero for every parameter tests the minimum. This relies on the
existing level normalizer, not an additional conversion algorithm.

- The two K bits must agree. K requires an always-Prop family, not merely a
  family that can be instantiated at Prop. K is optional, not inferred from
  the result being Prop alone.
- This shape is eligible for projections and eta, but eta requires projections.
  Impredicative declarations require Prop, no projections and small elimination.
- Large elimination requires an always-positive sort, K or eta. Permission
  for large elimination does not require the exporter to use it.

For large elimination, require one fresh generated motive level before `p`:
the first root name in `u`, `u_1`, `u_2`, … not already in `p`. Resolve each
through the decoder's canonical table; a missing name cannot be skipped.
Consistently renaming this level throughout the export is not sufficient.
This check also applies to direct recursion. In contrast,
for small elimination, exactly `p` and motive codomain `Prop`. The shared
`Family` builder matches the entire type and the large rule against the arena:

```text
M   := (t : T) → Sort target
rec : (motive : M) → (minor : motive c) → (t : T) → motive t
rhs := fun (motive : M) (minor : motive c) => minor
```

`target` is zero for small elimination and **no rules** are permitted then.
For large elimination require exactly the rule for `c` with zero fields,
including both lambda annotations and the final bound variable. Binder display
names do not affect the match. No RHS, eta, projection, K reduction or execution
descriptor is installed. Only after all checks does `CheckedGroup::publish`
preflight collisions and publish all three signatures in the existing table.

## Evidence

- AC-1: `singleton::singleton_declarations` runs the release stdin cases;
  `singleton::singleton_reference` independently replays the controls and
  mutations with Lean `4b0b4e960f459d46bcc702df65fcda065cba602f` after
  byte-for-byte fixture regeneration. `singleton_publication_is_atomic`
  checks both empty and populated environments after failures.
  Test: `cargo build --locked --release && bash scripts/check-structures.sh && bash scripts/check-release.sh target/release/leanfish`
- AC-2: Kani checks `singleton_elimination` for all sort classes and flag
  combinations and `motive_universes` for two inherited names and zero to
  three recursor names. These are implementation checks, not proofs of
  decoding, normalization, schema reconstruction, publication or end-to-end
  soundness. Workspace regressions include field-bearing structures, direct
  recursion, indexed declines and malformed groups.
  Test: `cargo test --locked --workspace && bash scripts/test-kani-setup.sh`
- AC-3: compare the exact integrated pair on the frozen archive and full
  Mathlib separately. Run the following replay with both release binaries
  and the raw Mathlib export; keep the two SHAs with the results.
  Test: `python3 scripts/check-arena.py "$archive" "$base" "$head" && replay_mathlib "$base" "$head"`

```sh
replay_mathlib() {
    local binary status before=2
    for binary in "$@"; do
        status=0
        timeout 600s env -i "$binary" < "$mathlib" || status=$?
        printf '%s Mathlib exit %s\n' "$binary" "$status"
        [[ $status == 0 || ( $before == 2 && $status == 2 ) ]] || return 1
        if [[ $status == 2 ]]; then
            bash scripts/check-structures.sh --frontier "$mathlib" "$binary" || return 1
        fi
        before=$status
    done
}
```

## Supplemental measurements

An additional local differential exported `Token`, `Witness` and `Marker`
separately and enumerated the six booleans for impredicativity, owner K,
recursor K, projections, eta and large elimination. Small variants used a
Prop motive, inherited levels and no rules. Pinned `leanchecker` and locked
release agreed on all 192 combinations (22 accepts and 170 rejections).

Local locked release `b37515c42d91` versus this change,
`cb9adefe` (258 good, 235 bad): 33 → 43 valid accepts, 44 → 54 invalid
rejections, 416 → 396 declines. No wrong answers, errors or lost correct
decisions. The 20 new decisions are separate from 36 still-declined inputs
that reach a later first stop. `structures::frozen_progress` on the 493 paths
counts 23,106 → 24,541 decoded records, 303 → 452 published signatures and
60 → 107 published groups. The counter now measures successful publication,
not recursor descriptors. First inductive stops fall from 389 to 365. Of 23
initial `PUnit` stops, 15 move to `Eq`, six decline elsewhere and two finish;
all six initial `True` stops move to later declines. `Eq` rises from 135 to
156 first stops. These names are diagnostic only.

The integrated #47 + #26 pair and full Mathlib are not in this checkout.
Their operator replay remains required after publication. The local results
are not a comparison to the 98/493 integrated candidate or an Arena submission.
