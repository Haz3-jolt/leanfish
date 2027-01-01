# Closed singletons (3.2.0)

`Inductive::check_structure` validates the complete group, names, level lists,
owner, tag, rule references, counts and telescope lengths first. After the
single-owner, single-recursor and single-constructor checks, `check_semantics`
dispatches only zero parameters, zero indices and zero fields to `singleton`.
Zero or multiple constructors never reach this arm. Indexed reflexivity is
checked before it; field-bearing structures remain on their own path.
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
Direct recursion and closed enumerations share this check. In contrast,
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
names do not affect the match. Only after all checks does `CheckedGroup::publish`
preflight collisions and publish all three signatures in the existing table.
The [conversion engine](conversion.md) receives the checked constructor and
flags on the family, and an executable descriptor on the recursor only when
the large rule was validated. Small elimination never synthesizes a rule.
There are no valid projection indices. A neutral major can use the unique
constructor only with checked K or eta evidence and a matching result type.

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
  recursion, indexed reflexivity, empty types, enumerations and malformed groups.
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

## Integrated replay (R-925)

The second parent `69dfb2566ac55bd140d53bfcf5806e053701fe56` includes #26
on #47 (`df458343660e55a3e19f1ae98e76c0944fe8c94f`). Compare its locked
release with the merge of that parent into
`68f467fd38a6954b2ea2f0432ee6556ee6d75aa4`. The measured `src` tree IDs
(`git rev-parse HEAD:src` in each revision) are respectively
`965b487f51db814aa3e2a7e6e46ea1344f58b8d9` and
`400cb11c66171823de0d187d9136ae62298c4bfb`. These identify the checker
sources, not the commit containing this report.

| Frozen `cb9adefe` (493 streams) | Integrated base | Merge |
| --- | ---: | ---: |
| Valid accepted / 258 | 43 | 53 |
| Invalid rejected / 235 | 57 | 68 |
| Declined | 393 | 372 |
| Wrong answers / errors | 0 / 0 | 0 / 0 |
| Decoded records | 36,541 | 39,594 |
| Published signatures | 1,677 | 1,995 |
| Published groups | 457 | 558 |

No completed decision was lost. Of the 79 streams initially stopped at
closed singleton shapes, 21 finish (+10 valid, +11 invalid) and **58 only
reach a later decline**. `PUnit` accounts for 2 completions and 35 later
declines; `True` for 1 and 14. Fourteen later declines are at `PProd`.
For prefix counts, feed the same sorted list of 493 extracted paths to
`cargo test --locked --release --lib structures::frozen_progress -- --ignored --exact --nocapture`
in each tree. The base counts one recursor descriptor per checked group;
the merge counts successful publications, including descriptorless singletons.
Resolve the reported record's declaration name through the input name table;
for inductives count parameters, indices and fields on that record only.

First stops at inductives fall from 290 to 250; definitions rise from 63
to 78. The largest remaining inductive shapes are one constructor with no
indices and (parameters, fields) `(2, 2)` (53 → 67), `(1, 1)` (55 → 58),
`(0, 2)` (20 → 23) and `(0, 1)` (16 → 21). Leading head stops by declaration:

| Declaration | Base → merge | First obstacle / related work |
| --- | ---: | --- |
| `Array` | 38 → 38 | One-field formation or field type (LEAN-55) |
| `PProd` | 3 → 17 | Two parameters and two fields (LEAN-55) |
| `Quot` | 15 → 15 | Quotient declaration (LEAN-24) |
| `Prod` | 14 → 14 | Two parameters and two fields (LEAN-55) |
| `And` | 13 → 13 | Two fields in Prop (LEAN-55, LEAN-32) |
| `True.intro` | 13 → 13 | Definition with a constant in its type (LEAN-12, LEAN-22) |
| `rfl` | 7 → 11 | Definition with an application in its type (LEAN-22) |

The 23 lost decisions reported against `4b8fbbd34d65697357dce1a8096b7eb08f4793af`
split into three indexed families (`040_KEq`, `043_LEqNoK`, `043_eqType`,
exits 0/1/0), twelve empty families and eight binary enumerations. The
first parent restored the three indexed outcomes but still declined the
other twenty at `group size`. The merge matches the integrated base on all
23. These restorations are not singleton gains.

The author VM has the 493-case archive only. Full Mathlib and independent
paired operator confirmation on the published merge remain open for AC-3.
Nine other large valid inputs are outside the archive. No Arena submission.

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

This earlier comparison predates both #47 and #26 and is not the integrated replay.
