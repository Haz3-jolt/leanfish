# Changing indices in direct recursive constructors

`examples/recursive_indexed` checks a **constructor prerequisite**, not an
export. It reuses `examples/recursive/input.rs` for strict JSON records and
backward table references. It has no declaration environment and no path into
`leanfish` acceptance. Exit 0 reports constructor evidence only; exit 1 reports
malformed input or a rule violation; exit 2 declines an unresolved prerequisite.

## Rule and limits

* One final safe, monomorphic, non-nested family in `Prop` or `Type`, format
  3.2.0, input at most 1 MiB. Decline oversized input before decoding UTF-8,
  even if the read limit splits a character. Check 0–2 parameters, 1–2 indices,
  1–8 listed constructors and 0–8 fields per constructor. Check the family telescope,
  constructor ownership, parameter domains and field domains before using them.
  Ordinary domains are `Prop`, `Type` or a local previously bound at one of
  those sorts. Decline `Type` fields in a `Type` family. Other field types
  must be direct applications of the family.
* For each recursive field and the final result, require the owner at the
  empty universe instance with exactly the declared arguments. Resolve
  de Bruijn index `i` to slot `depth - 1 - i` at **that** occurrence. Parameter
  argument `j` must select original slot `j`. Using the result depth for a
  field would count the field itself and possibly later fields.
* Mark self references bottom-up through both edges of applications, products
  and lambdas, regardless of the universe instance or `isRec`. Reject any
  marked index before restricting the remaining indices to locals. Check
  each local's actual domain against the index domain, substituting the
  selected slots of earlier indices for dependent domains. No equality
  between the field and result index vectors is required. `ConstructorEvidence`
  retains zero-based field ordinals and the separate vectors of binder slots.
  In `Carry.step`, the very same expression IDs `[13, 7]` mean `[0, 2]` in
  the field and `[1, 3]` in the result.
* No conversion, global lookup, general positivity, higher-order recursion,
  mutual groups, equality specialization or projections. Unsupported syntax,
  unresolved heads and nonlocal index computation do not supply evidence.
  Recursor declarations, elimination flags and computation rules are **not**
  verified by this probe; it does not infer permission to register a group.

## Reproduction

Use Rust 1.100.0, Kani 0.69.0 and Lean 4.38.0-rc1 (`4b0b4e9`) with the
bundled `leanexport` and `leanchecker` on `PATH`.

```bash
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
cargo test --locked --test recursive_indexed
bash scripts/check-recursive-indexed.sh "$archive"
bash scripts/check-proof.sh
```

The differential builds locked release binaries and compiles
`tests/fixtures/RecursiveIndexed.lean`. It compares `Shift` and `Carry` exports
byte-for-byte with `recursive-indexed.ndjson` and `recursive-indexed-dependent.ndjson`;
`Stride` is generated temporarily. The tests clone the `Shift.step` telescope
with one altered application or change `Carry α β y` to `Carry α α y` for
`y : β`, preserving backward edges, arity and the original recursor. Each
case goes unchanged to `leanchecker --from-export /dev/stdin`,
the isolated probe and release `leanfish`. With `eef75463ee49` integrated, release
declines `Shift` and its four mutations on `structure shape`, 095–097 on
`structure formation or field`, and `Carry`, `dependent-index` and `Stride`
on `inductive semantics` (exit 2).
Only 053 exits 1, `malformed: inconsistent recursor parameters`.

| Input | Lean kernel | Constructor probe |
| --- | --- | --- |
| `Shift`, `Carry`, `Stride` | accept | pass, including different indices |
| `result-parameter`, `field-parameter` | reject parameter application | reject nonuniform parameter |
| `result-index` | reject return type | reject self in index |
| `field-index` | reject occurrence in argument 4 | reject self in index |
| `dependent-index` | reject application type mismatch | reject index type |
| `bad/tutorial/053_inductInIndex.ndjson` | reject return type | reject self in index |
| `good/tutorial/095_projDataIndexRec.ndjson` | accept | decline additional records |
| `bad/tutorial/096_projIndexData.ndjson`, `bad/tutorial/097_projIndexData2.ndjson` | reject projections 1 and 2 respectively | decline additional records |

053 contains `F (F (∀ p : Prop, p))` despite `isRec = false`. Its independent
zero-motive recursor inconsistency is not the reason for the probe failure.
The three projection exports are integration controls, not evidence of
constructor checking.

## Implementation proofs

The standalone Kani harnesses in `examples/recursive_indexed/spine.rs` call
the same functions as the probe, with unwind 7:

* `uniform_prefix_at_depth` checks splitting chains of 0–5 applications
  (argument IDs are positions), the order at exact saturation and acceptance
  of the prefix against explicit 0/1/2-parameter patterns. Variable lookups
  are arbitrary optional indices, with 0–8 prior fields and 1–2 index slots.
  Covers include two uniform parameters, a changed parameter and different
  in-scope field/result slots under the correct shifted parameter.
* `no_family_in_indices` checks the bottom-up flags and suffix test against
  reverse reachability from one or two arbitrary roots of a five-node DAG
  with strictly backward binary edges. Covers include a nested occurrence
  and a family reference outside both index subgraphs.

Both harnesses passed, with all five cover goals reached. These results
assume correct node classification, telescope counts and
table ordering. They do not prove parsing, domain inference, dependent
substitution, the entire constructor validator or release soundness.

## Release boundary and coverage

Reproduce with `cargo build --release --locked` and
`"${CARGO_TARGET_DIR:-target}/release/leanfish" < tests/fixtures/recursive-indexed.ndjson`.
After `check_structure`, LEAN-15's `Inductive::check_semantics` in
`src/export/structure.rs` sends recursive groups with multiple constructors
to LEAN-52's `check_recursive` in `src/export/recursive.rs`. Its nonzero-index
guard stops `Carry` (two indices) and `Stride` (one) before constructor checks.
The single-constructor `Shift` has one parameter, so it bypasses the
two-parameter indexed rule and its nonzero index count rules out the general
structure path. For 095–097, the prefix trace from
`bash scripts/check-structures.sh --frontier INPUT BINARY` shows the recursive
`N` accepted at record 59 and the parameterless, zero-field `True` accepted
at record 74. `ProjDataIndex` blocks at record 102, before any projection.
Indexed registration still requires verified motives, minors, elimination
restrictions and computation rules. Neither the constructor evidence nor the
earlier metadata rejection of 053 adds a fully checked indexed decision.

### Paired replay

Independent replay P-7242 compared main `eef75463ee4932f5950d07bb4b23786732f87c82`
with C-37 `865ce990b55ce5e37acf629275857bb7a3ff807b`. Both made 133 correct
decisions, declined 360 cases and declined full Mathlib on `expression`.
The 12 losses in P-7127 were absent, but that head lacked main's Init-only
CI check and pinned Lean fallback. It was not an integrated revision.

R-1095 verified both parents of local provider merge
`a69bede5c2e2a162cc3c20cdf96d68535bba943e`: that C-37 head followed by that
main revision. The Init-only check and all 12 recursive indexed comparisons
passed with Lean 4.38.0-rc1. The unchanged concurrency checks and all 43
combined Kani harnesses passed, reaching 122/122 covers, including all five
for the two recursive indexed harnesses.

The separately built locked release binaries for main and the merge were
byte-identical. All 493 local cb9adefe transitions were unchanged:

| Verdict or first blocker on both sides | Good | Bad |
| --- | ---: | ---: |
| Accepted | 64 | 0 |
| Invalid | 0 | 41 |
| Malformed | 0 | 28 |
| Unsupported: expression | 39 | 35 |
| Unsupported: structure formation or field | 46 | 14 |
| Unsupported: constant in a type | 24 | 30 |
| Unsupported: structure shape | 20 | 21 |
| Unsupported: constant in scoped product | 11 | 12 |
| Unsupported: application in a type | 15 | 6 |
| Unsupported: declaration | 8 | 10 |
| Unsupported: group size | 6 | 11 |
| Unsupported: inductive semantics | 6 | 3 |
| Unsupported: structure elimination mode | 4 | 4 |
| Unsupported: nested inductive recursors | 5 | 3 |
| Unsupported: enumeration flags | 0 | 6 |
| Unsupported: not a closed empty type or enumeration | 4 | 2 |
| Unsupported: definition safety | 0 | 4 |
| Unsupported: constructor field type | 3 | 0 |
| Unsupported: axiom | 0 | 2 |
| Unsupported: 3.1.0 constant | 0 | 2 |
| Unsupported: computed type argument | 2 | 0 |
| Unsupported: enumeration sort requires reduction | 0 | 1 |
| Unsupported: product requires conversion | 1 | 0 |

**Zero fully checked gains**, losses, wrong answers or execution errors
against main: 133 correct decisions and 360 declines. The largest individual
first blocker is `expression` (74 declines). The constructor probe's results
are not production decisions.

For independent replay, obtain `BASE_SHA` and `HEAD_SHA` from current main and
the published C-37 snapshot **outside the checkout**. A stale `origin/main`
alone passed the old guard. Use full SHAs and locked release binaries `BASE`
and `HEAD` built from those revisions, respectively. Check the published
head as well as ancestry: a local provider merge can pass ancestry before
Factory publishes it. Refresh the main ref before each check.

```bash
set -euo pipefail
verify_pair() {
    test "$(git rev-parse origin/main)" = "${BASE_SHA:?}"
    test "$(git rev-parse HEAD)" = "${HEAD_SHA:?}"
    git merge-base --is-ancestor "$BASE_SHA" "$HEAD_SHA"
    test "$(factory change status C-37 --output json | jq -er .head_sha)" = "$HEAD_SHA"
    git diff --quiet HEAD --
    git rev-parse origin/main HEAD
}
verify_pair
bash scripts/test-kani-setup.sh
bash scripts/check-indexed.sh
bash scripts/check-recursive-indexed.sh "$archive"
bash scripts/check-wide.sh "$archive"
bash scripts/check-products.sh
bash scripts/check-export31.sh "$OLD_BIN" "$NEW_BIN"
python3 scripts/check-arena.py "$archive" "$BASE" "$HEAD"
verify_pair
```

`test-kani-setup.sh` checks concurrent setup and proof runs with simulated
tools, then runs the real combined proof suite. Each simulated run must
include at least 43 distinct invocations, including `export::inductive::motive_universes`,
`export::structure::proofs::structure_formation`, `export::structure::proofs::structure_rule`,
`export::structure::singleton::singleton_elimination`, `export::projection::parameter_selection_and_lift`,
`export::projection::two_field_projection`, `uniform_prefix_at_depth` and
`no_family_in_indices` alongside the existing gates. `OLD_BIN` and `NEW_BIN`
are the Lean 4.37.1 and 4.38.0-rc1 bin directories.

The public archive excludes Mathlib. Per P-7380, record both published SHAs,
all transitions, first blockers and separate full Mathlib results on the
LEAN-47 board, not in a new commit that changes the measured SHA. The local
merge is not that evidence. AC-15 and AC-17 remain open pending independent
replay with no lost correct decisions, wrong answers or errors, combined
implementation proofs, CI and independent review. Refresh through the provider
and repeat if main advances.
