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
the isolated probe and release `leanfish`. The `recursion-flag` control changes
only `Shift`'s `isRec` to false. Local results on the LEAN-84 checkout
based on `edc9e216395f`:

| Input | Lean kernel | Constructor probe | Locked release |
| --- | --- | --- | --- |
| `Shift`, `Carry`, `Stride` | accept | pass, including different indices | accept |
| `result-parameter`, `field-parameter` | reject parameter application | reject nonuniform parameter | invalid: inductive eliminator or rule |
| `result-index` | reject return type | reject self in index | invalid: recursive family in index |
| `field-index` | reject occurrence in argument 4 | reject self in index | invalid: recursive family in index |
| `dependent-index` | reject application type mismatch | reject index type | invalid: product type mismatch |
| `recursion-flag` | reject invalid inductive type | pass | unsupported: inconsistent recursion flag |
| `bad/tutorial/053_inductInIndex.ndjson` | reject return type | reject self in index | malformed: inconsistent recursor parameters |
| `good/tutorial/095_projDataIndexRec.ndjson` | accept | decline additional records | accept |
| `bad/tutorial/096_projIndexData.ndjson`, `bad/tutorial/097_projIndexData2.ndjson` | reject projections 1 and 2 respectively | decline additional records | invalid: projection receiver type mismatch |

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
The pinned base already checks indexed constructors independently in
`src/export/inductive/formation.rs`. `Formation::application` checks the
parameter prefix with `Terms::variable` (the generic `inductive eliminator or
rule` diagnostic) and rejects family references in indices. `constructor`
checks field types and calls `Checker::check_indices` on the result.
`Inductive::check_semantics` still requires flag and eliminator checks
before returning a checked group. In particular, the `recursion-flag` control
passes the probe but stops at `Formation::flags` with exit 2. The probe's
bounded proofs do not establish those production checks.

### Paired replay

LEAN-84 resumes LEAN-47 (`9cc7b7d4`, recovered delta `49418cdf` against
`3da0b11b`). On `edc9e216395fed44cde086b28375d9dffd83b43a` the combined
driver has exactly 83 distinct commands: the base's 81 plus the two indexed
harnesses. Comparing expanded command lines, not just totals, preserves the
single full `application_and_substitution` invocation as well as main's
quotient, delta, natural eligibility and `decimal_comparison` proofs. The
separately built locked releases were byte-identical. These are the **local**
cb9adefe transitions against `edc9e216395f`, not independent evidence for a
published snapshot:

| Verdict or first blocker on both sides | Good | Bad |
| --- | ---: | ---: |
| Accepted | 177 | 0 |
| Invalid | 0 | 129 |
| Malformed | 0 | 29 |
| Unsupported: positive natural recursor | 42 | 33 |
| Unsupported: nested inductive recursors | 10 | 10 |
| Unsupported: scoped product limit | 18 | 2 |
| Unsupported: declaration | 10 | 10 |
| Unsupported: unchecked natural type | 0 | 7 |
| Unsupported: axiom | 1 | 4 |
| Unsupported: definition safety | 0 | 4 |
| Unsupported: expression | 0 | 2 |
| Unsupported: 3.1.0 constant | 0 | 2 |
| Unsupported: mixed mutual universes | 0 | 1 |
| Unsupported: inductive result requires reduction | 0 | 1 |
| Unsupported: product requires conversion | 0 | 1 |

**Zero fully checked gains**, losses, wrong answers or execution errors
against the pinned base: 335 correct decisions and 158 declines. Both sides
accept `bugs/nat-log2-not-native` and `other/nat-lit-ble` and reject
`bugs/nat-log2-not-native-bad`. These three decisions were missing from
the stale draft, not gains from the constructor probe. On this pair the largest
first blocker was `positive natural recursor` (75 declines): conversion stopped
on a `Node::Nat` major premise in `src/kernel/product/conversion.rs`.
The constructor probe's results are not production decisions.

Main subsequently advanced to `5f3533e419b5` (339 correct decisions, P-13172).
The local pair does not establish parity with that base. Per P-13322, refresh
through the provider and retain the 83 commands plus any upstream additions.

For independent replay, obtain full `BASE_SHA` and `HEAD_SHA` from current
main and the published LEAN-84 draft **outside the checkout**. Set `CHANGE`
to the new Factory change key, not the historical C-37. Refresh both
remote-tracking refs before each check. A stale `origin/main` can pass a
local ancestry check, and an unpublished provider merge can include main.
Build the pair here rather than supplying binaries from a previous run.

```bash
set -euo pipefail
verify_pair() {
    test "$(git rev-parse origin/main)" = "${BASE_SHA:?}"
    git merge-base --is-ancestor 5f3533e419b503fafd61e8322ad76ef3fd63a5db "$BASE_SHA"
    test "$(factory change status "${CHANGE:?}" --output json | jq -er .head_sha)" = "${HEAD_SHA:?}"
    test "$(git rev-parse origin/factory/lean-84)" = "$HEAD_SHA"
    git merge-base --is-ancestor "$BASE_SHA" "$HEAD_SHA"
    test "$(git rev-parse HEAD)" = "$HEAD_SHA"
    git diff --quiet HEAD --
    git rev-parse origin/main HEAD
}
verify_pair
pair=$(mktemp -d)
trap 'rm -rf "$pair"' EXIT
mkdir "$pair/base"
git archive "$BASE_SHA" | tar -x -C "$pair/base"
cargo build --locked --release --bin leanfish --manifest-path "$pair/base/Cargo.toml" \
    --target-dir "$pair/build"
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo build --locked --release --bin leanfish
release=${CARGO_TARGET_DIR:-target}/release/leanfish
bash scripts/check-release.sh "$release"
bash scripts/test-kani-setup.sh
bash scripts/test-application-and-substitution.sh
export PATH="${NEW_BIN:?}:$PATH"
bash scripts/check-nat-ble.sh --fixtures
python3 scripts/check-nat-eligibility.py "$archive" "$release"
bash scripts/check-indexed.sh
bash scripts/check-recursive-indexed.sh "$archive"
bash scripts/check-wide.sh "$archive"
bash scripts/check-products.sh
bash scripts/check-export31.sh "$OLD_BIN" "$NEW_BIN"
verify_pair
python3 scripts/check-arena.py "$archive" "$pair/build/release/leanfish" "$release"
verify_pair
```

`test-kani-setup.sh` checks concurrent setup and proof runs with simulated
tools, then runs the real combined proof suite. `scripts/test-kani-concurrency.sh`
requires at least 84 distinct invocations per simulated run: the 82 on
`6c5e312d1ef8` (including `optional_field_annotation`) plus the two indexed
constructor harnesses. It checks the
exact commands for `decimal_comparison`, `uniform_prefix_at_depth` and
`no_family_in_indices` and the `nat_eligibility` names `addition_and_scope`,
`multiplication_dependency` and `ordered_equality`. The separate
`test-application-and-substitution.sh` requires zero failed properties and
all five covers for that harness.
`OLD_BIN` and `NEW_BIN`
are the Lean 4.37.1 and 4.38.0-rc1 bin directories.

The public archive excludes Mathlib. Per P-7380, record both published SHAs,
all transitions, first blockers and separate full Mathlib results on the
LEAN-84 board, not in a new commit that changes the measured SHA. The local
checkout is not that evidence. Original AC-15 and AC-17 remain open pending independent
replay with no lost correct decisions, wrong answers or errors, combined
implementation proofs, CI and independent review. Refresh through the provider
and repeat if main advances.

### LEAN-84 acceptance checks

* AC-1: Retain separate field and result indices, reject changed parameters
  and self references, and decline unresolved cases. Test: `cargo test --locked --test recursive_indexed`
* AC-2: Compare the probe, Lean and locked release independently, including
  the unsupported flag control, and verify the bounded rules. Test: `bash scripts/check-recursive-indexed.sh && bash scripts/check-proof.sh`
* AC-3: Require the published pair, separate full Mathlib measurement, CI and
  independent review on the same revision. Test: `python3 scripts/check-arena.py "$archive" "$pair/build/release/leanfish" "$release"`, `factory board read --topic LEAN-84` and `factory change status "$CHANGE"`
