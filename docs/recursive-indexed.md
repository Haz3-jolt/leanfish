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
only `Shift`'s `isRec` to false. With `61faa1a53880` integrated:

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

P-11352 compared `b02a365812f2` with `6e6ea8855f3a`, but the reviewed
head lacked that base's three Nat eligibility proofs. R-1670 verified both
parents of provider merge `d31b6a4828e7eeddc04379b2ada2688ca80ac5a4`:
`b02a365812f2c22b0a4d6c50259744066898f394` and
`6e6ea8855f3ac51feb0f27357a414d9f23636805`. The separately built locked
releases for that base and local merge were byte-identical. P-11487 then
reported main at `b3a38f5dbd27`, absent from the checkout. Per P-11514,
refresh through the provider before independent measurement. These are
the **local** cb9adefe transitions against `6e6ea8855f3a` only:

| Verdict or first blocker on both sides | Good | Bad |
| --- | ---: | ---: |
| Accepted | 172 | 0 |
| Invalid | 0 | 128 |
| Malformed | 0 | 29 |
| Unsupported: positive natural recursor | 45 | 34 |
| Unsupported: nested inductive recursors | 10 | 10 |
| Unsupported: scoped product limit | 18 | 2 |
| Unsupported: declaration | 9 | 10 |
| Unsupported: unchecked natural type | 0 | 7 |
| Unsupported: axiom | 1 | 4 |
| Unsupported: definition safety | 0 | 4 |
| Unsupported: nested recursive occurrence | 3 | 0 |
| Unsupported: expression | 0 | 2 |
| Unsupported: 3.1.0 constant | 0 | 2 |
| Unsupported: mixed mutual universes | 0 | 1 |
| Unsupported: inductive result requires reduction | 0 | 1 |
| Unsupported: product requires conversion | 0 | 1 |

**Zero fully checked gains**, losses, wrong answers or execution errors
against the pinned base: 329 correct decisions and 164 declines. The largest
first blocker is `positive natural recursor` (79 declines): conversion stops
on a `Node::Nat` major premise in `src/kernel/product/conversion.rs`.
The constructor probe's results are not production decisions.

For independent replay, obtain full `BASE_SHA` and `HEAD_SHA` from current
main and the published C-37 snapshot **outside the checkout**. Refresh both
remote-tracking refs before each check. A stale `origin/main` can pass a
local ancestry check, and an unpublished provider merge can include main.
Build the pair here rather than supplying binaries from a previous run.

```bash
set -euo pipefail
verify_pair() {
    test "$(git rev-parse origin/main)" = "${BASE_SHA:?}"
    test "$(factory change status C-37 --output json | jq -er .head_sha)" = "${HEAD_SHA:?}"
    test "$(git rev-parse origin/factory/lean-47)" = "$HEAD_SHA"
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
enforces the minimum distinct invocation count for each simulated run and
checks harness names, including `uniform_prefix_at_depth`, `no_family_in_indices`
and the `nat_eligibility` proofs `addition_and_scope`, `multiplication_dependency`
and `ordered_equality`. `OLD_BIN` and `NEW_BIN`
are the Lean 4.37.1 and 4.38.0-rc1 bin directories.

The public archive excludes Mathlib. Per P-7380, record both published SHAs,
all transitions, first blockers and separate full Mathlib results on the
LEAN-47 board, not in a new commit that changes the measured SHA. The local
merge is not that evidence. AC-15 and AC-17 remain open pending independent
replay with no lost correct decisions, wrong answers or errors, combined
implementation proofs, CI and independent review. Refresh through the provider
and repeat if main advances.
