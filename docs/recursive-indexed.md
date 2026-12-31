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
the isolated probe and release `leanfish`. On the refreshed worktree described
below, **every release run exited 2, `unsupported: expression`**.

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
The first constant (`ie:3`) hits `Decoder::next_record`'s `OtherExpr` decline
in `src/export.rs`. Beyond that, the group path checks structure but declines
inductive semantics. Integration requires scoped constants (LEAN-12), atomic
checked group registration (LEAN-15) and verification of indexed motives,
minors, elimination restrictions and computation rules. Do not register this
evidence in place of those checks.

### Paired replay

P-2290 compared main `74fd6f0b068da805deb7e387ddc551c0035cd406` with
`7fa218b4ef5a32bf9746f5207aef09348e936e4e`. The latter contained the product
support missing in P-1905, but not main's wide universe support. Correct
decisions fell from 50 to 49. Both declined full Mathlib at an expression.

R-460 compared locked release builds of both parents and their provider merge
`f501110de5bed1535dc74d26a2c480b12bf6edcd` on identical cb9adefe stdin.
Lean agreed with main and the merge on all three prior losses:

| cb9adefe input | `7fa218b4` | `74fd6f0b`, provider merge and Lean |
| --- | --- | --- |
| `good/perf/level-max-imax` | unsupported: too many universe parameters | accept |
| `bad/bugs/open-term-cache-context` | reject type mismatch | reject type mismatch |
| `good/tutorial/029_defEqLambda` | accept | accept |

The only transition from `7fa218b4` was the restored wide universe decision.
Lean and the merge both rejected replacing the first `imax` with `max`.
Against main the release binaries were byte-identical. All 493 public verdicts
and first blockers were unchanged: 30 good accepted, 16 bad invalid, 4 bad
malformed, 228 good and 215 bad unsupported. **Zero fully checked gains**,
lost decisions, wrong answers or execution errors. The constructor probe
does not account for any production decision.

With current refs and locked binaries `BASE` and `HEAD` built from `origin/main`
and the candidate checkout respectively, check ancestry before replay. Run the
wide universe regression and its negative control as well as the product tests:

```bash
set -e
git rev-parse origin/main HEAD
git merge-base --is-ancestor origin/main HEAD
bash scripts/check-wide.sh "$archive"
bash scripts/check-products.sh
python3 scripts/check-arena.py "$archive" "$BASE" "$HEAD"
```

This local check excludes Mathlib. P-2459 requests independent replay of all
493 cases and full Mathlib separately on the **published** C-37 snapshot, not
the temporary merge. Record both full SHAs and transitions on the LEAN-47
board. AC-15 and AC-17 also require passing proofs, CI and independent review
on the published revision. Refresh and repeat if the base moves.
