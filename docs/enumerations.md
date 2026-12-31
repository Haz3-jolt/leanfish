# Empty types and enumerations: isolated prerequisite

**No release authorization.** On the `ac488a4` refresh of `e795b0b`, `const`
still declines before the first inductive in these examples. After validating
the last rule, `src/export/inductive/enumeration.rs` returns borrowed declaration
records in family, constructor-tag, recursor order. These are test-only inputs
for a future builder, not checked environment entries or permission to reduce.

- AC-1: Validate canonical empty and multi-constructor groups, recursor types
  and each computation rule. Test: `cargo test --locked --lib enumeration`
- AC-2: Check the implementation lemmas and compare positive and adversarial
  cases with pinned Lean, keeping unsupported prerequisites explicit.
  Test: `bash scripts/check-proof.sh && bash scripts/check-enumerations.sh`
- AC-3: Require independent paired public and full Mathlib runs on the
  integrated draft, no wrong or lost decisions or errors, CI and review.
  Test: `python3 scripts/check-arena.py "$archive" "$base" "$head"` and the paired Mathlib check below

## Rule

First run [LEAN-11 structural checks](inductives.md), including canonical
identity, constructor ownership, tag positions, exact recursor name, arities,
and rule membership. Require a single closed `T : Sort s` with zero or `n ≥ 2`
nullary constructors. No term or universe parameters, indices, fields, mutual
groups, unsafe declarations, recursion, K, eta or projections. Require each
constructor result to be exactly `T` with no universe arguments. In this
fragment there is no recursive argument to justify by positivity.

Use the normalized closed sort, not `hasLargeElim`, to determine elimination:

| Group | Motive | Recursor universe parameters | Rules |
| --- | --- | --- | --- |
| Empty, including an empty proposition | `T → Sort u` | `u` | none |
| Nonempty data | `T → Sort u` | `u` | one per constructor |
| Multi-constructor proposition | `T → Prop` | none | none |

Check `Π (M : T → Sort u) (b₀ : M c₀) … (bₙ₋₁ : M cₙ₋₁) (t : T), M t`
with `Sort u` replaced by `Prop` for small elimination. At minor `i`, `M` is
bound variable `i`; at the result it is `n+1`, and `t` is `0`. For each rule
look up the tag `i` by canonical constructor identity, not rule array order.
Check the *same* motive and minor domains on the RHS lambdas, followed by
exactly bound variable `n-1-i`. A swapped branch can pass a constant-motive
application type check but violates this equation. The walk checks generated
syntax, not general conversion. More than one million minor visits across
RHSs, or an arity shortfall ending in an application, declines.

## Evidence and limits

`enumeration_telescope` proves the actual prefix walk against an unrolled
specification for 0, 2 and 3 constructors with arbitrary names, classified
domains and missing steps. `enumeration_elimination` checks the policy for
all machine-word counts except one and checks the selector against the wider
equation `tag + index + 1 = n`. Both Kani harnesses passed, with all five
cover goals. These are not proofs of decoding, classification of arena nodes,
the major/result check, general telescope induction, registration or consistency.

`tests/fixtures/enumeration.ndjson` is an independently written `Switch`
example. The existing Lean export `inductives.ndjson` supplies `Hollow`,
`Sprout` (unsupported) and `Truce`. Tests retain flags that the release
decoder discards. To reserve expression IDs on this base, the fixture reader
uses an out-of-scope variable for each constant and a separate ID-to-name
lookup for bare constants only. Parameter lookup uses decoded `param` records.
No variable alone can supply a constant. The reader stops at a definition or
theorem and is not a stream checker. `handoff_only_after_the_final_rule` tests
the two- and four-member batches, reversed storage order, and that a forged
last branch gives the consumer nothing. It does not test namespace publication.

## Differential protocol

`bash scripts/check-enumerations.sh` requires the [pinned Lean toolchain](../tests/fixtures/README.md).
Lean checks the positive module, including the empty and binary signatures
and the computation equations. The negative module must produce exactly one
type mismatch per named case, identifying the expected signature and recursor
or the false equation. A parser error on the same line is not evidence.

Lean generates recursors rather than importing forged ones. For each signature
ascription, export the **candidate type** as the value of a definition. Move
the generated group after its expression dependencies, replace the recursor
type with that value and derive the minor count from the candidate telescope
(subtract motive and major). Drop the helper definition. For the false equation,
assign the `off` rule's RHS to the `on` rule, keeping the same motive and minors.
Run the isolated Rust check and the locked release on each resulting stream.

| Source check | Expected Lean result | Required isolated result |
| --- | --- | --- |
| `EmptySignature`, `SwitchSignature`, generated groups and true selections | success | complete batch |
| `MissingBranch` | `Switch.rec` type mismatch | inconsistent recursor parameters |
| `SwappedTags`, `WrongMotive` | `Switch.rec` type mismatch | incorrect motive or minor |
| `LargeChoice` | `ChoiceProof.rec` type mismatch | incorrect motive or minor |
| `selectedOn` used to claim `off` | equation type mismatch | incorrect branch |

**Pinned differential pending.** R-205 has neither `lean` nor `leanexport`;
P-771 prohibits reprovisioning. `bash scripts/check-enumerations.sh --fixtures`
passed locally on `Hollow`, `Truce`, the synthetic `Switch` and the five
analogous mutations. All eight release probes declined with exit 2 and
`unsupported: expression`, **not** a matching semantic decision. CI runs
the strict differential when both tools are present, otherwise only this
explicit fixture replay. The replay cannot establish Lean's outcomes.

## Public replay

```bash
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
mkdir -p target/arena
tar -xzf "$archive" -C target/arena --wildcards 'good/tutorial/03[678]*' 'good/tutorial/06[234]*' 'bad/tutorial/073*'
cargo build --locked --release
head="${CARGO_TARGET_DIR:-target}/release/leanfish"
for file in target/arena/{good/tutorial/{03[678],06[234]},bad/tutorial/073}_*.ndjson; do
    echo "$file"
    "$head" <"$file" || echo "release: $?"
    cargo test --locked --lib inspect_enumerations -- --ignored --nocapture <"$file"
done
```

| Tutorial | First release stop (line) | Isolated groups only |
| --- | --- | --- |
| 036, 062 | `const` (10) | empty data passes |
| 037, 063 | `const` (7) | two constructors pass |
| 038, 064 | `const` (7) | same, then `TwoBool` has fields and declines |
| 073 | `const` (9) | empty proposition passes, LEAN-11 rejects the next recursor counts |

All seven raw exports exit 2 with **zero verified declarations**.

Local locked release pair, `e795b0b76a86` versus R-205 on `ac488a4bd19b`,
cb9adefe (493 public streams, nine large valid cases omitted):

- Both accept 28/258 valid and reject 19/235 invalid (15 invalid, four
  malformed). Both decline 446. No gains, losses, wrong decisions or errors.
  This restores the 39 decisions missing from the stale `91beddff` comparison
  in P-739; it does not add any checked enumeration decisions.
- First declines: 433 `const`, three `letE`, six product binder domains,
  two format versions, one axiom and one universe-parameter limit.
- Replaying each preceding definition/theorem prefix through its own EOF on
  both binaries verified 58 declaration occurrences on each: 28 in accepted
  streams, 29 before expression declines and one before a duplicate-name
  rejection. These are not counts of parsed records or additional verdicts.
- No full Mathlib input was mounted. Neither independent integrated results
  nor CI or review on the eventual provider-integrated head are claimed.

## Integration gate

The refresh includes main but not LEAN-12's `Expr::Const` or LEAN-15's
builder. The visible `3e86fde176ba` provider uses `[Signature; 3]`, not the
`n+2` signatures required here. P-771 defers provider changes to that owner.
Replace fixture lookups with the shared arena, retain flags in production,
and feed only a successful batch to the shared `CheckedGroup` builder.
Preflight all names before one atomic publication, including a collision on
the last name. Do not add a second environment or enable application reduction
without a checked major and the corresponding kernel proof.

Have the independent runner set `base` and `head` to the paired locked binaries,
`archive` as above and `mathlib` to the full valid export. Report the SHAs,
verified declarations and first stops separately from stream verdicts. Retain
CI and independent review even with unchanged decisions.

```bash
set -eu
python3 scripts/check-arena.py "$archive" "$base" "$head"
previous=2
for binary in "$base" "$head"; do
    status=0
    timeout 1h "$binary" <"$mathlib" 2>target/mathlib-stderr || status=$?
    echo "$binary: $status"
    cat target/mathlib-stderr
    case "$status" in
        0) test ! -s target/mathlib-stderr ;;
        2) test "$previous" = 2 && grep -q '^unsupported:' target/mathlib-stderr || exit 1 ;;
        *) exit 1 ;;
    esac
    previous=$status
done
```
