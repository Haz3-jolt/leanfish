# Prop elimination: isolated recursor check

**The general motive check does not authorize release acceptance.** The
separate [enumeration validator](enumerations.md) checks `072_boolPropRec`
including its Prop-only recursor. The other four target streams still decline.
The isolated motive check neither publishes declarations nor consults Lean
or test metadata.

## Rule and integration contract

`export::inductive::elim::eligibility` computes a maximum scope, not the
exporter's choice. For one checked, non-nested family:

- Verify the uniform prefix on each constructor result. At telescope depth
  `d`, parameter `i` must be de Bruijn variable `d - 1 - i`. Check index
  arity and variable scope. No index, even a bare variable, turns a field
  into a parameter. `Compound` means an already checked index expression.
- A definitely positive result or an empty family permits `FreshSort`.
  A family that may inhabit Prop with two or more constructors is `PropOnly`.
- For a singleton in Prop, allow the fieldless K shape (including indices)
  or a non-indexed, nonrecursive constructor with only proof fields (eta
  shape). Classify each field by the universe **of its type**: `h : P` for
  `P : Prop` is a proof; `P : Prop` itself is not. A hidden data witness
  fails this test even if another field proves something about it.
- `Sort u` can be Prop. For the non-indexed eta shape, support fields at zero
  or the same parameter `u`: they are proofs whenever `u = 0`. Other field
  bounds here need a separate inequality check and decline. Do not infer K
  from a merely possibly-zero result. Unclassified levels are not positive.

After structural and semantic group validation, call
`Recursor::check_elimination(decoder, arena, owner, family)` before publication.
It skips the parameter binders and the motive's indices and major premise,
normalizes the codomain level, then calls `check_motive`. Small elimination
requires a false large flag, the inherited levels in order and codomain Prop.
Large elimination requires permission, a true flag, a fresh leading level
followed by those same levels and a codomain at that fresh level. Neither
the prefix nor the flag grants permission. A consistent smaller choice is
legal. Missing prerequisites decline; there is no fallback from unknown to
small elimination. The adapter checks the motive shape before eligibility:
a fixed positive codomain is neither Prop nor a fresh level, so it is
`Invalid` even if the family sort is unresolved. With a Prop codomain the
same missing sort yields `Unsupported`. The lower-level `check_motive` takes
an already classified view and checks eligibility first, so a direct call
with an unresolved family sort returns `Unsupported` before comparing claims.

The borrowed view is an assumption boundary, not a certificate. The caller
must supply **the same** structurally matched group, canonical scoped levels,
checked uniform parameter domains, family and field sorts, complete ordered
constructor telescopes, recursive occurrence facts and checked result
applications (including the head, universes and index typing). Leave facts
absent when unresolved. Neither these inputs nor formation, positivity,
other flags, full recursor typing or computation rules follow from this check.
LEAN-15 provides `CheckedGroup` and atomic publication. LEAN-55's
[structure validator](structures.md) supports multiple fields but requires a
definitely positive family universe. It and the separate
[closed singleton rule](singletons.md) use the shared `motive_target` check
for the generated motive level name. Freshness here does not replace that check.
General integration still needs checked family facts and validation of the
rest of the recursor before publication. LEAN-59 owns that boundary.

## Differential (R-1101)

Use Rust 1.100.0, Python 3 and the bundled `lean`, `leanexport` and `leanchecker`
from Lean 4.38.0-rc1 (`4b0b4e960f459d46bcc702df65fcda065cba602f`) on PATH:

```bash
export ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
bash scripts/check-prop-elim.sh
```

`PropElim.lean` compiled (0); `BadPropElim.lean` failed (1) with `Type mismatch`:
`α : Type` where `Prop` was expected. There is no export of the failed source.
With automatic index promotion enabled, `PromotedIndex` has two parameters and
no field. Disabling it for `DirectIndex` leaves a data field and an index.
Pinned Lean restricts that case, swapped bare fields, a constant-function
index, an indexed proof field and a recursive proof field to Prop. It permits
`AtParam`, `NoProof` and `WrappedSort`, but not large elimination for
`Alternatives` or `MaybeProp`.

The script feeds identical bytes to `leanchecker --from-export /dev/stdin`
and locked release `leanfish`. `smaller` narrows `SealedProof` to Prop and
removes rules. `forged` appends a fresh sort, replacement motive and recursor
telescope and a one-field computation RHS to `Secret`, asserting large
elimination. Lean rejects it for impredicativity, not a parser error.

| Stream | Lean exit | Release exit / first blocker | Isolated motive check |
|---|---:|---|---|
| Genuine `SealedProof`, `fromProof` | 0 | 2 / structure formation or field | pass / not scored |
| Genuine `Secret`, `fromSecret` | 0 | 2 / structure shape | pass / not scored |
| Genuine controls | 0 | 2 / inductive semantics | not scored |
| Synthetic `smaller` | 0 | 2 / structure shape | pass |
| Synthetic `forged` | 1 | 2 / structure elimination mode | invalid |
| good/tutorial/072_boolPropRec | 0 | 0 / accepted | pass |
| good/tutorial/074_existsRec | 0 | 2 / structure shape, line 54 | pass |
| good/tutorial/076_sortElimPropRec | 0 | 2 / structure shape, line 87 | pass |
| bad/bugs/large-elim-index-occurs | 1 | 2 / application in a type, line 208 | invalid |
| bad/bugs/large-elim-param | 1 | 2 / not a closed empty type or enumeration, line 86 | invalid |

The ruleless recursors in `Secret` and `smaller` stop before the elimination
mode check, whereas `forged` supplies a rule and reaches that check.
`074` stops at `Exists` and `076` at `SortElimProp`. Both attacks pass
`True`. The first stops at theorem `tf`, before `P`; the second reaches
`MyBool` but lacks a supported enumeration schema. The differential requires
acceptance of `072` and checks the exact `unsupported:` reason for declines.

The last column is **not** an export verdict. In `elim/tests.rs` the script's
additional tests decode the original non-group records including constants
with an empty declaration map,
check the final group's structure and supply independently specified
family facts. The production adapter checks the actual motive, prefix and
flag against those assumptions. The two frozen attacks pass structure but
fail that comparison. The CLI regression also checks that a synthetic group
with enough structure to reach the semantic boundary still declines.

## Implementation proofs and gates

`bash scripts/test-kani-setup.sh` runs `scripts/check-proof.sh` with Kani 0.69.0.
Both elimination harnesses use unwind 3,
including unwinding assertions:

- `prop_elimination_scope` compares `eligibility` with a case table on zero,
  one or two constructors (same telescope for the pair), zero or one uniform
  data parameter, up to two total binders, zero or one index (compound or
  last field), proof/data and recursion bits, and Prop, positive or one
  parameter result. At a parameter result the data alternative uses that
  same level. Covers: proof singleton, hidden witness, bare index restriction
  and possibly-zero alternatives (4/4).
- `prop_motive_matches_scope` checks `check_motive` against a codomain-based
  specification for empty and two-nullary Prop families with one inherited
  level, 0–2 recursor levels with arbitrary 32-bit names, symbolic flag and
  Prop, parameter or positive codomain. Covers: permitted fresh, permitted
  restricted and forbidden consistent-looking fresh (3/3).

These are bounded implementation checks, not proofs of the adapter, decoder,
universe normalization, unknown-input handling, arbitrary sizes or consistency.

## Local paired replay (R-1101)

Factory merged `eef75463ee4932f5950d07bb4b23786732f87c82` into C-41.
The local merge `5adb836311f4981605b1047edfc5f28ee767ce19` has that exact
merge base. It retains the base's indexed differential and CI workflow and
the reviewed head's proof registrations. The Init-only fallback in the
indexed differential passed. This is **not** the post-publication replay.

With separate locked release builds of that base and local merge,
`python3 -B scripts/check-arena.py "$ARCHIVE" "$BASE_BIN" "$HEAD_BIN"`
reported all 493 public cb9adefe outcomes and first blockers unchanged:

| Inputs | Decisions on both | Declines on both |
|---|---|---|
| 258 good | 64 accepted | 194 |
| 235 bad | 41 invalid, 28 malformed | 166 |

Zero wrong or lost decisions, crashes, timeouts or other execution errors.
The separate `structures::frozen_progress` diagnostic on both trees counted
43,948 parsed records, 2,631 verified declarations and 757 published groups.
Of 360 declines, 159 first stopped on `inductive`, including 60 on
`structure formation or field` and 41 on `structure shape`.
The four declining targets above had 0, 4, 12 and 5
verified declarations respectively. **Zero new fully checked declarations
or complete decisions relative to the pinned base.** Full Mathlib was not mounted.

## Independent replay (AC-14, HOLD)

P-7254 confirmed restoration of 11 accepts and one invalid, not new gains.
Its Mathlib runs both declined at `expression`, but its head
`1933a9f6d3704f9eeb26871363846e9c64d09155` had merge base
`8de7d1f07ad463ab84623f0becc4e5fd3559a87f`, not the measured `eef75463ee49`.
Neither that report nor the local comparison closes AC-14.

Per P-7394, after Factory publishes T-423, pin the full SHAs once. With
up-to-date remote refs, run `verify_pair` before building and again after
measurement **without reassigning either SHA**:

```bash
set -euo pipefail
base_sha=eef75463ee4932f5950d07bb4b23786732f87c82
head_sha=$(factory change status C-41 | jq -er .head_sha)
verify_pair() {
    test "$base_sha" = "$(git rev-parse origin/main)" &&
    test "$head_sha" = "$(git rev-parse origin/factory/lean-32)" &&
    test "$base_sha" = "$(git merge-base "$base_sha" "$head_sha")"
}
verify_pair
printf 'base=%s head=%s\n' "$base_sha" "$head_sha"
```

On mismatch, refresh through Factory and repeat. The independent operator
must build both pinned revisions with `cargo build --release --locked`, run
the public comparison above and replay full Mathlib separately on both via
stdin. Record both full revisions, decision transitions, first blockers and
execution errors on the item board. Require zero wrong or lost decisions and
zero errors, uninterrupted proofs, passing CI and independent review on that
same published head. General Prop publication remains disabled pending LEAN-59.
