# Prop elimination: isolated recursor check

**No release authorization.** On `e795b0b76a86e5c01349cb16c65ff8b1dc1d6fcd`
the decoder declines `const` before group checking on every targeted stream.
Even [structural success](inductives.md) cannot produce a checked group. The
new code neither publishes declarations nor consults Lean or test metadata.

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
LEAN-12's constant support and the LEAN-15/16/21 checked-group consumers are
not present on this base. Integration and atomic publication remain separate.

## Differential (R-293, repeated in R-565)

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
| Genuine `SealedProof`, `Secret` | 0 | 2 / const | pass both |
| Genuine `fromProof`, `fromSecret`, controls | 0 | 2 / const | not scored |
| Synthetic `smaller` | 0 | 2 / const | pass |
| Synthetic `forged` | 1 | 2 / const | invalid |
| good/tutorial/072_boolPropRec | 0 | 2 / const line 6 | pass |
| good/tutorial/074_existsRec | 0 | 2 / const line 23 | pass |
| good/tutorial/076_sortElimPropRec | 0 | 2 / const line 7 | pass |
| bad/bugs/large-elim-index-occurs | 1 | 2 / const line 9 | invalid |
| bad/bugs/large-elim-param | 1 | 2 / const line 30 | invalid |

R-565 reproduced these outcomes with the pinned toolchain. The release
diagnostic is `unsupported: expression`; the first `const` record identifies
the more specific blocker on these streams, not on every expression decline.

The last column is **not** an export verdict. In `elim/tests.rs` the script's
additional tests project constants to placeholders, retain Pi edges and
levels, check the final group's structure and supply independently specified
family facts. The production adapter checks the actual motive, prefix and
flag against those assumptions. The two frozen attacks pass structure but
fail that comparison. The CLI regression also checks that a synthetic group
with enough structure to reach the semantic boundary still declines.

## Implementation proofs and gates

In R-565, `bash scripts/check-proof.sh` passed all 22 registered harnesses
with Kani 0.69.0 (65/65 covers). Both elimination harnesses use unwind 3,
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

## Paired replay (R-565)

Factory integrated `3357e9e31cf776a44a87d69b80680e2bfba63657` as the second
parent of `b3ccda1d31ceade2653995fde0909314ae0f869f`. The local locked
release comparison (`python3 -B scripts/check-arena.py "$ARCHIVE" "$BASE_BIN" "$HEAD_BIN"`)
used that base and the refreshed checkout (only tests and docs changed after
the merge). All 493 public cb9adefe outcomes and first blockers were unchanged:

| Inputs | Decisions on both | First declines on both |
|---|---|---|
| 258 good | 30 accepted | 227 expression, 1 product requires conversion |
| 235 bad | 16 invalid, 4 malformed | 214 expression, 1 axiom |

Zero wrong or lost decisions, crashes, timeouts or other execution errors.
**Zero new fully checked declarations or complete decisions.** Full Mathlib
was not mounted. P-3048's independent comparison used the same base but
the earlier `b9ff8971f0764ac5dab0a4410e3240605c6d9909` head, which had not
integrated it. Its unchanged Mathlib expression decline is not clearance.

**AC-14 remains open.** Per P-3350, pin the published C-41 `head_sha` after
T-217, not the pre-snapshot merge, and the integrated base above, not a
floating main. On another refresh, recompute the merge base and repeat.
Record both full revisions, transitions, first blockers and execution errors
for independent cb9adefe and full Mathlib runs on the item board. Require
zero wrong or lost decisions and zero errors, passing CI and independent
review on that same head. Release remains disabled.
