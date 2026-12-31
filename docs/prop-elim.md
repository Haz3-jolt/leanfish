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
legal. An unresolved telescope, absent group facts or missing sorts/indices
decline; there is no fallback from unknown to small elimination.

The borrowed view is an assumption boundary, not a certificate. The caller
must supply **the same** structurally matched group, canonical scoped levels,
checked uniform parameter domains, family and field sorts, complete ordered
constructor telescopes, recursive occurrence facts and checked result
applications (including the head, universes and index typing). Leave facts
absent when unresolved. Neither these inputs nor formation, positivity,
other flags, full recursor typing or computation rules follow from this check.
LEAN-12's constant support and the LEAN-15/16/21 checked-group consumers are
not present on this base. Integration and atomic publication remain separate.

## Differential (R-293)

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

The last column is **not** an export verdict. In `elim/tests.rs` the script's
additional tests project constants to placeholders, retain Pi edges and
levels, check the final group's structure and supply independently specified
family facts. The production adapter checks the actual motive, prefix and
flag against those assumptions. The two frozen attacks pass structure but
fail that comparison. The CLI regression also checks that a synthetic group
with enough structure to reach the semantic boundary still declines.

## Implementation proofs and gates

In R-293, `bash scripts/check-proof.sh` passed all 12 then-registered harnesses with Kani 0.69.0.
Both new harnesses use unwind 3, including unwinding assertions:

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

With locked binaries built before and after this change on the same base,
`python3 -B scripts/check-arena.py "$ARCHIVE" "$BASE_BIN" "$HEAD_BIN"`
found no transitions in the 493 public cases: 28 accepts and 230 declines on
good inputs; 15 invalid, 4 malformed and 216 declines on bad inputs. Zero
wrong or lost decisions, crashes, timeouts or other execution errors. **Zero
new fully checked declarations or complete decisions.** This is local evidence
only. Factory CI, independent review and independent paired cb9adefe and full
Mathlib measurements on the refreshed integrated revision and matching base
remain open gates. Full Mathlib was not mounted here; repeat after integration
or any base change, recording both pins, first blockers, checked counts,
transitions and errors before considering authorization.
