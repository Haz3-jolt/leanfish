# Prop elimination: isolated recursor check

When can a recursor use a proof to produce data rather than another proof?
For example, a constructor that hides a data witness shouldn't let a caller
recover it just by setting `hasLargeElim`. The release checker decides this
during [inductive formation and elimination](inductives.md). The separate
[motive check](../src/export/inductive/elim.rs) below tests part of that rule
in isolation. It doesn't authorize acceptance or publish declarations.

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

The isolated adapter `Recursor::check_elimination(decoder, arena, owner, family)`
requires structural and semantic group validation before publication.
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
The release path checks the field universe bound, impredicativity, K,
projections and eta in [formation.rs](../src/export/inductive/formation.rs),
then matches the full eliminator and rules in
[schema.rs](../src/export/inductive/schema.rs) before `CheckedGroup` publication. Its
`permits_large` uses the validated flags, not just the maximum scope above.
Freshness here does not replace `motive_target`'s generated-name check.
Do not substitute this single-family view for those checks: it has neither
the group's validated flags nor a representation for all normalized levels.

## Compare with Lean

Use Rust 1.100.0, Python 3 and `lean`, `leanexport` and `leanchecker` from the
[pinned Lean distribution](../tests/fixtures/README.md) on `PATH`. Export
`ARCHIVE` to the absolute path of the [frozen archive](performance.md#local-arena-replay).
Run the [comparison script](../scripts/check-prop-elim.sh) from the repository root:

```bash
bash scripts/check-prop-elim.sh
```

Expect `PropElim.lean` to compile (0) and `BadPropElim.lean` to fail (1) with `Type mismatch`:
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

Both checkers must accept `SealedProof`, `fromProof`, `Secret`, `fromSecret`,
the controls, `smaller` and the frozen tutorials `072_boolPropRec`,
`074_existsRec` and `076_sortElimPropRec`. Both must reject three streams
with exit 1. Lean rejects all three for large elimination. Leanfish reports
`forbidden large elimination` for `forged`, but catches the frozen attacks
earlier: `constructor field universe` for `large-elim-index-occurs` and
`recursor universe` for `large-elim-param`. A decline fails the comparison.

The [isolated tests](../src/export/inductive/elim/tests.rs) don't give export
verdicts. They skip `fromProof`, `fromSecret` and the controls. For the other
streams they decode non-group records with an empty declaration map, check
the final group's structure and supply independently specified family facts.
The adapter checks the actual motive, prefix and flag against those assumptions.
Both frozen attacks pass structure but fail that comparison, as does `forged`.
The [CLI regression](../tests/cli/prop_elim.rs) starts from the checked `HiddenAt`
export, rejects extra computation rules and a forged large flag, and requires
`unsupported: inductive result requires reduction` for both scopes when a
let hides the family result sort.

## Bounded proofs

`bash scripts/test-kani-setup.sh` runs `scripts/check-proof.sh` with Kani 0.69.0.
Both [elimination harnesses](../src/export/inductive/elim/proof.rs) use unwind 3,
including unwinding assertions:

- `prop_elimination_scope` compares `eligibility` with a case table on zero,
  one or two constructors (same telescope for the pair), zero or one uniform
  data parameter, up to two total binders, zero or one index (compound or
  last field), proof/data and recursion bits, and Prop, positive or one
  parameter result. At a parameter result the data alternative uses that
  same level. Covers: proof singleton, hidden witness, bare index restriction
  and possibly-zero alternatives.
- `prop_motive_matches_scope` checks `check_motive` against a codomain-based
  specification for empty and two-nullary Prop families with one inherited
  level, 0–2 recursor levels with arbitrary 32-bit names, symbolic flag and
  Prop, parameter or positive codomain. Covers: permitted fresh, permitted
  restricted and forbidden consistent-looking fresh.

These are bounded implementation checks, not proofs of the adapter, decoder,
universe normalization, unknown-input handling, arbitrary sizes or consistency.

## Check release coverage

Passing the isolated tests doesn't extend release coverage. The historical
local comparison recorded at `980cb04a4576aa904062e6c39812ba81452cebc6:docs/prop-elim.md`
found no change from the [downloadable subset baseline](performance.md#local-arena-replay).
It didn't include full Mathlib. For an [independent replay](structures.md#independent-operator-replay),
pin both revisions before building, confirm the pair hasn't changed after
measurement and report the separate full-stream results, not just prefix progress.
