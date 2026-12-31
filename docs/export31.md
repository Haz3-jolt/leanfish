# Lean export 3.1.0 profile

`Decoder` selects a profile once, by exact `meta.format.version`. Other nonempty
versions decline; an empty, missing or repeated header is malformed. Exporter
and Lean provenance strings grant no authority. The 3.2.0 decoder, including
its fast binder path, is unchanged. `src/export/v31.rs` instead reads one
object at a time, matches a closed set of keys and builds the existing typed
`Field`/`Line` values. No header or index is rewritten. `Line::indexed` pairs
either key order with the correct table. The ordinary reference checks, arena,
declaration checks, kernel and EOF requirement then apply unchanged.

## Evidence for the subset

Compared `src/lean/LeanExport/Basic.lean` in Lean 4.37.1
(`6be762c4573d467cf3159beda61a8e74cc269a36`) with `Basic.lean` and
`LeanExport/Scan/Writer.lean` in 4.38.0-rc1
(`4b0b4e960f459d46bcc702df65fcda065cba602f`). The former constructs JSON
objects; the latter emits bytes from records. In both:

- `dumpName`/`writeNameLine` use `in` with `str` or `num` and prefix `pre`;
  `dumpLevel`/`writeLevelLine` use `il` with `param`, `succ` or ordered `max`
  operands. Anonymous name and zero level occupy slot 0.
- `dumpExprAux`/`writeExprLine` use `ie` from 0, `sort`, `bvar`, `app(fn,arg)`,
  `lam` and `forallE` with the same `name,type,body,binderInfo`. `const(name,us)`
  goes to the existing reference check and decline, not a new inference rule.
- `thm` and `def` both carry `name,levelParams,type,value,all`; `def` adds
  `safety,hints`. Only [standalone checked declarations](soundness.md) qualify.
  Unknown tags and other record families decline without validating their
  payload semantics. Malformed supported records are not silently skipped.

For example, exporting `Hollow` from `tests/fixtures/Inductives.lean` produces
`isReflexive` but no `hasLargeElim` in 3.1.0. The 3.2.0 type includes
`hasLargeElim`, `hasEta`, `hasProjections`, `isImpredicative` and `isK`.
Passing the old block to the new reader would incorrectly report malformed
input. `byteArrayVal` is another 3.2.0 addition.

Wire compatibility alone is insufficient. Lean 4.37.1 does **not** identify
`imax u (max v w)` with `max (imax u v) (imax u w)` in `Universes.lean`.
`Export31.lean` shows an implicit case: `A → B` needs `imax u (max u v)`
where `max u v` is declared. Both pass in 4.38.0-rc1 and fail declaration
type comparison in 4.37.1. Therefore 3.1.0 declines explicit `imax` and
restricts polymorphic definition values to lambdas ending in a sort or
variable (including zero lambdas). This also declines applications that
could hide a product. Monomorphic products use concrete levels.

For both polymorphic theorems and definitions in 3.1.0, `check_stream` uses
only the simple checker. A product domain still declines rather than retrying
with [scoped products](products.md). Otherwise a product passed to a function
could trigger the same incompatible `imax` comparison inside a theorem type.
`Scoped31.lean` exports `T (B → B)` with `B : Sort (max u v)` and
`T : Sort (max u v) → Prop`. Changing the shared arrow domain from `B` to
`_A : Sort u` gives `T (_A → B)`. Lean 4.37.1 rejects that application;
4.38.0-rc1 accepts it. The 3.1.0 checker conservatively declines both this
mutation and its valid control. This is not a proof of kernel equivalence
across releases.

## Checks and limits

`tests/fixtures/identity31.ndjson` and `identity.ndjson` are unedited exports of
`Identity.lean` from the respective distributions. To regenerate both, check
them against the fixtures, and replay the same files through Lean and Rust:

```sh
cargo build --locked --release
bash scripts/check-export31.sh /path/to/lean-4.37.1/bin /path/to/lean-4.38.0-rc1/bin
```

The script independently exports `propId` and `sortAtSucc` twice. Changing the
inner lambda body from `h` (expression 1) to `P` (expression 2) preserves all
references but returns a proposition instead of its proof. Both kernels and
both checker paths reject it. The final two negative replays use 4.37.1's
`LeanExport.Parse.parseMdata` (which skips metadata) on the unchanged 3.2.0
records to isolate the kernel differences, not to validate format selection.

Kani checks the production selector on all byte strings of length 0 through 6
and its scoped product permission for arbitrary parameter counts (three
covers), and `simple_value` against a bottom-up classification of four
backward-linked nodes (sort zero, arbitrary variables, lambdas, products and
applications; two covers). These proofs do not cover Serde, arbitrary graph
sizes, the entire translation, typing or the executable. The paired graph test
compares actual records, name tables and every expression, including both
uses of the shared variable, for the positive and mutated identity.

Local locked release replay against both `f12a9b2ba103` and `e795b0b76a86` on
the public **cb9adefe** archive: 493 inputs, 28 good accepted, 15 bad invalid,
4 bad malformed, 446 declines. Zero new decisions, wrong decisions, losses,
crashes or timeouts. Only two reasons changed. `bugs/pi-closure-context` and
`bugs/closure-level-subst` used to decline on format; now each checks `FalseTy`
and declines on `const` at `ie:3` (exit 2). Lean 4.37.1 `leanchecker --from-export`
rejects `bad` and `lower` respectively. Global constants and subsequent
conversion checks remain prerequisites; neither closure bug is resolved here.

## Acceptance gates

- AC-1: equal decoded graphs and strict profile boundaries. Test: `cargo test --locked v31`
- AC-2: genuine Lean differentials and implementation bounds. Test: `bash scripts/check-export31.sh "$OLD_BIN" "$NEW_BIN" && bash scripts/check-proof.sh`
- AC-3: require independent per-input public and full Mathlib comparisons on
  the published integrated revision, no wrong or lost decisions or errors,
  CI and review. Mathlib is not in the public archive. Operator results
  apply only to the measured pair, not to subsequent merges. Test: operator
  matched-revision Mathlib replay and `python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"`
