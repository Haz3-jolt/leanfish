# Direct recursion in 3.2.0 exports

After the [structural checks](inductives.md), `Inductive::check_semantics`
routes recursive groups with multiple constructors to `check_recursive` in
`src/export/recursive.rs`. The [one-field structure](structures.md) path is
unchanged. Both validators return a `CheckedGroup` containing the family,
constructors ordered by validated `cidx`, and recursor. `CheckedGroup::publish`
preflights canonical names before extending the same signature map used by
theorems and definitions. No provisional signature or rule body is published.
`Recursor::Direct` makes inference decline elimination before taking arguments.
The `Recursive.lean` family exports work independently; the full fixture with
fold definitions still declines.

## LEAN-52 acceptance

- AC-1: Validate the direct schema before publication, including renamed forms,
  and decline unsupported shapes. Test: `cargo test --locked --test cli recursive`
- AC-2: Exercise adversarial stdin and rollback, including a collision with the
  recursor via a canonical name alias. Test: `cargo test --locked recursive_publication_is_atomic`
- AC-3: Require base exit 2 and head exit 0 on regenerated `Tally`, compare pinned
  Lean and replay all 493 frozen cases without wrong or lost decisions.
  Test: `bash scripts/check-recursive.sh "$base" "$binary" "$archive"`

The script needs Python 3, `jq`, Lean 4.38.0-rc1 (commit `4b0b4e960f45`),
its bundled exporter and `leanchecker-paranoid`. Set `base` to the locked
release binary built from the exact base **before** rebuilding the head,
`binary` to `${CARGO_TARGET_DIR:-target}/release/leanfish` after `cargo build
--release --locked`, and `archive` to the `cb9adefe` tarball below. The Lean
checker is a differential test only; the Rust binary reads stdin alone.

Local R-714 locked release replay on `f95da56cb891` and the merged tree:

| Frozen public cases | Base | Direct recursion |
|---|---:|---:|
| Valid accepted / declined | 32 / 226 | 33 / 225 |
| Invalid rejected / declined | 42 / 193 | 44 / 191 |
| Wrong answers / lost decisions / errors | 0 / 0 / 0 | 0 / 0 / 0 |

Regenerated `Tally` moves from exit 2 to 0, as does `tutorial/044_natDef`
(family `N`). Both revisions accept `renovation/066_PBox` at record 41 and
through EOF; the pre-merge `c4ced3e0d619` declined at that record.
The two new rejections (`116_reflOccLeft`,
`117_reflOccInIndex`) reach inconsistent recursor counts **after** a valid
recursive group; these are structural failures, not indexed positivity checks.
Separate `structures::frozen_progress` diagnostics on the same 493 inputs
count 21,206 → 23,106 parsed records, 78 → 303 verified declarations and
4 → 60 published groups. Of 416 remaining declines, 389 stop at an inductive,
including 135 at `Eq`. Of the 46 previous `Nat` group-size stops, 13 now
stop at `Eq`, 12 at `Bool`, four at literals and three at `OfNat`; two are
the new rejections and 12 decline elsewhere or outside the direct schema.

The differential covers Tally, Strand, Canopy, Nat and List separately,
the mixed Tally/Zero/Strand stream,
renaming and constructor reordering, plus forged recursive operands, recursor
types, rule order, wrong results, negative and nonuniform fields. Full Mathlib
and nine omitted cases are not available locally. Published-head independent
replay, CI and review remain separate gates.

## LEAN-18 probe

`examples/recursive` is a bounded stdin probe, **not** the Arena checker.
No `src/` code calls it. Success means the input fits the checked schema,
not that a theorem was proved. It does not install constants, perform
reduction, or supply a second declaration environment. The driver retains
only a duplicate-name set and the latest checked family for its folds.
It shares the field classifier, binder operations and eliminator derivation in
`src/export/recursive/` with production, but not its decoder or fold templates.

## Checked schema

Both paths use consecutive tables and backward expression edges. The probe
requires unique names and levels; production compares canonical names and
checks the actual level constructors. Binder names and implicitness are checked for valid syntax
but ignored when comparing terms. No input metadata chooses a reduction.

* One safe family in `Type` or `Type u`, with zero to two type parameters
  in that same universe. Infer their count from the telescope. Check each
  constructor's parameter prefix and require the exact family applied to
  those variables in order as its result. A field can only be a type
  parameter's element or that same fully applied family. Require at least
  one direct recursive field. This whitelist suffices for strict positivity;
  it is not a general positivity algorithm. In particular a direct occurrence
  in a function domain fails even if `isRec` is false. Decline indexed,
  nested, mutual and higher-order recursion outside the schema.
* Derive `motive : F params → Sort v` for fresh `v`. Each minor binds its
  constructor fields, then one `motive field` per recursive field in order,
  and returns the motive at the fully applied constructor. The final major
  premise returns the motive at that premise. For each rule derive lambdas
  over parameters, motive, minors and fields, selecting the corresponding
  minor applied to all fields and the same recursor called on each recursive
  field. Compare the full syntax with bound variables converted from slots
  to de Bruijn indices. Never evaluate a supplied RHS.
* **Probe only:** a fold is a canonical safe definition immediately following its family
  (apart from table entries). It abstracts a result type, one algebra per
  constructor and the major premise. Reconstruct both signature and lambda
  body using a constant motive and replacing recursive inputs to the algebra
  with induction results. This is an exact template check, not conversion or
  a verdict on arbitrary definitions. Exit 1 reports malformed input or a
  schema mismatch; exit 2 reports an unsupported shape or bound.
* Limit constructors to 2–8 and fields to 0–8 per constructor. Only the probe
  limits stdin to 1 MiB.
  Classification walks at most two applications. Recursive comparisons follow
  only the bounded **derived** syntax, never unfolding an untrusted DAG.

## Implementation proof boundary

`bash scripts/check-proof.sh` with Kani 0.69.0 checks the actual functions in
`src/export/recursive/field.rs`. `only_uniform_direct_fields` compares `classify`
to explicit zero-, one- and two-parameter forms over a symbolic five-node
head table (out-of-range edges are `Other`), with up to eight prior fields.
`recursive_calls_in_field_order` checks `fold_recursive` and `de_bruijn` for
all field masks through length eight and prefix lengths 0–11. The selected
indices are strictly decreasing and correspond exactly to recursive fields.
`export::recursive::direct_call_operand` checks the production matcher for an
expected variable against a symbolic index or nullary constant, symbolic slot
and depth 0–19 (11 prefix binders plus eight fields). The three harnesses have
six covers altogether. This assumes correct
classification of family heads and universe arguments by the adapter. It
does not prove parsing, generation of whole minor/rule/fold terms, the
substitution or reduction theorem, or end-to-end soundness.

## Reproduce the probe

Use Rust 1.100.0 and the [fixture toolchain](../tests/fixtures/README.md)
(Lean 4.38.0-rc1 with bundled `leanexport`). The checked-in NDJSON is exporter
stdout. The Lean source also checks the four fold equations by `rfl`.

```bash
set -euo pipefail
mkdir -p target
lean -R tests/fixtures -o target/Recursive.olean tests/fixtures/Recursive.lean
LEAN_PATH=target leanexport Recursive -- tallyFold strandFold Canopy >target/recursive.ndjson
cmp tests/fixtures/recursive.ndjson target/recursive.ndjson
cargo build --release --locked --example recursive
probe="${CARGO_TARGET_DIR:-target}/release/examples/recursive"
"$probe" <target/recursive.ndjson
LEAN_PATH=target leanexport Recursive -- Nat List | "$probe"
LEANFISH_RECURSIVE_BIN="$probe" cargo test --locked --test recursive
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
tar -xOf "$archive" bad/tutorial/054_indNeg.ndjson >target/negative.ndjson
status=0
"$probe" <target/negative.ndjson 2>target/negative.log || status=$?
test "$status" = 1
grep -Fx 'invalid: negative recursive occurrence' target/negative.log
```

Local R-90 probe: three groups and two folds matched, as did separate Nat
and List groups. The frozen negative failed on the constructor, before its
also-inconsistent recursor. No additional verified declarations or complete
decisions follow from those results.

Historical R-90 **production** locked release stdin replay with `scripts/check-arena.py`,
base `a27137ea968c` vs the isolated probe change on public `cb9adefe`: both accepted 0
and declined 258 good inputs; rejected 8 bad (5 invalid, 3 malformed) and
declined 227. No changed or lost decisions, wrong answers, crashes or
timeouts. Both decline `054_indNeg` at an unsupported expression. Full
Mathlib is not provisioned here. Paired external frozen and full Mathlib
runs on the published draft, independent review and CI remain pending;
report the first stop and verified declaration count separately from verdicts.
