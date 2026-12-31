# Direct recursion: isolated prerequisite only

`examples/recursive` is a bounded stdin probe, **not** the Arena checker.
No `src/` code calls it. Success means the input fits the checked schema,
not that a theorem was proved. It does not install constants, perform
reduction, or supply a second declaration environment. The driver retains
only a duplicate-name set and the latest checked family for its folds.
Registration must wait for the shared checked-group interface, the single
checked environment and review of the additional typing and reduction rules.

- AC-1: Derive field types, positivity, result, elimination and computation rules; compare the entire recursor, including annotations. Test: `cargo test --locked --test recursive derive_eliminator_rules_and_fold_bodies`
- AC-2: Check independent unary, list and branching families, folds, negative and nonuniform fields, forged declarations and bounded declines. Test: `cargo test --locked --test recursive`
- AC-3: Keep the production authorization boundary unchanged. Test: `cargo test --locked --test recursive independent_families_and_folds_are_prerequisites_only`

## Checked schema

The input adapter requires format 3.2.0, unique name components per prefix,
unique level records (zero is implicit), consecutive tables and backward
expression edges. Binder names and implicitness are checked for valid syntax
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
* A fold is a canonical safe definition immediately following its family
  (apart from table entries). It abstracts a result type, one algebra per
  constructor and the major premise. Reconstruct both signature and lambda
  body using a constant motive and replacing recursive inputs to the algebra
  with induction results. This is an exact template check, not conversion or
  a verdict on arbitrary definitions. Exit 1 reports malformed input or a
  schema mismatch; exit 2 reports an unsupported shape or bound.
* Limit stdin to 1 MiB, constructors to 2–8, and fields to 0–8 per constructor.
  Classification walks at most two applications. Recursive comparisons follow
  only the bounded **derived** syntax, never unfolding an untrusted DAG.

## Implementation proof boundary

`bash scripts/check-proof.sh` with Kani 0.69.0 checks the actual functions in
`examples/recursive/field.rs`. `only_uniform_direct_fields` compares `classify`
to explicit zero-, one- and two-parameter forms over a symbolic five-node
head table (out-of-range edges are `Other`), with up to eight prior fields.
`recursive_calls_in_field_order` checks `fold_recursive` and `de_bruijn` for
all field masks through length eight and prefix lengths 0–11. The selected
indices are strictly decreasing and correspond exactly to recursive fields.
Both passed locally, including all three cover goals. This assumes correct
classification of family heads and universe arguments by the adapter. It
does not prove parsing, generation of whole minor/rule/fold terms, the
substitution or reduction theorem, or end-to-end soundness.

## Reproduce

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

Paired **production** locked release stdin replay with `scripts/check-arena.py`,
base `a27137ea968c` vs this checkout on public `cb9adefe`: both accepted 0
and declined 258 good inputs; rejected 8 bad (5 invalid, 3 malformed) and
declined 227. No changed or lost decisions, wrong answers, crashes or
timeouts. Both decline `054_indNeg` at an unsupported expression. Full
Mathlib is not provisioned here. Paired external frozen and full Mathlib
runs on the published draft, independent review and CI remain pending;
report the first stop and verified declaration count separately from verdicts.
