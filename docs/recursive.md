# Direct recursion in 3.2.0 exports

After the [structural checks](inductives.md), `Inductive::check_semantics`
routes recursive groups with multiple constructors to `check_recursive` in
`src/export/recursive.rs`. Like the [structure validator](structures.md),
it returns a `CheckedGroup` containing the family,
constructors ordered by validated `cidx`, and recursor. `CheckedGroup::publish`
preflights canonical names before extending the same signature map used by
theorems and definitions. No provisional signature or rule body is published.
The [shared converter](conversion.md) uses the validated rule for a constructor
major, passing its fields but not repeating its parameters. The full
`Recursive.lean` fixture, including `tallyFold` and `strandFold`, checks in
the release binary (`recursive::direct_families_and_renamings`).

For constructor parameters, production checks each domain is a type and
compares it by conversion with the corresponding family domain under the
preceding parameters. Generated recursor and rule annotations still require
the exact schema. `bash scripts/check-conversion.sh` compares all three
positions with pinned Lean using a let equivalent to `Type u`, and tests
a mismatched universe.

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
It shares the direct field classifier, binder operations and direct eliminator derivation in
`src/export/recursive/` with production, but not its decoder or fold templates.

## Checked schema

Both paths use consecutive tables and backward expression edges. The probe
requires unique names and levels; production compares canonical names and
checks the actual level constructors. Binder names and implicitness are checked for valid syntax
but ignored when comparing terms. No input metadata chooses a reduction.

* One safe family in `Type` or `Type u`, with zero to two type parameters
  in that same universe. Infer their count from the telescope. Check each
  constructor's parameter prefix and require the exact family applied to
  those variables in order as its result. A field is a type parameter's
  element or the fully applied family. **Probe only:** the latter may occur
  under up to four function binders whose domains are type parameters.
  Require at least one recursive field.
  Decline indexed, nested and mutual groups and higher-order folds.
* Derive `motive : F params → Sort v` for fresh `v`. Each minor binds its
  constructor fields, then one induction hypothesis per recursive field in order,
  and returns the motive at the fully applied constructor. The final major
  premise returns the motive at that premise. For each rule derive lambdas
  over parameters, motive, minors and fields, selecting the corresponding
  minor applied to all fields and the same recursor called on each recursive
  field (pointwise under lambdas for probe function fields). Compare the
  full syntax with bound variables converted from slots
  to de Bruijn indices. Never evaluate a supplied RHS.
* **Probe only:** a fold is a canonical safe definition immediately following its family
  (apart from table entries). It abstracts a result type, one algebra per
  constructor and the major premise. Reconstruct both signature and lambda
  body using a constant motive and replacing recursive inputs to the algebra
  with induction results. This is an exact template check, not conversion or
  a verdict on arbitrary definitions. Exit 1 reports malformed input or a
  schema mismatch; exit 2 reports an unsupported shape or bound.
* Limit constructors to 2–8 and fields to 0–8 per constructor. Only the probe
  limits stdin to 1 MiB. Direct classification walks at most two applications.
  Recursive comparisons follow
  only the bounded **derived** syntax, never unfolding an untrusted DAG.

## Function fields (LEAN-35)

`examples/recursive/occurrence.rs` consumes a checked family shape and the
number of preceding fields. `parameters` records a type parameter as `None`
and a unary type family `B : A → Type u` as `Some(slot_of_A)`. The group
checker supplies only type parameters. The isolated classifier also handles
`B x` for an earlier local `x : A`, and up to two indices (scoped variables
or a variable applied to one variable). It assumes the parameter telescope
and **does not check index types** or authorize an indexed declaration.

Follow only Π codomains. Scan both children of applications and products in
domains and indices for the owner, even under a second negative position:
`(F A → A) → A` fails. Require exact universes, full arity and unchanged
parameter variables at the new depth. A family-free neutral result gives
no witness. Unknown constants, normalization, unproved domains, nested
fields and bounds decline; the scan has 64 node reads per field, 16 pending
siblings, at most four arguments and eight preceding fields.

For `f : Π xs, F params (indices xs)` derive
`Π xs, motive (indices xs) (f xs)`. Parameter slots stay fixed; previous
fields are located relative to `f`, and local slots start **after** all
fields and earlier hypotheses. For nonindexed groups the rule instead
abstracts those locals over `rec params motive minors (f xs)`. Supplied
minor types, rule annotations and RHSs must match exactly. General indexed
typing (LEAN-47), shared function-rule validation (LEAN-46), checked constants
and function-field registration are separate prerequisites. The probe keys
witnesses by constructor name and field offset. Only groups with witnesses
use `function_eliminator`; direct-only groups use the shared derivation.
Production checks supported structures and direct recursion, but never
uses this standalone occurrence result to register a family.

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

`examples/recursive/proofs.rs` runs two additional bounded implementation
checks. `strictly_positive_function_fields` compares the actual walk with
an independent case split for one Π, one parameter, 0–8 prior fields and
one index. The parameter index, level match and presence of family
applications in the domain and index vary symbolically. Four covers reach
success, negative, recursive index and captured parameter. The proof starts
at the `View` adapter, not JSON or level comparison.
`occurrence::higher_order_ih_preserves_bindings` checks the complete boxed
term from a scoped witness for `x : A, y : B x`, two indices (local and
previous field), 1–7 prior fields, 0–7 preceding minors and up to one IH
per prior field. It checks both arguments in order and covers two fields
and one earlier IH. It excludes term destruction, classifier-to-witness
composition and general typing. The Sprout differential exercises that
composition against independently constructed syntax and Lean's actual IH.

## Reproduce the probe

With the pinned `lean`, `leanchecker` and `leanexport` on `PATH`, run
`bash scripts/check-recursive-occurrence.sh` (optional archive argument,
then additional locked-release binaries for the same stdin comparisons).
It regenerates `Branch.ndjson`, `Sprout.ndjson` and `Grove.ndjson`, checks the separate
negative Lean source and runs the focused Rust tests and release binaries.
Lean rejects the negative declaration, so its stdin case is **synthetic**:
replace `A → Branch A` with `Branch A → A` in the constructor only.

R-754 local locked-release replay: pinned base
`dfda29fef86cda9d0dbb0bf8c4755e3fc09623de` versus the scratch merge of that
base into `b951bd779cee522f93a37db3da449b4e5f0892a3` (C-43). The probe column
is for the merge only. This is not an independent published-pair report.

| Input | Lean 4.38.0-rc1 `leanchecker --from-export` | Release probe | Production stdin, both |
|---|---|---|---|
| Branch | 0 | 0 prerequisite | 2 unsupported: constructor field type |
| Grove (direct and mixed branches) | 0 | 0 prerequisite | 2 unsupported: constructor field type |
| Sprout | 0 | 2 indexed group; field and IH tested separately | 2 unsupported: inductive semantics |
| Negative mutation | 1 non positive occurrence | 1 negative recursive occurrence | 1 invalid: negative recursive occurrence |
| tutorial/044 | 0 | not used as rule evidence | 0 accepted |
| tutorial/116 | 1 non positive occurrence | placeholder recursor is not rule evidence | 1 malformed: inconsistent recursor parameters |
| tutorial/117 | 1 non valid occurrence | placeholder recursor is not rule evidence | 1 malformed: inconsistent recursor parameters |
| tutorial/118, 119 | 0 | not used as rule evidence | 2 unsupported: structure elimination mode |
| tutorial/120, 121 | 0 | not used as rule evidence | 2 unsupported: group size |
| tutorial/122 | 0 | not used as rule evidence | 2 unsupported: structure shape |

The pinned archive lacks `corner-cases/positivity-whnf` (P-813). No
substitute is counted. Nine large valid cases outside the 493 public inputs
are also unmeasured.

| cb9adefe public suite | Base | Candidate |
|---|---|---|
| 258 good | 33 accepted, 225 declined | 33 accepted, 225 declined |
| 235 bad | 21 invalid, 23 malformed, 191 declined | 21 invalid, 23 malformed, 191 declined |

All 493 transitions were unchanged: zero false accepts, false rejects, lost
decisions, crashes, timeouts or other errors. The independently built local
production binaries were byte-identical: **0 newly fully checked declarations,
0 complete decision gains**. The function-field and IH checks are standalone
progress only. Of 416 declines on each side, 266 stopped at structure shape,
104 at group size and eight at structure elimination mode. The three losses
on the stale P-4643 pair (044, 116 and 117) did not recur locally. Independent
cb9adefe and full Mathlib results are still required on the published merge.

### Integrated evidence gate (LEAN-35 AC-15/16)

P-2132 retained 49 decisions on `2181d3ce9077` → `8bd8af14841d`, but predates
C-22. Pairing the same head with the newer base (P-2376) lost
`good/perf/level-max-imax`: the old binary declined with `unsupported: too
many universe parameters`. Both local binaries now accept it and
`good/tutorial/029_defEqLambda` (exit 0), and reject
`bad/bugs/open-term-cache-context` (exit 1, `invalid: product type mismatch`),
matching Lean's decisions. These are retained decisions, not gains.

Check ancestry and retention of the base's Kani lock, setup and concurrency
tests in the provider checkout before publication:

```bash
set -euo pipefail
git merge-base --is-ancestor origin/main HEAD
git diff --exit-code origin/main HEAD -- scripts/kani-lock.sh scripts/setup-kani.sh \
    scripts/test-kani-concurrency.sh scripts/test-kani-setup.sh
bash scripts/test-kani-setup.sh
```

In a clean, full checkout of the published head with both remote-tracking
refs refreshed, use the report's full SHAs. The script checks the refs,
checkout and ancestry before and after replay, builds the base from its Git
archive in a separate target directory, runs the six retention controls on both
binaries and compares all public inputs with `scripts/check-arena.py`.

```bash
bash scripts/check-recursive-occurrence.sh --published-pair "$BASE_SHA" "$HEAD_SHA" "$ARCHIVE"
```

The public check cannot replace independent cb9adefe and full Mathlib reports
on the draft. Require both for that exact pair, plus CI (including
`export::v31::proofs::{exact_version,polymorphic_values}`, `wide_parameter_rules`,
`strictly_positive_function_fields` and `occurrence::higher_order_ih_preserves_bindings`)
and independent review on the published head. Record each
suite's decisions, declines, omissions, newly fully checked declarations and
complete decision gains separately. Require zero wrong or lost decisions and
zero execution errors. At review, refresh both refs again and check the
reported pair without substituting the local provider merge. If any check
fails, refresh the draft and repeat the comparisons.

```bash
set -euo pipefail
test "$BASE_SHA" = "$(git rev-parse origin/main)"
test "$HEAD_SHA" = "$(git rev-parse origin/factory/lean-35)"
test "$HEAD_SHA" = "$(git rev-parse HEAD)"
git merge-base --is-ancestor "$BASE_SHA" "$HEAD_SHA"
```

### Original direct-recursion replay (LEAN-18)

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
