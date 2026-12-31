# Direct and function-field recursion: isolated prerequisite only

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
  those variables in order as its result. A field is a type parameter's
  element or the fully applied family under zero to four function binders
  whose domains are type parameters. Require at least one recursive field.
  Decline indexed, nested and mutual groups and higher-order folds.
* Derive `motive : F params → Sort v` for fresh `v`. Each minor binds its
  constructor fields, then one induction hypothesis per recursive field in order,
  and returns the motive at the fully applied constructor. The final major
  premise returns the motive at that premise. For each rule derive lambdas
  over parameters, motive, minors and fields, selecting the corresponding
  minor applied to all fields and the same recursor called on each recursive
  field (pointwise under lambdas for function fields). Compare the full syntax with bound variables converted from slots
  to de Bruijn indices. Never evaluate a supplied RHS.
* A fold is a canonical safe definition immediately following its family
  (apart from table entries). It abstracts a result type, one algebra per
  constructor and the major premise. Reconstruct both signature and lambda
  body using a constant motive and replacing recursive inputs to the algebra
  with induction results. This is an exact template check, not conversion or
  a verdict on arbitrary definitions. Exit 1 reports malformed input or a
  schema mismatch; exit 2 reports an unsupported shape or bound.
* Limit stdin to 1 MiB, constructors to 2–8, and fields to 0–8 per constructor.
  Direct classification walks at most two applications. Recursive comparisons follow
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
typing (LEAN-47), shared rule validation (LEAN-46), checked constants and
registration are separate prerequisites. Production `src/export.rs` still
declines inductive semantics after structural checks.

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

## Reproduce

With the pinned `lean` and `leanexport` on `PATH`, run
`bash scripts/check-recursive-occurrence.sh` (optional archive argument,
then additional locked-release binaries for the three retention controls).
It regenerates `Branch.ndjson`, `Sprout.ndjson` and `Grove.ndjson`, checks the separate
negative Lean source and runs the focused Rust tests and release binaries.
Lean rejects the negative declaration, so its stdin case is **synthetic**:
replace `A → Branch A` with `Branch A → A` in the constructor only.

R-557 local locked-release replay, **not** the published draft comparison:

* Base: `3357e9e31cf776a44a87d69b80680e2bfba63657` (`origin/main`).
* Candidate: `72d6c16c62df1ad8bd5182ecc36a7551ac259c58` (provider merge,
  with the base as its second parent). The probe is candidate-only.

| Input | Lean 4.38.0-rc1 `leanchecker --from-export` | Release probe | Production stdin, both |
|---|---|---|---|
| Branch | 0 | 0 prerequisite | 2 unsupported: expression |
| Grove (direct and mixed branches) | 0 | 0 prerequisite | 2 unsupported: expression |
| Sprout | 0 | 2 indexed group; field and IH tested separately | 2 unsupported: expression |
| Negative mutation | 1 non positive occurrence | 1 negative recursive occurrence | 2 unsupported: expression |
| tutorial/116 | 1 non positive occurrence | placeholder recursor is not rule evidence | 2 unsupported: expression |
| tutorial/117 | 1 non valid occurrence | placeholder recursor is not rule evidence | 2 unsupported: expression |
| tutorial/118, 119, 120, 121, 122 | 0 | not used as rule evidence | 2 unsupported: expression |

The pinned archive lacks `corner-cases/positivity-whnf` (P-813). No
substitute is counted. Nine large valid cases outside the 493 public inputs
are also unmeasured.

| cb9adefe public suite | Base | Candidate |
|---|---|---|
| 258 good | 30 accepted, 228 declined | 30 accepted, 228 declined |
| 235 bad | 16 invalid, 4 malformed, 215 declined | 16 invalid, 4 malformed, 215 declined |

All 493 transitions were unchanged: zero false accepts, false rejects, lost
decisions, crashes, timeouts or other errors. The independently built local
production binaries were byte-identical: **0 newly fully checked declarations,
0 complete decision gains**. The function-field and IH checks are standalone
progress only. Of 443 declines on each side, 441 stopped at expression
decoding, one at an axiom and one at product conversion. Both
`bad/bugs/pi-closure-context` and `bad/bugs/closure-level-subst` now stop at
expression decoding on both sides. The format declines on the older head in
P-2722 predate the export 3.1 merge. Full Mathlib was not available locally.

### Integrated evidence gate (LEAN-35 AC-15/16)

P-2132 retained 49 decisions on `2181d3ce9077` → `8bd8af14841d`, but predates
C-22. Pairing the same head with the newer base (P-2376) lost
`good/perf/level-max-imax`: the old binary declined with `unsupported: too
many universe parameters`. Both local binaries now accept it and
`good/tutorial/029_defEqLambda` (exit 0), and reject
`bad/bugs/open-term-cache-context` (exit 1, `invalid: product type mismatch`),
matching Lean's decisions. These are retained decisions, not gains.

P-3092 retained all 50 decisions and both sides declined full Mathlib at
expression decoding. The measured head `3652c08400c0640fd114cc01079c9056a032a1eb`
and the base above had merge base `de714fd3c34b`. The head lacked the Kani
lock, so P-3092 is historical only. The provider merge retains the base's
setup and concurrency tests and adds only the two occurrence harnesses to
its proof script. Check the provider checkout before publication:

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
archive in a separate target directory, runs the three controls on both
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

Paired **production** locked release stdin replay with `scripts/check-arena.py`,
base `a27137ea968c` vs this checkout on public `cb9adefe`: both accepted 0
and declined 258 good inputs; rejected 8 bad (5 invalid, 3 malformed) and
declined 227. No changed or lost decisions, wrong answers, crashes or
timeouts. Both decline `054_indNeg` at an unsupported expression. Full
Mathlib is not provisioned here. Paired external frozen and full Mathlib
runs on the published draft, independent review and CI remain pending;
report the first stop and verified declaration count separately from verdicts.
