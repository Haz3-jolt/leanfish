# Nested occurrences

Can a `Tree` contain a `Chain` of smaller trees? The [nested occurrence
probe](../examples/nested) checks how the recursive argument appears in
one field. It reads a bounded 3.2.0 export containing a container followed
by one family. Success does not install either group, authorize reduction
or affect `leanfish`.

## Checked fragment

* Reuse the [direct probe](recursive.md)'s strict record and backward
  reference tables, direct field classifier and `check::group`. Limit input
  to 1 MiB **before** UTF-8 decoding: oversized streams decline even if the
  extra byte starts a multibyte character. In-bound invalid UTF-8 is malformed.
  Allow one member per group, at most two parameters, eight constructors
  and eight fields per constructor. Read the type telescope, then check the
  parameter prefix, field count and fully applied result of **every**
  constructor. Check ownership, order and distinct names. Counts and flags
  cannot establish positivity.
* For positive evidence the prior group must pass the direct probe, including
  its derived recursor type and rules. This limits it to recursive sums with
  at least two constructors and one or two type parameters in `Type` or
  `Type u`. Its fields are parameter elements or uniform direct recursive
  applications. `Box (Box α)` in place of `Box α` violates uniformity even
  if `numParams` is one. Intersect eligible positions across constructors.
  A function field `α → β` removes the domain position: substituting `Bad`
  there would put `Bad` in a function domain. Such arrows and mixed/Prop
  sorts are analyzed for diagnostics only; without a checked prior group
  **no** position can produce evidence.
* The second group has no indices and exactly one nested field. Other fields
  must be direct. For success its parameters and result share `Type` or
  `Type v`. Match the earlier container's identity and universe arity;
  instantiate its one level at zero, the current level variable or closed
  one. Compare both the parameter and result sorts to the recursive family
  sort. In particular `Prop → Type` cannot nest a proposition and a Prop
  container cannot nest a Type family. No cumulativity or reduction is
  assumed. Unknown levels and unsupported sort expressions decline.
* Strip exactly the container arity. Exactly one argument must be the
  current family with its declared levels and all parameters in order.
  For `p` parameters after `k` fields these are de Bruijn indices
  `k+p-1, …, k`. Other container arguments must be in-scope type parameters.
  Direct or nested recursion in a function domain fails. Unknown heads,
  general products, more nesting, dependent arguments and larger shapes
  decline, rather than being treated as positive.

The private container analysis keeps the checked direct family separately
from diagnostic information. `NestedOccurrence` reports the container and
family name/level IDs, parameter position (zero based), family arity,
constructor, depth and recursive expression ID. Its ordered arguments use
`Parameter(slot)` in origin order or `Recursive` for the family applied to
all parameters; there are no residual indices. These IDs are local to the
input; the report is not a transferable capability. The current group's
recursors and ancillary flags are **not** verified. Registering the group
would also require scoped auxiliary families and checked recursors, including
rule bodies. The [production checker](../src/export/inductive.rs) checks the
direct `Chain` group and declines `Tree` at `unsupported: nested inductive recursors`.

## Lean and Rust controls

From the repository root with Rust 1.100.0 and Cargo's default target
directory, compare the two programs on the same [export](../tests/fixtures/nested.ndjson):

```bash
cargo test --locked --test nested
cargo build --release --locked --bin leanfish --example nested
target/release/examples/nested < tests/fixtures/nested.ndjson
target/release/leanfish < tests/fixtures/nested.ndjson
echo $?
```

The probe prints `NestedOccurrence` evidence on stderr and exits 0.
The last command prints `2`: `leanfish` declined the whole stream.

To regenerate the exports, use Python 3.10 or newer and select the
[fixture toolchain](../tests/fixtures/README.md) (Lean 4.38.0-rc1).
Put the distribution's `leanexport` and `leanchecker` on `PATH`:

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
bash scripts/check-nested.sh
```

The script regenerates and compares `tests/fixtures/nested.ndjson` (unedited
`leanexport Nested -- Tree` stdout) and separately exports `Grove`. Both
elaborate and pass `leanchecker --from-export`. The locked release probe
finds `Chain (Tree α β)` at position 0 after one preceding field, and
`Pairs α (Grove α)` at position 1 with a polymorphic universe. The
production library and locked release stdin binary decline the first export
at the nested recursor guard. The prefix counter credits only `Chain`, its
two constructors and its recursor, not `Tree` or its auxiliaries.

`BadNested.lean` produces two elaborator parameter mismatches (`Twisted`
and `Swapped`), a kernel non-positive occurrence (`Contra`), and two
kernel universe mismatches (`Holds` and `Raise`). These failures do not
produce Lean exports. `tests/nested.rs` uses **synthetic** mutations of the
positive export to isolate those checks. It also varies names, binder
depth, missing/replaced/captured arguments, direct and nested domains,
recursor evidence, instantiated levels and unresolved prerequisites. The
probe's diagnostics are about this fragment, not verdicts on whole inputs.

## Implementation proofs

The [Kani setup and proof run](../CONTRIBUTING.md#choose-additional-checks)
include two harnesses for the [probe rules](../examples/nested/rules.rs):

* `eligible_positions` compares the per-constructor bit mask to two
  independent Boolean positions over zero to eight symbolic field uses and
  one or two parameters. Unknown/nonuniform uses cannot produce a mask;
  domain uses remove the corresponding position. It has three cover goals.
* `nested_spines` runs `occurrence` with arbitrary instantiated sorts, mask
  and prior-check status, zero to two family parameters, zero to seven
  prior fields and one or two arguments rooted at distinct entries of a
  symbolic six-node head table (out-of-range edges map to `Other`). Success
  implies checked status, a permitted position, matching non-Prop sorts,
  an explicit uniform spine and the right origin slot for any other argument.
  The four cover goals exercise a shifted two-parameter success and negative,
  Prop and universe failures.

The probe and its Kani harness share the [direct field classifier](../src/export/recursive/field.rs).
The [experimental overlay](../scripts/nested-production.patch) reuses it too.
The release validator uses its own [formation](../src/export/inductive/formation.rs)
and [schema](../src/export/inductive/schema.rs) checks and
[declines nested recursors](../src/export/inductive.rs#L249).

The classifier has its own bounded proof. These proofs assume faithful
translation to the bounded representations. They do not cover decoding,
extracting heads and uses, instantiation, walking all constructors, the
full prior checker or positivity in general.
The [proof script](../scripts/check-proof.sh) runs the
[direct recursion checks](recursive.md) before the two nested harnesses.

## Replay the public cases

Set `ARCHIVE` to the path of the frozen `cb9adefe` public Arena archive
and [verify its checksum](performance.md#local-arena-replay) first. With
Python 3.10 or newer and the release build above, run:

```bash
python3 scripts/check-arena.py "$ARCHIVE" target/release/leanfish target/release/leanfish --counts > target/nested-replay.log
grep -E '/nested-(in-nonuniform|negative|in-prop-container|container-universe)\.ndjson' target/nested-replay.log
```

The [runner](../scripts/check-arena.py) takes two binaries. Passing the
same one twice gives a local baseline, not two independent checks. For a
comparison, build each revision separately with `cargo build --release --locked`
and supply the two executable paths in base, head order. Record both commit
IDs. Each tab-separated row gives the input, side, whole-stream verdict
and number of declarations checked before the first failing prefix or EOF.
An accepted inductive group counts its types, constructors and recursors.
Only accepted streams contribute to `completed` and `declarations`.

The filter selects the four controls discussed below, with a row for each
side. The runner groups rejections by category. To see the exact diagnostics,
extract one case and try both programs:

```bash
tar -xOf "$ARCHIVE" bad/bugs/nested-in-nonuniform.ndjson > target/nonuniform.ndjson
target/release/leanfish < target/nonuniform.ndjson
target/release/examples/nested < target/nonuniform.ndjson
```

Both exit 1, but `leanfish` rejects the eliminator or rule, while the probe
reports a nonuniform container parameter. The probe's reason is **not**
the production verdict.

## Historical integration results

These are comparisons on the same 493 public inputs (258 labeled good,
235 bad) using the [replay procedure](#replay-the-public-cases), not official
scores or current coverage. The archive excludes full Mathlib and nine other
large valid inputs. The old C-39 preflight checked that the patch added two
proof harnesses to its base. Both are now in the repository, so that check
doesn't apply to a new checkout. The original logs and comparisons with
superseded branches are described in Git at
`c22d4a486209bd0b7157b693f34084f2fd652832:docs/nested.md`.

### Nested probe integration

Base `61faa1a5388083e8221919538f86070d2e0d1b76` and C-39 head
`e2cd2b392c41af750ff6e0db5aedb5e8d71e022a` each accepted 172/258 good
inputs, rejected 157/235 bad inputs and declined 164. Local and independent
replays agreed. The local runs also matched on all 493 exit statuses, both
output streams and declaration counts. Each side checked 1,063 declarations
in completed streams. The 10,221 in declined prefixes and 760 in rejected
prefixes were **not** completed checks. There were no wrong or lost decisions,
execution errors or gains from the probe. Both separately declined full
Mathlib; no Mathlib prefix counts were reported.

Lean 4.38.0-rc1 rejected all four nested controls (`leanchecker --from-export`
on each extracted file). The production binaries agreed with each other:

- `bad/bugs/nested-in-nonuniform`: Lean rejected `Box`'s parameters or levels.
  Production returned `invalid: inductive eliminator or rule` before checking
  any declarations. The probe rejected the nonuniform parameter.
- `bad/bugs/nested-negative`: Lean found a negative domain in auxiliary `Fn`.
  Production declined at `Bad` after five declarations (`False`, `Fn`).
  The probe declined at the constructor bound on the earlier empty group.
- `bad/bugs/nested-in-prop-container`: Lean reported a mutual universe mismatch.
  Production declined at `T` after eight declarations (`Nonempty`, `False`,
  `True`). The probe couldn't resolve the `Sort u` parameter.
- `bad/other/nested-container-universe`: Lean also reported a mutual universe
  mismatch. Production declined at `T` after three declarations (`Lift`);
  the probe rejected the container universe.

All three production declines were `unsupported: nested inductive recursors`
(exit 2). None of the prefixes proved that nesting was valid.

Two local `bash scripts/check-proof.sh` attempts reached the 120-second
limit at `two_field_projection` and `kernel::recursor_key`, respectively.
Split runs covered all 62 harnesses and 171/171 cover goals, including 7/7
nested goals. This was **not** an uninterrupted proof run.

A later comparison of `980cb04a4576aa904062e6c39812ba81452cebc6` with
the same C-39 head found 329/493 correct decisions and 164 declines on
each side, no losses, wrong decisions or errors, and two separate Mathlib
declines. Declaration counts were unmeasured. This did not test a merge
with that later base.

### Earlier local comparisons

Two earlier pairs had byte-identical locked release binaries within each
pair. Neither included a separate Mathlib run:

- `eef75463ee4932f5950d07bb4b23786732f87c82` versus
  `761d0fb092eb5a91e2037ca7a505f78ccfdc9035`, the merge with
  `5997958144872e24e57e229d0e227706bc1a8b08`.
- `8de7d1f07ad463ab84623f0becc4e5fd3559a87f` versus
  `5642eaf5a0e3b54a8d64154f4c3938fff91aa5ec`, the merge with
  `1cbcd307f315efd145adb2a861365594118e8b15`.

Each side accepted 64/258 good inputs (185 declarations), rejected 69/235
bad inputs and declined 360. Declined prefixes accounted for another 2,397
declarations and rejected prefixes for 49. All 493 outcomes and counts
matched within each pair, with no wrong decisions, losses, execution errors
or completed-input gains. On both merges `bash scripts/test-kani-setup.sh`
passed the concurrency test and all 43 harnesses (124/124 cover goals).

On the `8de7d1f0` pair, the 69 rejections split into 41 invalid and 28
malformed. Production declined all four nested cases despite Lean rejecting
them. The old tip `1cbcd307f315` had been measured against
`b24bf52a696dbd86dfe3b38478e1cf341b96f68b`, before generalized structure
support. Comparing that tip with the merge showed 12 restored decisions.
All had previously declined with `unsupported: structure shape`.
These came from the baseline's structure support, not the nested probe:

- Accepted under `renovation`: `055_PPair`, `057_PNoProj`, `072_NEPair`,
  `116_levelImaxLeMax`, `125_levelBasPairLe`, `134_UnitFieldNoEta`, `139_CtorNoEtaT`.
- Accepted under `tutorial`: `038_twoBool`, `040_prodType`, `059_typeWithTypeField`,
  `060_typeWithTypeFieldPoly`.
- Rejected `renovation/074_ENoProj` with `invalid: structure eta requires projections`.

### Early export controls

The local comparison of `dfda29fef86cda9d0dbb0bf8c4755e3fc09623de` with
`325a3f530d2f0352ec93ce37abc2e942bebf1087` also produced byte-identical
release binaries. Both accepted 33/258 good inputs (40 declarations),
rejected 44/235 bad inputs (21 invalid, 23 malformed) and declined 416.
All 493 outcomes and counts matched with no wrong decisions, losses or
execution errors. Of 303 checked declarations, 248 were in declined streams
and 15 in rejected streams. Full Mathlib was not tested.

For these controls, extract the corresponding archive members as above and
use the matching [Lean export version](export31.md) for comparison:

- Lean rejected `bad` in `bugs/pi-closure-context` and `lower` in
  `bugs/closure-level-subst`. Both releases checked the 3.1 prefixes through
  `FalseTy` but declined at `ie:3` with `unsupported: 3.1.0 constant`.
- Lean and both releases accepted `tutorial/044_natDef`, `tutorial/029_defEqLambda`
  and `perf/level-max-imax`. Lean and the merge rejected changing the first
  `imax` to `max` in the latter with a definition type mismatch.
- Lean rejected a negative occurrence in `tutorial/116_reflOccLeft` and an
  invalid occurrence in `tutorial/117_reflOccInIndex`. Both releases stopped
  earlier with `malformed: inconsistent recursor parameters`.
- Lean reported an application type mismatch at `f y` in
  `bugs/open-term-cache-context`. Both releases returned `invalid: product type mismatch`.
