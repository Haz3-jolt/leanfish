# Inductive groups: formation and elimination

`Inductive::check_structure` in `src/export/inductive.rs` borrows the decoder
and expression arena. It cannot install a declaration. All 3.2.0 groups next
go through `src/export/inductive/formation.rs` and `schema.rs`, then
`CheckedGroup::publish`. This includes [field-bearing structures](structures.md);
no shape-specific validator can bypass these steps.

- AC-1: Release stdin checks the group, including constructor types, motives,
  minors and computation rules. A failed last member leaves the prior table
  unchanged. Test: `bash scripts/check-structures.sh` (includes `structures::general_groups`)
- AC-2: Regenerate renamed, dependent, higher-order, indexed and mutual cases
  with pinned Lean; compare both checkers, including forged binders, result
  indices, recursive targets and rules. Test: `bash scripts/check-structures.sh && bash scripts/check-recursive-occurrence.sh`
- AC-3: Compare locked binaries independently of test labels; only complete
  correct decisions count. Test: `python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"`

## What is checked

Declaration names are nonanonymous and distinct within the group. Each `all`
lists the types in declaration order. Universe parameters are distinct and
nonanonymous; the types and constructors agree on their ordered list and
parameter count. A recursor may prepend a fresh universe parameter. Leading
`forallE` counts must match parameters plus indices (types), parameters plus
fields (constructors), or parameters, motives, minor premises, indices and
the major premise (recursors). A short prefix ending in an application, constant,
let or projection can require reduction; decline rather than rule that out.

Each listed constructor consumes one declaration with the specified owner
and local `cidx`; none may remain. Match `T.rec` by name, not array position.
Check one motive per group type and one minor per group constructor. Within a
recursor, match rule names and field counts exactly once against **its**
type's constructors and resolve each RHS. Empty rules are possible without
large elimination (see `Truce`). Nested groups can have auxiliary recursors
with rules referring outside the group; check references but decline that
shape before enforcing the ordinary recursor correspondence.

## Semantic boundary

1. Check each family type with `kernel::product::Checker` against prior
   declarations only. Require a common parameter telescope and result sort.
   Each family has its own index telescope. `Terms::telescope` retains
   both parameters and indices from the first family walk. `Checker::push_telescope`
   checks the domains in order, then `ensure_sort` checks the result in that
   context. Formation needs these type judgments, not the universe of the
   entire product. For a bare `Sort u` domain, validate and intern `u`
   without computing its successor. Product inference, field inference and
   checking a sort argument against an identity domain still need the successor.
   A temporary table contains only these family signatures, not constructors,
   recursors or bodies.
2. Split each constructor at the uniform prefix. Before exposing the family
   signatures, `Checker::push_telescope` checks both parameter domains as
   types under earlier parameters and compares their scoped terms. Within
   this walk, closed domains share successful [product judgments](products.md)
   keyed before reduction, including both operands of an application.
   Dependent domains are checked afresh at each binding depth. This
   admits normalized levels and checked sort aliases, but declines unresolved
   conversion. The same comparison applies to differing mutual prefixes.
   Check each field type under all earlier binders with `push_type`.
   For predicative declarations require
   `max(field, result) = result` on normalized levels. Using `imax` here would
   lose the constraint at zero. Impredicative declarations must live in Prop
   and cannot grant projections, eta or large elimination. The fieldless
   K exception below does not authorize large elimination in this case.
3. Scan every occurrence of every group name. Recursive fields must expose
   `Π ys, F params indices`, including empty `ys`. At the codomain only,
   `Formation::recursive_target` also recognizes one saturated application
   of a previously checked definition `fun x₁ … xₙ => xᵢ`. Unfolding and
   substituting all arguments returns the original argument `i` unchanged:
   no binder remains to capture it. The selected argument must itself be
   family-headed. Other arguments must be free of the group or repeat the
   same selected arena node. This is not general nested inductive support.
   `push_type` still checks the unreduced field, including discarded arguments,
   and the minor and rule must copy that unreduced field except for the
   checked `optParam` layers below. Neither
   domains of `ys` nor index expressions may contain group names. The head
   has exactly the family universe parameters and its term parameters are
   the original variables in order. For a constructor result this establishes
   the checked parameter prefix. Lift the family's remaining index telescope
   over the fields, then check each index and substitute it into the remaining
   domains with the ordinary application rule. In particular,
   membership in a constructor list is not evidence of its result type.
4. Projections require one constructor and no indices. Eta additionally
   requires projections and a nonrecursive single family. K requires one
   family in Prop with a single fieldless constructor and matching recursor
   flag. Impredicative families require Prop, no projections and small
   elimination, but may still use K. See [closed singletons](singletons.md)
   and the indexed `SmallAt` differential in `scripts/check-indexed.sh`.
   For a possibly-zero sort, large elimination requires a single empty
   family, checked K or checked eta. A small recursor has no computation
   rules and returns Prop. For large elimination the motive sort is the
   first available root `u`, `u_1`, ... prepended to the family universes.
5. Match the generated telescope directly against arena nodes without
   allocating a second expression tree. The common prefix contains parameters,
   one motive per family and one minor per constructor in family/tag order.
   Each minor binds fields, then one hypothesis per recursive field in field
   order, and concludes at the constructor's result indices and constructed
   value. A function field receives a pointwise hypothesis. Finish with the
   owner's indices, major and motive application. For each rule, check the
   lambda prefix, fields, selected minor, exact recursive recursor, levels,
   shared arguments, indices and operand, including lambdas for function
   arguments. `relocated` maps source binder slots past inserted binders
   without shifting local variables. Rule order matters, unlike the physical
   storage order of constructors and recursors. Root `outParam` and
   `semiOutParam` parameter annotations are stripped for generated binders
   only after checking their identity definitions; an arbitrary identity
   definition does not authorize stripping.

   For constructor fields, `binderInfo` describes binder visibility, not a
   default. `optParam.{u} A d` is a type application. Formation scans and
   type-checks the original domain, including `d : A`, under all previous
   binders and retains it in the constructor signature and checking context.
   Only after constructor validation does `eliminator_field` peel saturated
   root `optParam` applications for the minor and computation rule. Each
   layer needs one universe argument and the previously checked definition
   `Π (A : Sort u), A → Sort u` with body `fun A _ => A`. Two beta steps
   return the original `A` without any surviving binder. Other heads are
   not peeled; a same-named noncanonical definition is unsupported. Neither
   field count nor the relocation of later dependent domains changes.
6. Preflight all names before extending the shared map. Family and recursor
   signatures carry matching `InductiveInfo`, including constructor names,
   field counts and checked RHS IDs. [Shared conversion](conversion.md)
   uses these IDs for computation after checking the applied telescope.
   Neither the legacy adapter nor the family signature alone licenses iota.

Nested auxiliaries (including the isolated LEAN-41/44 work), noncanonical
telescopes requiring conversion, and excess work are not generalized here.
The schema expansion budget is two million steps per group, in addition to
the [product](products.md) and level limits. A sparse bitmap lets the flat
telescope and application-spine walks read each input expression once per
group without charging expansion. Every repeated visit costs a step, even
for shared tails. The bitmap never supplies a verdict: every walk checks
its own positions and every rule checks its own lambda telescope and body.
Occurrence scans and structural copies still charge every visit.
A prefix comparison can match a shallow node or an application and its
two immediate nodes at the same position in constant time. This includes
fresh sort records with the same level ID, variables and universe-free constants;
distinct constants with universe arguments require the budgeted traversal.
Each recursor caches successful fallback comparisons by prefix position
and expression ID. Reuse never crosses positions or recursors.
Other generated domains are compared after
relocation, including the structure of sort levels and constant universe
arguments, not their table IDs. For lets, only the body adds a local binder.
A projection copy must retain the owner and field and relocate its receiver.
Distinct let or projection IDs take the full comparison path, even in a shallow
prefix. Only successful reconstruction of all eliminators discharges the
matched target IDs. Matching is syntactic, not a
complete decision procedure for conversion. The checker does not certify
arbitrary equivalent exports or check Lean's consistency.

`Combined.lean` includes a two-field `Duo`, a dependent bundle over a list,
indexed higher-order `Route`, mutually recursive `Stem`/`Twigs` and mutually
indexed `Walk`/`Passage` with different index counts. The projection theorem
`selection` is a separate integration fixture: `choose` type-checks, but its
projection equation still requires conversion. The declaration-only
differential does not claim that theorem.

`scripts/check-structures.sh` also runs `check-inductive-boundaries.py` on
pinned exports. It checks duplicated `Mixer` and `Parcel` records, changed
universes, nested sort identities, function fields and wide and dependent
parameters at 127, 128 and 256 binders, and an 800-constructor enumeration
with shared, separately encoded, alternating and fully fresh copies of
minor domains (including both operands). Both checkers reject a substituted
last rule, a misplaced minor, a wrong final rule body and a fresh final
minor with the wrong constructor. `large_enumeration_rollback` checks that
none of these forged groups publishes any declaration. `wide_enumeration_telescopes`
also applies recursors with up to 180 constructors under `p : Prop, h : p`,
using a motive returning `p` and checking even the last unselected minor.
`flat_enumeration_lambdas` wraps `pickOn` in 100 or 128 extra binders and
checks a mutation of the second minor. `Certificate`
exercises a checked constant alias for Prop. The pinned differential checks
a forged last rule argument at 15,000 parameters and at 800 fields of a
128-universe alias. `Annotated25000` tests a shared checked `outParam Type`
on the release path, a forged rule and a final constructor annotation with
`Type → Type` instead of `Type`. `FreshAnnotated25000` repeats these checks
with separately encoded constants, universe arguments and sorts.
`UnusedAnnotated14286` and `DistinctAnnotated14286` vary an unused level
and the actual sort respectively at every binder. The pinned differential
checks acceptance, a forged final rule and a well-typed but unequal final
constructor domain. The unused-level case also changes the required level
and supplies an unbound or missing unused argument. `WideAnnotated4096`
repeats those checks with 128 universe arguments, varying unused slots at
every binder. `WideAnnotated31250` extends that combination to 31,250
binders on the release and rollback paths. `AnnotatedMax96x5600`,
`AnnotatedMax96x6200` and `AnnotatedMax22x26000` instead pass the increasing
level of each binder in every slot of a checked identity over a maximum.
Release and rollback tests also change the final constructor domain, raise
a single operand, forge the rule, and supply an unbound or missing argument.
Pinned CI repeats each width at 128 binders. For the slower full-size pinned
valid and forged pairs, use `--annotation-pairs` instead of `--extreme` in
the Python invocation below (no shell loop needed). `Maximum96` checks five shared
domains and a result at `Type` over the maximum of 96 parameters, then
forges the computation rule. `DistinctMaximum96` checks 800 domains with
increasing constant lower bounds on that maximum, a forged rule and a
changed final constructor domain. `Distinct100000` and `DistinctAnnotated100000`
extend the increasing sorts to 100,000 binders on the release path, with
and without the checked identity.
Release-only cases extend the telescope to 50,000, 100,000, 225,000 and
250,000 parameters with shared sort records. `Separate4096` (pinned) and
`WideSeparate225000` (release only) use independent sort records for the
recursor and rule prefixes, then change each final prefix domain separately
and also test a forged rule body. `Fresh50000` encodes family
and constructor sorts independently and also changes the last constructor
domain in a separate negative control.
`Repeated` shares level IDs; `FreshLevels` encodes `max(0, 0)` separately
for each field; `DistinctLevels` varies unused arguments. Both 800-instance
cases also change the relevant universe argument of field 800. `DistinctLevels`
also tests an unbound or missing unused argument. `SharedBody950` and
`SharedBody1000` use 4,000 distinct one-parameter definitions sharing a
body with 950 or 1,000 nested `max` nodes. `SharedBodyPrefixes2800` and
`SharedBodyPrefixes2900` give each alias a different successive prefix of
one `max` chain, with declared type `Sort (succ u)`. Each checks a forged rule,
a raised field level, scope and arity. `Successors180` repeats
these controls on 4,000 fields with 128 arguments and a declared sort
180 successors above its sole referenced parameter. `Successors160` lowers
that depth to 160; `SuccessorsShared` keeps 180 but shares all arguments.
`SuccessorsRelevant` varies the referenced slot from 0 to 3,999, and
`SuccessorsBoth` also varies unused slots. Repeat the four depth-180 cases
with `max` and `imax` over slots 63 and 127 (zero-based), both directly
and as function domains. Each case checks a forged final rule argument,
a field exceeding the family universe, an unbound unused argument and
incorrect arity against pinned Lean and on the rollback path.
`SuccessorsMax20Slots` and `SuccessorsMax22Slots` vary all operands of a
maximum under 170 successors across 4,000 fields, then raise just one
operand in the out-of-bounds case. `SuccessorsApplied` cases instead apply
a unary type function in each of 2,000 fields. Its product signature returns
a sort 380 successors above a varying parameter, with 1, 64 or 128 supplied
arguments; a 128-argument control uses 360 successors. All six cases repeat
the final-rule, level, scope and arity checks (the one-argument scope fault
necessarily changes a referenced slot).
`AliasMaximum5` and
`AliasMaximum800` combine those checks with a sort alias whose nested
`imax` uses a shared maximum of 96 parameters. `DistinctAliasMaximum4`
and `DistinctAliasMaximum5` instead pass successive prefix maxima of 96
down to 93 or 92 parameters beneath `imax (_, 0)`. The pinned differential
checks the valid group, a forged final rule argument, a changed relevant
level, an unbound argument and a missing argument at each width. The distinct
cases put the unbound argument in the discarded slot. `EqualAliasMaximum`
and `SuccessorAliasMaximum` instead nest five live `imax` joins with the
96-parameter maximum on the left and either that maximum or its successor
as the innermost right operand. `RepeatedAliasMaximum` raises the equal
case to 425 joins. `DisjointAliasMaximum48` and `DisjointAliasMaximum54`
use `max (max u v) (imax u v)` with disjoint maxima of 48 or 54 parameters
each, declaring the sort via `succ (max u v)`. Each checks a single alias
field, including raising its universe beyond the family bound. The `Pi` variants also test
the alias as the domain of a function returning `Prop`. `large_structure_rollback`
checks that none of these forgeries or the mistyped dependent index in
`DepIndex` publishes a group or alters prior declarations.

The earlier local pinned Lean checks at two extreme boundaries are inconclusive:
`leanchecker` was killed on the valid 31,250×128 case and exceeded 90 seconds
on both shared 225,000-parameter inputs. No Lean verdict is claimed for the
additional extreme inputs. To replay separately on a larger VM, run
the following from the repository root. Expect exit 0 for each valid input
and exit 1 with `Invalid recursor` for each forgery. A timeout or signal
does not count as a verdict.

```bash
set -eu
test "$(lean --githash)" = 4b0b4e960f459d46bcc702df65fcda065cba602f
cargo build --locked --release --bin leanfish
mkdir -p target
directory=$(mktemp -d target/extreme.XXXXXXXX)
cp tests/fixtures/nbox.ndjson "$directory/NBox.ndjson"
python3 scripts/check-inductive-boundaries.py "$directory" "${CARGO_TARGET_DIR:-target}/release/leanfish" --extreme
for stream in "$directory"/Wide*-{valid,forged}.ndjson; do
    status=0
    /usr/bin/time -f '%e seconds, %M KiB' "$(lean --print-prefix)/bin/leanchecker" --from-export "$stream" || status=$?
    echo "$stream: exit $status"
done
```

`bash scripts/check-indexed.sh` compares `TraceAt` constructor domains
using a checked alias, `Sort (max u u)`, an unequal successor and a loose
variable. The equivalent level is rejected in generated recursor and rule
annotations. Both an alias chain and beta-equivalent constructor parameter
domains pass through shared conversion.

Kani checks `motive_universes` for two family levels and three possible fresh
names, `schema::binder_relocation` for up to four source slots, eight local
binders and destination depth 32, and `formation::elimination_permissions`
for arbitrary counts and Boolean premises. The last assumes independently
validated K, eta, positivity of the sort and impredicativity. For closed
singletons, `formation::singleton_elimination` also checks the joint flag
conditions for each of the three sort classes. `formation::saturated_selector`
checks the production selector against the explicit argument positions for
zero to three lambdas and supplied arguments, an arbitrary final variable index
or a sort. It covers both binary selections and under- and over-application.
It assumes a checked definition and does not prove unfolding, field typing or
the occurrence scan. `prefix_application` checks
the shallow comparison on two separately encoded variable/constant
applications with arbitrary indices and names and an optional spurious
universe argument on the second constant, as well as two separately encoded
`Sort 0` leaves and a sort/variable mismatch. It also checks that a shared
let matches but distinct copies require traversal both as domains and as
application arguments. The two-field [structure
harnesses](structures.md) exercise production telescope splitting, scoped
lookup, field universe admission, slot relocation, minor selection and
rule application on bounded inputs. These proofs
do not establish arbitrary telescope formation, positivity scanning, complete
schema matching or publication. Legacy standalone schema harnesses are not
proofs of the new general cases.

`bash scripts/check-proof.sh` includes `counts_leading_products` in
`src/export/inductive/arity.rs`. Kani checks the production walk's count and
terminal node against a bottom-up specification for every starting node of
a six-node table with absent or strictly backward body links. Both cover
goals (zero and five products) passed. This assumes the decoder's acyclic
arena and correct selection of Pi bodies. It does not prove those assumptions,
the grouping checks, unbounded traversal, or soundness of inductive types.

## Lean differential

For LEAN-88, use Lean `4b0b4e96` and release binaries built on merged #77
(`5f3533e4`, same tree as `5cbc6db5`), replacing its temporary optional-field decline with the
checked implementation in `src/export/inductive/formation.rs` for the
candidate. The earlier `edc9e216` alone stops at positive Nat recursion
before `Lean.SourceInfo`.

- AC-1: Check `Origin`, dependent defaults in `Fallback`, stacked annotations
  in `Layered`, a changed binder and default, malformed types, defaults,
  levels, minor and rule domains, and renamed or forged wrappers. The paired
  replay below also checks the original Mathlib prefix with pinned Lean.
  Test: `bash scripts/check-structures.sh && bash scripts/check-optional-fields.sh "$BASE" "$CANDIDATE" "$MATHLIB" "$ARCHIVE"`
- AC-2: `formation::optional_field_annotation` checks the production recognizer
  and field selection on one and two layers with symbolic names, indices,
  optional universe argument, result sort and definition body. It checks
  that partial or unrelated applications are preserved and unauthenticated
  annotations decline. It assumes an acyclic decoded arena, correct name
  lookup and prior definition and constructor checking. It does not prove
  general substitution, arbitrary nesting or the type checker.
  Test: `bash scripts/check-proof.sh`
- AC-3: On the frozen Mathlib stream the accepted prefix advances from
  9,465 to 9,823 lines (347 to 362 declarations); the next decline moves
  from `Lean.SourceInfo.synthetic.canonical` to nested recursors for
  `Lean.Syntax`. Both full runs exit 2. On `cb9adefe`, 339/493 decisions
  stay correct (178 accepted, 132 invalid, 29 malformed). Of 154 declines,
  one good and one bad move to nested recursors; no losses, wrong answers
  or errors. These are local comparisons, not official Arena scores.
  Test: `bash scripts/check-optional-fields.sh "$BASE" "$CANDIDATE" "$MATHLIB" "$ARCHIVE"`

For recursive selectors, `tests/cli/recursive.rs` builds direct and pointwise
variants of `Branch`, each with a one-operand forged recursive call. The
pointwise variants discard either the same family application or the parameter.
The differential also checks a discarded argument of the wrong universe.

- LEAN-76 AC-1: Check original field typing, positivity, generated calls,
  trailing records, pinned Lean agreement and the bounded selector proof.
  Test: `cargo build --release --locked && bash scripts/check-conversion.sh && bash scripts/check-proof.sh`
- LEAN-76 AC-2: Compare the 493 streams against `61faa1a5`. Require three
  `good: unsupported: nested recursive occurrence -> accepted` transitions
  in aggregate. The independent paired run must confirm that only tutorials
  055, 118 and 119 changed. Full Mathlib is replayed separately by the operator.
  Aggregate test: `set -o pipefail; python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD" | grep -Ex '  3 good: unsupported: nested recursive occurrence -> accepted'`

Use the [identity fixture's pinned Lean toolchain](../tests/fixtures/README.md)
with `lean` and `leanexport` on PATH. The checked-in NDJSON is unmodified
exporter output. The negative file intentionally fails: two raw declarations
use Lean's `addDecl`; the last is a source-level negative occurrence.

```bash
set -eu
mkdir -p target
lean -R tests/fixtures -o target/Inductives.olean tests/fixtures/Inductives.lean
LEAN_PATH=target leanexport Inductives -- Hollow Sprout Truce > target/inductives.ndjson
cmp tests/fixtures/inductives.ndjson target/inductives.ndjson
if lean tests/fixtures/BadInductives.lean >target/inductive-errors 2>&1; then exit 1; fi
for msg in 'duplicate universe level parameter' 'incorrect number of parameters' 'non positive occurrence'; do
  grep -F 'error: (kernel)' target/inductive-errors | grep -F "$msg"
done
cargo build --release --locked
LEANFISH_TEST_BIN="${CARGO_TARGET_DIR:-target}/release/leanfish" cargo test --locked --test cli inductives
```

Lean accepts empty `Hollow`, polymorphic recursive `Sprout` and propositional
`Truce`. It rejects the three variants for the indicated reasons. Lean does
not export failed declarations. The Rust tests synthesize their counterparts,
not Lean verdicts for arbitrary edited JSON. In particular, changing `grow`'s
field from `Sprout α` to `Sprout α → Sprout α` preserves the outer binder
count. Even lying about `isRec` cannot make this pass the checker. The
structural pass alone does **not** detect the negative occurrence.

## Pinned merge replay (LEAN-59, R-1007)

Locked release from `b24bf52a696dbd86dfe3b38478e1cf341b96f68b` compared
with its merge into `f4b90f798f4648ecbe7247386682c457d2c321b3`. Binary
SHA256 respectively `acde52422bca5d5eed54cb5584f42db79cf911b9fb41cf1b9858112ae83c001b`
and `8ab4064bb67d376b0d6b3526efca3c25f4196a20b0da19392e8042de4b9c8680`.
Local `scripts/check-arena.py` replay on `cb9adefe`:

| Frozen 493 | Pinned base | Merge |
|---|---:|---:|
| Valid accepted / declined | 53 / 205 | 100 / 158 |
| Invalid rejected / declined | 68 / 167 | 100 / 135 |
| Wrong acceptances / wrong rejections / process errors | 0 / 0 / 0 | 0 / 0 / 0 |
| Parsed records / published signatures / groups | 39594 / 1995 / 558 | 48651 / 3215 / 930 |
| First blocker inductive / projection / definition / theorem | 250 / 3 / 78 / 8 | 22 / 106 / 113 / 18 |

No decisions lost against either parent. The first parent's verdicts are
unchanged. Among 293 remaining declines, `structures::frozen_progress`
reports 170 later stops, 123 unchanged and none earlier vs the pinned base.
The 79 new decisions relative to that base are:

- `good/other`: proof-param-ok.
- `good/renovation`: 002, 004, 006, 011, 019, 024, 028, 030, 033–035,
  037–039, 042, 055, 057, 063, 068, 072, 076, 085, 088, 096, 116, 125, 134, 139.
- `good/tutorial`: 038–041, 058–060, 064–071, 074, 120, 122.
- `bad/bugs`: inductive-universe-offset, large-elim-param, nat-rec-k-lie,
  nested-in-nonuniform, rec-k-lie.
- `bad/other`: mutual-index-member.
- `bad/renovation`: 003, 005, 007, 009, 010, 012, 018, 025–027, 029,
  031, 032, 047–052, 059–061, 074, 075, 090, 122.

Only the 53 common valid accepts were measured, alternating binary order
per file. Cachegrind 3.22.0, one run per arm including startup, summed
25,978,088 → 26,669,875 simulated instruction references (+2.66%). Native
GNU time `%M`, three runs per arm: median of per-file medians 2664 → 2676
KiB, maximum of medians 3496 → 3480 KiB. These are not hardware counters
or evidence of a speedup. Full Mathlib, independent operator measurements,
CI and review on the new merge are separate gates.

## Local VM comparison (LEAN-59, R-952)

Locked release from `26a35317856e6a6635420729cc6333c6354a6dc6` versus
the unstaged candidate on that tree. Binary SHA256 respectively
`7255c7e3fd1c5b1f06abb974295ba88c7ee0b961aad9cd8cd9be787904489834`
and `e3009071daed0ecf5b21b3037ca45377473e9df5b19e95ff483ea3c57d2b7df8`.
This is not an independent replay of a published head. The same `cb9adefe`
archive identified below was used for both, via `scripts/check-arena.py`.

| Frozen 493 | Base | Candidate |
|---|---:|---:|
| Valid accepted / declined | 43 / 215 | 100 / 158 |
| Invalid rejected / declined | 57 / 178 | 100 / 135 |
| Wrong acceptances / wrong rejections / process errors | 0 / 0 / 0 | 0 / 0 / 0 |
| Parsed records / published signatures | 36541 / 1677 | 48651 / 3215 |
| First blocker inductive / projection / definition / theorem | 290 / 3 / 63 / 6 | 22 / 106 / 113 / 18 |

No losses. On the 293 remaining declines, `structures::frozen_progress`
reports 188 later stops, 105 unchanged record positions and none earlier.
The 22 group stops are 16 nested, three parameter conversions, one product
conversion, one result requiring reduction and one mixed mutual universe.
Full decisions gained (numeric prefixes identify unique cases in each folder):

- `good/other`: format-version-escaped, proof-param-ok.
- `good/renovation`: 001, 002, 004, 006, 011, 019, 021, 022, 024, 028,
  030, 033–039, 042, 044, 055, 057, 063, 068, 072, 076, 077, 080, 083,
  085, 088, 096, 116, 125, 134, 139.
- `good/tutorial`: 038–042, 058–060, 064–071, 074, 120, 122.
- `bad/bugs`: inductive-universe-offset, large-elim-param, level-imax-normalization,
  nat-rec-k-lie, nested-in-nonuniform, rec-k-lie, unit-rec-rule.
- `bad/other`: mutual-index-member.
- `bad/renovation`: 003, 005, 007–010, 012, 018, 023, 025–027, 029, 031,
  032, 045–054, 059–061, 074, 075, 090, 122.
- `bad/tutorial`: 130–132.

Only the same 43 fully accepted files on both sides were measured, alternating
binary order per path. One Cachegrind 3.22.0 run each: total user-mode `Ir`
21,791,564 → 22,283,638 (+2.26%, includes startup, **not** hardware counters).
Separate native GNU time `%M`, three runs per side per file: maximum of
per-file medians 3468 → 3392 KiB, median 2636 KiB on both. These small runs
do not demonstrate a memory improvement. `perf_event_paranoid=4` prevents
local hardware counting. On the supplied **512-record prefix only**, the
first Mathlib stop advances from inductive 190 to projection 197. Full
Mathlib, independent exact-head measurements, CI and review remain external
gates; no full Mathlib or Arena result is claimed.

## Frozen replay (LEAN-11, R-59)

Local paired **unmodified** stdin runs: `a2d52e80` vs this worktree on that
base (Rust 1.100.0, locked release, 10 s limit per file). This is not a
measurement of the later universe or constants integration. Public `cb9adefe`
archive SHA256 `724fa9f521ab5dfe29cae682312253dbb7eb2a58fb99bf2445771cd2145e5d6a`.

| Public exports | Base | With structural checks |
|---|---:|---:|
| Valid accepted / declined | 0 / 258 | 0 / 258 |
| Invalid rejected / declined | 5 / 230 | 7 / 228 |
| Wrong answers / crashes / timeouts | 0 / 0 / 0 | 0 / 0 / 0 |

Only `047_inductBadNonSort2` and `049_inductTooFewParams` changed, both
from declaration decline to invalid telescope arity. The seven rejections
are four invalid and three malformed. First declines: 420 universe level,
57 expression, 6 declaration, 2 format, 1 product domain. No checked groups.

For the targeted replay use the release binary from each checkout. The
second invocation is a **test-only projection** to reach the group before
levels and forward constants are supported. It keeps name and expression
indices and Pi edges, not typing. Never count its results as Arena verdicts.

```bash
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
mkdir -p target/arena
tar -xzf "$archive" -C target/arena
bin="${CARGO_TARGET_DIR:-target}/release/leanfish"
for file in target/arena/{good/tutorial/{036_empty,062_emptyRec},bad/tutorial/{048_inductLevelParam,049_inductTooFewParams,054_indNeg}}.ndjson; do
  echo "$file"
  "$bin" < "$file" || echo "raw: $?"
  jq -c 'select(has("il")|not) | if has("sort") then .sort=0 elif has("const") then {ie,bvar:0} else . end' "$file" |
    "$bin" || echo "projected: $?"
done
```

On this base with the patch, raw `049` exits 1; the other four exit 2 on
levels. Projected `036` and `062` reach the semantics decline; `048` and
`049` fail level uniqueness and arity respectively. Projected `054` has a
placeholder recursor with zero motives and minors: its rejection is **not**
a positivity check. In a separate structural cross-check of all public good
groups, retaining canonical names and Pi spines, 1,925 reached the semantics
decline and 17 declined nested recursors. These are group occurrences, not
completed files.

**Independent draft measurements pending:** the public archive does not
include full Mathlib or the nine large valid inputs. Request paired raw
verdicts, first blockers and fully checked declaration counts from the
operator on the published revision; no Mathlib gain is claimed here.
`Empty` occurs at line 10 before its group at 18 and a later definition;
the operator reports `Zero.{u}` at line 12 before line 81 in Mathlib.
For additional fragments, the inductives owner must check scoped references, parameter
and index typing, constructor results, universes, recursive occurrences and
strict positivity, elimination restrictions, generated recursors and their
computation rules together. Only then publish the entire group atomically.
Neither metadata flags nor an earlier reference grant lookup permission.
