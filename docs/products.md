# Shared dependent inference (LEAN-60)

When the [format profile](export31.md) permits it, `check_declaration` restarts
both walks after `Unsupported` from the compact checker. Both theorem and
definition checking use `kernel::product::Checker`. Checked inductive groups
use its `ensure_sort` before atomic publication, in addition to the separate
formation, positivity and eliminator checks. `push_type` extends the same
context for clients checking telescopes.
`arrow_binder_then_quantified_argument` exercises a `P → P` binder followed
by an ignored quantified argument: the argument still has to be a proposition,
not a product ending in a proof. The retry in `src/kernel/product.rs` starts
with an empty context and fresh level scope. A product type cannot fit a
single `BinderType::Var` or `Sort`. Instead, intern syntax with normalized
sort IDs per declaration. Equal IDs mean identical syntax modulo binder
names, binder info and level normalization. They **never** cache typing:
infer both uses of an open expression in their own contexts.
`lower` reads the existing arena. For each constant, resolve the canonical
name and check arity and caller scope. Intern the entire vector of normalized
level IDs, not raw wire IDs. Infer by lowering the verified signature under
that simultaneous substitution. `Scope::restore` reinstates the caller's
bindings and level memo; all instances share the normal form interner.
Within a check, reuse lowered syntax by arena index and substitution: the
caller or a signature name (fixing the parameter order) paired with its
interned level vector. Clear that cache with pending projections before the
next check. Each initial lowering step (including a cache hit) reserves one
inference step for that root. Each use consumes a reservation or charges the
remaining budget, including each binder in an iterative product walk. Unused
reservations expire at the next root. Instantiating verified signatures and
bodies, universe arguments, rewrites and reductions never draw on or create
these reservations.

* Infer `Sort u : Sort (succ u)`. Look up `#i` in the prefix before its
  binder, lifting the stored type by `i + 1` when using it here.
* For `∀ x : A, B`, require `A : Sort u` before extending by **A**, not
  by `Sort u`. Require `B : Sort v` in that extended context. Lower and
  form consecutive products iteratively, charging each binder but reserving
  recursive depth for domains and the final body. `Scope::product_sort`
  folds `imax` from the last domain back to the first. Restore the original
  context length on both success and failure.
  For a lambda with the same domain, infer the body type in that context
  and build the corresponding product. No proposition shortcut skips a
  domain, even when `v = 0`.
* For `f a`, expose a product type of `f` and require conversion of the
  inferred argument type and domain. Substitute **a**, not its type, in
  the codomain. At cutoff `d`, keep smaller indices, replace `#d` by
  `a` lifted by `d`, and lower larger indices by one. Lifting shifts only
  indices at or above the cutoff. Only a binder body increases the cutoff.
* For an ordinary `let`, form the annotation and check the value even if
  unused. Substitute that value capture-free in the body before inference.
  A let binds only in its body, not its annotation or value. `nondep: true`
  is unsupported. [Projections](projections.md) use the same substitution
  on the checked constructor telescope.
* Form the declared type once. Require a sort, specifically `Prop` for a
  theorem. Compare the entire inferred type of the value with the same
  lowered declaration. Complete pending projections only on success.
  The conservative `whnf`/`defeq` interface here handles identical interned
  nodes, products, let substitution, bare checked definitions instantiated
  in the caller's universe scope, and applied checked definitions of the
  form `fun (X : Sort u) => X`. Types built solely from normalized sorts,
  variables and products are rigid: none of these reductions can change
  them, so distinct interned IDs suffice to reject a mismatch without a
  second traversal. This is not general conversion. Unresolved
  applications, projections or constants decline rather than being assumed
  equal. The shared conversion workstream owns broader reduction, eta and
  proof irrelevance. Depth 128 and 100,000 work units bound each checker's
  recursive traversals and universe arguments; normalization has a separate budget.

## Proof boundary

`scripts/check-proof.sh` runs these Kani harnesses on the production steps:

* `scoped_lookup`: every index in every prefix of eight arbitrary IDs,
  including overflow, yields precisely the selected ID and required lift
  or an error.
* `formation`: only a sort permits appending the original domain to a
  one-entry context. Arbitrary domain and body types must both be sorts; using a
  numeric `imax` callback yields zero exactly for a zero body. The shared
  LEAN-14 `level::product_universes` checks the fold up to four domains over
  three numeric levels. Actual sort IDs are **not** numbers to maximize:
  production uses the guarded level join, not the proof callback.
* `application`: arbitrary inputs select the codomain and substitution of
  the supplied term exactly for a product whose comparison callback succeeds.
  The callback models identical IDs or a successful conversion.
* `binder_cutoffs` checks child selection, binder depth and reconstruction
  for arbitrary children and all reachable cutoffs. `variable_edits` checks
  the index laws, overflow and replacement callback arguments for arbitrary
  machine indices.
* `let_and_projection_cutoffs` checks all three let operands and the
  projection receiver. `projection_selection` checks family, head, arity
  and field bounds, assuming verified descriptor and rigid receiver judgments.

These are local implications, not an induction over the recursive walks.
They assume correct subjudgments, interning, scoped sort IDs, callback
implementations and context construction. They do not verify the whole
normalizer, recursion, parser, dispatch, final comparison or executable.

## Verification and integration

LEAN-60 AC-1: Check universes, constants, dependent application and binder
scope across products, lambdas, lets and verified projections; reject invalid
arguments, unverified bodies, forward references and forged fields.
`projection_receiver_head` compares direct and abbreviated `Parcel Prop`,
a different verified family and an unresolved applied alias.
Test: `cargo test --locked --workspace && bash scripts/check-release.sh target/release/leanfish`

LEAN-60 AC-2: `paired_binders_match_separate_walks` compares the compact
decisions with shared checking on 4,096 generated type/value pairs in each
declaration mode. `shared_product_signature_is_formed_once` checks both dense
DAGs and balanced trees shared between a declared binder and a lambda in both
modes. The valid and incorrect bodies cost `4 * leaves + 14` and
`4 * leaves + 8` units respectively on the balanced trees. At 24,996 leaves
both decisions fit; at 24,998 only the rejection fits; at 25,000 both decline.
`shared_signature_uses_each_universe_instance` distinguishes
two instantiations of the same signature. `wide_enumeration_telescopes`
accepts 124, 125 and 128 constructors and rejects a forged last branch at
each width. `wide_product_rechecks_open_domains_and_restores_the_prefix`
checks a late ill-typed binder and context cleanup.
`dependent_projection_under_binders` uses an earlier definition,
a projected proposition and a let in both declaration kinds. The pinned
release differential includes `recover`, `transportProof`, `recoverAlias`
and five mutations. It also compares `recoverAbbrev` through its accessor
and with the projection directly under the alias-typed binder, plus a bad
field. With general structure dependencies, `--structures`
additionally checks `instHAdd`, `chooseRight` on a newly constructed renamed
pair and forged companions (including changing just the return field type). Set
`MATHLIB_PREFIX` to the private 512-record prefix to test through record 244.
`--combined` also requires the projection equation after conversion integration.
Test: `bash scripts/check-inference.sh` and, on the integrated release, `bash scripts/check-inference.sh --combined`

### LEAN-60 AC-3: local review replay

R-1191, before publication: `eef75463ee49` and the corrected release match
on all 32 shared-signature controls. `83e11784` lost both decisions at
20,000 and 24,996 balanced leaves in each mode. All 493 `cb9adefe` verdicts
match `83e11784` (147 correct, 346 declines). Pinned `leanchecker-paranoid`
accepted all 14 gains over `eef75463ee49` listed below. In 12 paired rounds
against that base all five local controls matched; peak RSS in KiB was
8,436 → 8,456 (`projections`) and 8,632 → 8,648 (`shared`). Retired
instruction counters and full Mathlib were unavailable locally.

R-1159, before publication: both new CLI regressions pass with `eef75463ee49`
and the corrected release, but `ae7a8704` declines the 125-constructor and
larger shared-signature positives. The corrected release matches `ae7a8704`
on all 493 `cb9adefe` cases, retaining the 14 gains listed below. In 12 paired
rounds against `eef75463ee49`, all five local controls matched; maximum RSS
in KiB was 8,452 → 8,472 (`projections`) and 8,648 → 8,664 (`shared`). Retired
instruction counters were unavailable. This is not a published-head replay.

Locked release, `eef75463ee49` versus the R-1104 checkout, before publication:
`cb9adefe` valid accepts 64 → 78 of 258, invalid rejections 69 → 69 of 235
(41 invalid, 28 malformed), declines 360 → 346. No losses, wrong answers or
errors. Pinned `leanchecker` accepted all 14 gains: `names-same-spelling`,
`identical-nesting`, `056_pPairFst`, `067_pBoxGet`, `030_peano1`, `033_letType`,
`034_letTypeDep`, `035_letRed`, `064_twoBoolRec`, `066_prodRec`, `068_punitRec`,
`069_eqRec`, `070_nRec` and `084_Prod.snd`. On the supplied 6,678-record Mathlib
prefix the first decline moved from projection 197 (13 signatures, four groups)
to structure formation at 324 (20 signatures, five groups). Stopping at 197
still declines; the genuine prefix through 244 checks and its mutation fails.

The existing canonical binder reader now builds `Pi`/`Lam` without two
temporary `Field` values. Singleton declaration groups compare canonical names
without allocating a set. Boxing the enumeration descriptor costs one allocation
per enumeration recursor but restores the x86-64 signature size from 80 to the
base's 72 bytes. `bench/run.py --samples 12` (local corpus v1, all five controls
matched) measured peak KiB 8,456 → 8,508 on `projections` and 8,632 → 8,700 on
`shared`. Single Callgrind instruction-reference counts on those completed
streams were 210,329,794 → 198,461,106 and 210,677,168 → 198,135,414 respectively.
These are **not** retired hardware instructions; local counters were unavailable.

Test: `python3 scripts/check-arena.py "$archive" "$base" "$head"` and
`python3 -B bench/run.py "$base" --head "$head" --samples 12`. Require fresh
published-pair VF-9 and VF-8 reports with all controls, retired instruction
medians and peak memory. Neither previous failure is cleared by local diagnostics.
Also require VF-6 (binder arithmetic only), full proofs, pinned differentials,
493-case and full Mathlib replay, CI and independent review on that revision.

### Original scoped product regressions (LEAN-22)

AC-1: Accept nested and dependent products; reject escaped variables,
non-sort components, wrong arguments, wrong universes and forward references.
Test: `cargo test --locked --test cli products::`

AC-2: With Lean v4.38.0-rc1 (`lean`, `leanexport`, `leanchecker`) on `PATH`,
compare independent theorems, the definition `keepPredicate` and malformed
and ill-typed mutations via
`leanchecker --from-export` and release stdin. `proofConversion` is a valid
Lean input deliberately declined, not a checked result. The external tools
are test-only. Test: `cargo build --locked --release && bash scripts/check-products.sh && bash scripts/check-proof.sh`

`safe_product_definition` exercises the LEAN-14 dispatch boundary: the identity
on `Prop → Prop` checks as a definition, not as a theorem. Changing its result
to `Prop` is invalid; a forward value reference is malformed and partial
definitions still decline. Both walks share `Scope::product_sort`.

Local locked release replay against `f12a9b2ba103` on the 493 public cases:
`029_defEqLambda` now checks and `bad/bugs/open-term-cache-context` is
rejected, both matching Lean. No wrong or lost decisions or errors occurred.
Four other changes are **only** later declines: `106_proofIrrelevanceUnderBinder`
requires conversion and `030`–`032` reach unsupported expressions.

AC-3: Require independent
paired cb9adefe and full Mathlib replay on the integrated revision, no wrong
or lost decisions or errors, CI and review before claiming gains. The local
493-case script does not include Mathlib. Test: `python3 scripts/check-arena.py "$archive" "$base" "$head"` and Factory paired Mathlib replay
