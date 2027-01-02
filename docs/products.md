# Shared dependent inference (LEAN-60)

Checked formation supplies two adapters for fully applied recursors. The
iterative walk can check a constant enumeration motive with variable
branches directly. It checks every branch, even if the constructor selects
a different one. A definition unpacking a single plain field can use the
same iterative walk for its minor and payload. Nested structure elimination
uses the shared checker to avoid unbounded recursion through the adapter.

For other applications the iterative walk calls the shared checker. It imports the local binder types in
order, sharing the caller’s universe scope and the remaining checker budget.
The checker validates every argument against the published recursor type.
Only a local type variable or a sort can return to the compact continuation.
A pending projection or let or a richer result type sends the whole
declaration through shared checking. A subsequent compact type mismatch is
decisive. It no longer retries the entire declaration.

Within one inference call, each lambda entry receives a fresh context ID.
Leaving the lambda restores the parent ID. Cache successful recursor judgments
by context ID, recursor name, universe arguments and ordered argument keys.
A lambda key includes both leaves. Constants include every level and other
subterms require the original arena ID. The cache dies with the universe scope.

When the [format profile](export31.md) permits it, `check_declaration` restarts
both walks after `Unsupported` from the compact checker. Both theorem and
definition checking use `kernel::product::Checker`. Inductive formation
uses `push_telescope`, `ensure_sort`, `push_type` and `check_indices` with
the same binder context. Positivity checks and eliminator reconstruction
must also succeed before atomic publication.
`arrow_binder_then_quantified_argument` exercises a `P → P` binder followed
by an ignored quantified argument: the argument still has to be a proposition,
not a product ending in a proof. The retry in `src/kernel/product.rs` starts
with an empty context and fresh level scope. A product type cannot fit a
single `BinderType::Var` or `Sort`. Instead, intern syntax with normalized
sort IDs per declaration. Equal IDs denote identical internal terms after
level normalization, erasure of binder names and info, and checked
simplifications such as sort identity application. Infer each use of an open
expression in its own context. Within a product telescope, reuse successful
domain judgments only when the checked term needs no enclosing binders.
A [positive natural literal](naturals.md) is a closed leaf. Its type is the
checked family constant with no universe arguments. Moving the literal under
a binder preserves its value and type.
Disable general domain reuse inside lets, where lookup can replace an open
variable by a closed value.
Key an application by both immediate operands. For a domain or operand,
use the normalized universe for a sort, the name and normalized universe
arguments for a constant, and the expression ID otherwise. Still charge
every binder and check the terminal body. For closed constants, one checker caches
the term and instantiated type by name and interned
vector of normalized universe arguments after successful inference. Each
constant inference costs a visit, checks arity and resolves the arguments
in the caller's scope. For polymorphic declarations the checker separately
reuses successful signature lowering by name and the normalized arguments
at the formal slots used by the signature, in declaration order. The first
lowering binds the full instance. Its fresh level memo records parameters
from every domain, result and nested constant argument, including scope-only
visits to a discarded `imax` operand. `Scope::visited_parameter_slots` reads
those keys before restoring the caller's memo. This does not identify the
terms or use the definition body's slots. Subsequent misses bind only the
recorded slots to already normalized caller arguments. Visiting each formal
level in the fresh memo costs normalization work, so binding does not also
charge per slot. Lowering under a temporary universe substitution never
consults either judgment cache. `Store::lower` shares syntax by arena index
within one traversal. Discovery starts with a fresh syntax memo so earlier
projection or unfolding work cannot hide a parameter from the level memo.
Projection and unfolding reuse lowered roots by signature name, full
normalized argument vector and arena index. Lowering alone never
discharges a pending let or projection.
The fallback shares earlier verified declarations with the simple walk.
`Checker` also checks [inductive telescopes](inductives.md), with an isolated
family overlay during constructor checking. A constant node carries its name
and an interned list of normalized universe arguments. `Scope::with_arguments`
checks arity and caller scope before lowering the closed signature in that
instance. Inference uses the checked signature even for a definition whose
body is a sort. The alias term captures the full normalized instance, including
when lowered inside a product. Only conversion discovers which formal slots
occur in the body and keys its normalized result by declaration and the
arguments at those slots. For aliases and sort identities,
`Scope::parameter_slots` walks each immutable level root once per scope,
including both operands of `max` and `imax`. The cache stores the referenced
names. Each declaration selects its own slots in formal order, even for a
shared body. `Scope` retains the corresponding
normal forms by checker-local ID, not raw level ID: a temporary substitution
used to lower a signature may be gone by the time the sort is needed.
This does not skip arity or scope checks on unused arguments or change the
key for the declared type.

Expose the body when a type must itself be a sort, or when comparing
different sort or alias nodes. Rebind the captured forms in a fresh memo
under the same level budget and cache only successful normalization.
`Checker::infer` views both arena expressions and interned terms through
one set of typing rules. A comparison of types made entirely of sorts,
variables and products can reject distinct interned IDs immediately. Do
not use that shortcut on arbitrary terms: distinct variables can denote
proofs of the same proposition. Otherwise [shared conversion](conversion.md)
checks weak heads, congruence under binders, typed eta and proof irrelevance.
Applications of a checked definition `fun x : Sort u => x` can
use the argument itself, after the ordinary argument check.
`product_fallback_checks_constant_arguments` exercises this boundary.

For telescope domains, the sort rule and each checked sort identity are
schematic in their universe levels. Charge a product visit for the first
literal sort and for each identity signature used on a literal sort in
that telescope. Later instances do only level work, not recursive product
inference. `Signature::sort_identity_domain` reads the **uninstantiated**
level `u` from the checked lambda, whose type is `Sort u → Sort u`.
Check the full arity and normalize **every** supplied level in the caller's
scope before lookup. A bounded walk of `u` records the formal slots that
occur in it, following both operands of `max` and `imax`. Within the
telescope, key this judgment by declaration name, normalized arguments at
those slots in declaration order, and the normalized literal sort operand.
On a miss, bind those slots with `Scope::with_arguments` and compare the
instantiated `u` with the successor of the operand level. As for signatures,
the fresh memo charges formal visits during normalization, not also at binding.
Only equality permits returning the argument's sort judgment; the codomain
is closed. Other terms use ordinary inference, including non-sort arguments.

* Infer `Sort u : Sort (succ u)`. Look up `#i` in the prefix before its
  binder, lifting the stored type by `i + 1` when using it here.
* For `∀ x : A, B`, require `A : Sort u` before extending by **A**, not
  by `Sort u`. Require `B : Sort v` in that extended context. Lower and
  form consecutive products iteratively, charging each binder but reserving
  recursive depth for domains and the final body. `Scope::product_sort`
  folds `imax` from the last domain back to the first. Restore the original
  context length on both success and failure.
  For consecutive lambdas, extend the context iteratively, infer the final
  body once, then rebuild the lambdas and their products in reverse binder
  order. No proposition shortcut skips a domain, even when `v = 0`.
* For `f a`, require a product type of `f` in weak head form and conversion of the
  inferred argument type and domain. Substitute **a**, not its type, in
  the codomain. A stack of application frames handles nested arguments without
  spending a recursive call per application. Each frame owns its pending
  arguments and substitutions. Across consecutive products, retain the checked arguments
  in application order. Instantiate only the next domain and the final
  result, flushing the prefix before reducing a non-product head. At cutoff
  `d`, keep smaller indices, replace `#(d+i)` for `i < n` by argument
  `args[n-1-i]` lifted by `d`, and lower larger indices by `n`. Lifting
  shifts only indices at or above the cutoff. Only a binder body increases
  the cutoff.
* For an ordinary `let`, form the annotation and check the value even if
  unused. Store both in the prefix; lift the value at each use in the body
  and substitute it out of the result type. Neither value of `nondep` changes
  these checks. [Projections](projections.md) use the same substitution on
  the verified constructor telescope.
* Form the declared type once. Require a sort, specifically `Prop` for a
  theorem. When the declared product and lambda use the exact same domain
  expression under the same prefix, extend the context with the checked domain
  and compare their bodies. Stop reusing at the first different annotation
  and check the entire remaining value against the remaining type. Complete
  pending lets and projections only on success.
  Exceeding 128 nested recursive steps or 100,000 combined visits per checker
  declines. Products and lambdas along a telescope and applications along a
  spine charge visits rather than recursion depth. Rewrites use an explicit stack, visiting
  children in reverse order so rebuilding pops them in their original order.
  Each interned node records the number of enclosing binders needed to close
  it; an edit below that many local binders or more cannot affect it.
  The level budget applies separately.

## Proof boundary

`scripts/check-proof.sh` runs these Kani harnesses on the production steps:

* `scoped_lookup`: every index in every prefix of eight arbitrary IDs,
  including overflow, yields precisely the selected ID and required lift
  or an error.
* `let_lookup` composes `binding` and `Edit::Lift` for a let whose value is
  a variable in the preceding context. In prefixes of up to eight IDs,
  the lifted value still refers to the same slot, even under later binders.
  `nested_zeta` composes two single-variable substitutions using
  `Edit::variable` for both replacement and lifting. With adjacent lets,
  variable values, and indices and cutoff each in 0–255, the inner value
  can refer to the outer let. Local variables stay local and variables
  beyond the two lets move down two slots. These harnesses in
  `src/kernel/product/proofs.rs` assume the bindings were well typed;
  they do not prove the type comparison or the let environment map.
* `formation`: only a sort permits appending the original domain to a
  one-entry context. Arbitrary domain and body types must both be sorts; using a
  numeric `imax` callback yields zero exactly for a zero body. The shared
  LEAN-14 `level::product_universes` checks the fold up to four domains over
  three numeric levels. Actual sort IDs are **not** numbers to maximize:
  production uses the guarded level join, not the proof callback.
* `recursor_key`: in a six-node arena, compare two independently encoded
  arguments with arbitrary variable indices. Changing the annotation or
  body or reordering the arguments prevents reuse. The proof does not cover
  every expression shape or the hash table.
* `saturated_spine`: for four stack entries with symbolic kinds and
  any arity, a nonempty suffix is consumed only if every frame in it is
  an application. The original expression ID comes from its outermost frame.
  This assumes the frames were pushed in order. It does not prove context
  translation or general inference.
* `aligned_binders`: for any pair of expression IDs and a checked node,
  reuse returns exactly the product domain and body if the IDs agree and the
  node is a product. The proof assumes the type was checked in this context.
* `application`: with one prior argument, only a product whose domain check
  succeeds returns its codomain and appends the supplied term. The proof
  checks the comparison inputs, not domain instantiation or conversion.
* `binder_cutoffs` checks child selection, binder depth, reconstruction and
  the loose-variable bound for arbitrary child bounds at cutoffs below 128.
  `variable_lift`, `variable_edits` and `spine_edits` check
  the index laws, overflow and replacement callback arguments for arbitrary
  machine indices, including the order of a pair of substitutions.
* `let_and_projection_cutoffs` checks all three let operands and the
  projection receiver, including call counts, cutoffs and reconstruction
  with arbitrary replacement IDs. `projection_selection` checks family, head, arity
  and field bounds, assuming verified descriptor and rigid receiver judgments.

These are local implications, not an induction over the recursive walks.
They assume correct subjudgments, interning, scoped sort IDs, callback
implementations and context construction. They do not verify the whole
normalizer, recursion, parser, dispatch, final comparison or executable.

## Verification and integration

`cargo test --locked let_matches_lambda_application` compares inferred types
and weak head forms against lambda application under zero to five further
binders. It checks unbound values and domains, and that inference restores
the prefix and removes the local binding on both success and failure.

LEAN-60 AC-1: Check universes, constants, dependent application and binder
scope across products, lambdas, lets and verified projections; reject invalid
arguments, unverified bodies, forward references and forged fields.
`projection_receiver_head` compares direct and abbreviated `Parcel Prop`,
a different verified family and a reducible applied alias.
Test: `cargo test --locked --workspace && bash scripts/check-release.sh target/release/leanfish`

LEAN-60 AC-2: `paired_binders_match_separate_walks` compares the compact
decisions with shared checking on 4,096 generated type/value pairs in each
declaration mode. `shared_product_signature_is_formed_once` checks both dense
DAGs and balanced trees shared between a declared binder and a lambda in both
modes. With closed telescope domain reuse, both decisions now fit at 24,996,
24,998 and 25,000 leaves. Reusing the checked binder also resolves both cases
at 27,587, 27,588 and 27,589 leaves. The 65,536-leaf control still declines
under the unchanged 100,000-visit limit. `flat_enumeration_lambdas` checks
up to 100,001 matching binders with a late wrong argument as a negative
control. `nested_enumeration_arguments` checks the same pair beneath up to
35,000 nested applications. `alternating_enumeration_binders` alternates
application and lambda frames up to depth 256.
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
field. `Sealed` checks a constructor field containing an earlier dependent
application to a projected proposition. Its direct projection variant checks
the relocated minor and rule; all three positions have negative controls.
With general structure dependencies, `--structures`
additionally checks `instHAdd`, `chooseRight` on a newly constructed renamed
pair and forged companions (including changing just the return field type). Set
`MATHLIB_PREFIX` to a Mathlib export prefix to test through record 244.
`--combined` also requires the projection equation after conversion integration.
Test: `bash scripts/check-inference.sh` and, on the integrated release, `bash scripts/check-inference.sh --combined`

### LEAN-60 AC-3: local review replay

R-1272, locked scratch merge of `ac1320054b48` and `d8e1cbf2392c`, versus
the latter: on `cb9adefe` valid accepts 100 → 118 of 258, invalid rejections
100 → 102 of 235 (74 invalid, 28 malformed), declines 293 → 273. No losses,
wrong answers or errors against either parent. The first parent had 147
decisions. Pinned `leanchecker-paranoid` confirmed all 20 new decisions:

* Accept `names-same-spelling`, `identical-nesting`, `056_pPairFst`,
  `062_lAndLeft`, `067_pBoxGet`, `069_pAndNoEtaRight`, `086_projMaybeProp`,
  `087_projMaybePropPast`, `030_peano1`, `033_letType`, `034_letTypeDep`,
  `035_letRed`, `045_rbTreeDef`, `076_sortElimPropRec`, `083_And.right`,
  `084_Prod.snd`, `085_PProd.snd` and `095_projDataIndexRec`.
* Reject `proj-of-prop` and `087_projOutOfRange`.

On the supplied 11,086-record Mathlib prefix the first blocker moves from
projection 197 (13 signatures, four groups) to `natVal` 352 (25 signatures,
six groups). Ending at 197 still declines; prefixes through 244 and 351 pass.
This is not full Mathlib. All five local v1 controls matched. Twelve paired
rounds measured peak KiB 8,872 → 8,516 (`projections`) and 9,068 → 8,616
(`shared`). Single Callgrind instruction-reference counts on these completed
streams were 200,879,979 → 196,028,802 and 201,224,051 → 191,853,467.
Hardware retired instructions were unavailable. Published-pair measurements,
full Mathlib, CI and independent review remain separate requirements.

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
`leanchecker --from-export` and release stdin. Both check `proofConversion`.
The external tools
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
