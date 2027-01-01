# Scoped product domains (LEAN-22)

When the [format profile](export31.md) permits it, `check_declaration` restarts
both walks on `product::DOMAIN` or a later `Unsupported` after a product binder.
`arrow_binder_then_quantified_argument` exercises a `P → P` binder followed
by an ignored quantified argument: the argument still has to be a proposition,
not a product ending in a proof. The retry in `src/kernel/product.rs` starts
with an empty context and fresh level scope. A product type cannot fit a
single `BinderType::Var` or `Sort`. Instead, intern syntax with normalized
sort IDs per declaration. Equal IDs mean identical syntax modulo binder
names, binder info and level normalization. They **never** cache typing:
infer both uses of an open expression in their own contexts.
The fallback shares only the earlier verified declarations with the simple
walk. On a constant, `with_constant` checks lookup, arity and caller scope;
even a valid reference then declines because `Node` cannot represent it.
`product_fallback_checks_constant_arguments` exercises this boundary.

* Infer `Sort u : Sort (succ u)`. Look up `#i` in the prefix before its
  binder, lifting the stored type by `i + 1` when using it here.
* For `∀ x : A, B`, require `A : Sort u` before extending by **A**, not
  by `Sort u`. Require `B : Sort v` in that extended context. Pop the
  binder and use `Scope::product_sort(&[u], v)` for `Sort (imax u v)`.
  For a lambda with the same domain, infer the body type in that context
  and build the corresponding product. No proposition shortcut skips a
  domain, even when `v = 0`.
* For `f a`, require a product type of `f` and exact equality of the
  inferred argument type and domain. Substitute **a**, not its type, in
  the codomain. At cutoff `d`, keep smaller indices, replace `#d` by
  `a` lifted by `d`, and lower larger indices by one. Lifting shifts only
  indices at or above the cutoff. Only a binder body increases the cutoff.
* Require the declared type to inhabit a sort, specifically `Prop` for a
  theorem. For both theorems and safe definitions, compare its whole syntax
  with the inferred type of the value. A mismatch at an
  application may require conversion, so decline it. There is no rule for
  proof irrelevance, eta, beta reduction or constant unfolding here. Exceeding
  128 recursive steps per descent or 100,000 combined inference and rewrite
  visits per declaration also declines. The level budget applies separately.

Each interned node stores one byte for the largest loose de Bruijn index
plus one (zero for a closed term). An application takes the maximum of its
children. A product or lambda removes one binder from the body's bound,
with a floor of zero, before taking the maximum with the domain. A bound
of 255 means unknown and stays unknown under binders, even for a machine-size
index that would overflow on increment. After charging the rewrite visit,
return the original ID for a zero lift or a known bound at most the cutoff.
This skips only syntax edits, never inference or argument checking.

## Proof boundary

`scripts/check-proof.sh` runs these Kani harnesses on the production steps:

* `scoped_lookup`: every index in every prefix of eight arbitrary IDs,
  including overflow, yields precisely the selected ID and required lift
  or an error.
* `formation`: arbitrary domain and body types must both be sorts; using a
  numeric `imax` callback yields zero exactly for a zero body. The shared
  LEAN-14 `level::product_universes` checks the fold up to four domains over
  three numeric levels. Actual sort IDs are **not** numbers to maximize:
  production uses the guarded level join, not the proof callback.
* `application`: arbitrary inputs select the codomain and substitution of
  the supplied term exactly for a product and matching domain ID.
* `binder_cutoffs` checks child selection, binder depth and reconstruction
  for arbitrary children and all reachable cutoffs. `variable_edits` checks
  the index laws, overflow and replacement callback arguments for arbitrary
  machine indices.
* `unaffected_edits` checks the skip decision against `map_children` at
  cutoffs 0 through 254, including all reachable cutoffs, with arbitrary
  child bounds and possible sharing. A skipped variable edit preserves the
  index without invoking replacement. A saturated child cannot become a
  finite bound. This assumes the bound table and node IDs stay aligned.

These are local implications, not an induction over the recursive walks.
They assume correct subjudgments, interning, scoped sort IDs, callback
implementations and context construction. They do not verify the whole
normalizer, recursion, parser, dispatch, final comparison or executable.

## Verification and integration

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

## Edit optimization gates (LEAN-63)

This base has no dependent let, projection or constant-instance node in the
product checker, and no iterative WHNF loop. The following integration
requirements remain open; the local edit proof does not cover those paths.

AC-1: Preserve open terms, argument mismatches and scope errors. On the
shared checker also require per-node let and projection proofs and separate
tests for success-only, projection-free instance reuse keyed by expression,
ordered parameters and canonical sorts within one stable checker.
Test: `cargo test --locked --test cli products::`, `bash scripts/check-proof.sh`;
on integration require `dependent_let_bounds_and_projection` and `instance_keys_and_obligations`.

AC-2: Keep depth and work limits unchanged. Check zero lifts, exhausted
budgets and saturated bounds. On integration additionally require a long
iterative reduction to succeed while recursive descent and cyclic reduction
remain bounded. Test: `unaffected_rewrites_charge_only_the_entry` and
`product_limits_decline`; on integration require `iterative_whnf_consumes_work_not_stack`
and `opacity_and_resource_failure_are_not_conversion`.

AC-3: Require pinned Lean and forged inputs, then compare each change
separately against the same pinned integration on the VM. Require no lost
decisions, errors or wrong verdicts on the 493 cases and full Mathlib, plus
paired genuine and synthetic retired instructions and peak RSS. Neither a
prefix nor a combined trial establishes an individual win. Test: `bash scripts/check-products.sh`, `python3 scripts/check-arena.py "$archive" "$base" "$head"`, Factory full Mathlib replay and the [matched-head guard](performance.md#ac-3-matched-head-instruction-guard)
