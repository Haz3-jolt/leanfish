# Scoped product domains (LEAN-22)

On `product::DOMAIN` only, `check_theorem` restarts both walks in
`src/kernel/product.rs` with an empty context and fresh level scope. The
simple walker still owns all other decisions. A product type cannot fit a
single `BinderType::Var` or `Sort`. Instead, intern syntax with normalized
sort IDs per declaration. Equal IDs mean identical syntax modulo binder
names, binder info and level normalization. They **never** cache typing:
infer both uses of an open expression in their own contexts.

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
* Require the declared type to inhabit `Prop` for a theorem and compare
  its whole syntax with the inferred type of the value. A mismatch at an
  application may require conversion, so decline it. There is no rule for
  proof irrelevance, eta, beta reduction or constant unfolding here. Exceeding
  128 recursive steps per descent or 100,000 combined inference and rewrite
  visits per declaration also declines. The level budget applies separately.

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

These are local implications, not an induction over the recursive walks.
They assume correct subjudgments, interning, scoped sort IDs, callback
implementations and context construction. They do not verify the whole
normalizer, recursion, parser, dispatch, final comparison or executable.

## Verification and integration

AC-1: Accept nested and dependent products; reject escaped variables,
non-sort components, wrong arguments, wrong universes and forward references.
Test: `cargo test --locked --test cli products::`

AC-2: With Lean v4.38.0-rc1 (`lean`, `leanexport`, `leanchecker`) on `PATH`,
compare independent theorems and malformed and ill-typed mutations via
`leanchecker --from-export` and release stdin. `proofConversion` is a valid
Lean input deliberately declined, not a checked result. The external tools
are test-only. Test: `cargo build --locked --release && bash scripts/check-products.sh && bash scripts/check-proof.sh`

AC-3: Base `a27137ea` lacks the safe definition entry. Both original
`029_defEqLambda` and `106_proofIrrelevanceUnderBinder` still decline at
`def` on this base. At integration with LEAN-14, route **only**
`Err(product::DOMAIN)` from safe definition typing to
`product::check(arena, declaration, false)`, retaining declaration validation
and a single shared level helper. `definition_mode_still_checks_the_entire_type`
exercises the internal boundary, not declaration dispatch. Require independent
paired cb9adefe and full Mathlib replay on the integrated revision, no wrong
or lost decisions or errors, CI and review before claiming gains. The local
493-case script does not include Mathlib. Test: `python3 scripts/check-arena.py "$archive" "$base" "$head"` and Factory paired Mathlib replay
