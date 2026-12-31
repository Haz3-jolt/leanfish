# Scoped product domains (LEAN-22)

When the [format profile](export31.md) permits it, `check_declaration` restarts
both walks on `product::DOMAIN`, a later `Unsupported` after a product binder,
or `product::APPLICATION` when the declared type or value is a product.
`arrow_binder_then_quantified_argument` exercises a `P → P` binder followed
by an ignored quantified argument: the argument still has to be a proposition,
not a product ending in a proof. The retry in `src/kernel/product.rs` starts
with an empty context and fresh level scope. A product type cannot fit a
single `BinderType::Var` or `Sort`. Instead, intern syntax with normalized
sort IDs per declaration. Equal IDs mean identical syntax modulo binder
names, binder info and level normalization. They **never** cache typing:
infer both uses of an open expression in their own contexts.
The fallback shares only the earlier verified declarations with the simple
walk. On a bare constant, `with_constant` checks lookup, arity and caller
scope, then declines even a valid reference.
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
  128 recursive steps per descent or 100,000 combined inference, signature and rewrite
  visits per declaration also declines. The level budget applies separately.

## Applied components (LEAN-54)

For a constant in function position, `with_constant` instantiates the earlier
checked signature under the caller's universe arguments. Import only sorts,
bound variables and products from that closed signature. Recursors decline.
The constant itself is an opaque leaf keyed by its expression ID, not by its
type: different functions with the same signature need not be equal. This key
is local to one declaration, and no constants are imported from inside a
substituted signature. Different IDs can conservatively require conversion.

Check every operand before substituting it in the result type. For example,
`@id Type Prop : Type` can be a domain, and `@id Prop P : Prop` can be a
body under `P : Prop`. Neither requires evaluating `id`. But in
`∀ p : @id Type Prop, p → p` the type of `p` is the original application,
**not** `Type`. Its head is not yet a sort. Decline rather than guessing
whether the result of reducing it is a sort. No body is retained or unfolded.

AC-1: Check applied domains and bodies, bad arguments, non-sort results,
distinct heads, stuck conversion and suffix validation. Compare with pinned
Lean and verify the bounded steps below. Test: `cargo test --locked --test cli products::forall_ && cargo build --release --locked && bash scripts/check-products.sh && bash scripts/check-proof.sh`

On the locked local cb9adefe replay against `dfda29f`, both binaries
accept 33/258 valid cases and reject 44/235 invalid cases, with 416 declines,
no losses, wrong decisions or errors. Tutorials 006–009 and 018 advance from
`application in a type` to `product requires conversion`, **not** new decisions.
008 and 009 still need checked unfolding and head beta (LEAN-26/23). The
following integration check remains unmet. Use the frozen archive and the two
locked binaries as `ARCHIVE`, `BASE` and `HEAD` respectively:

```bash
check_forall_integration() (
    set -eo pipefail
    python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"
    tar xOzf "$ARCHIVE" good/tutorial/008_forallSortWhnf.ndjson | "$HEAD"
    status=0
    tar xOzf "$ARCHIVE" bad/tutorial/009_forallSortBad.ndjson | "$HEAD" || status=$?
    [[ $status == 1 ]]
)
```

AC-2: Require acceptance of 008 and rejection of 009 with no lost or wrong
decisions or errors. Record the independent paired Arena and full Mathlib
reports on the board before claiming a gain. Test: `check_forall_integration`

## Proof boundary

`scripts/check-proof.sh` runs these Kani harnesses on the production steps:

* `scoped_lookup`: every index in every prefix of eight arbitrary IDs,
  including overflow, yields precisely the selected ID and required lift
  or an error.
* `formation`: starting with one arbitrary outer entry, `bind_domain` pushes
  exactly the supplied term ID for an exposed sort, leaves the prefix unchanged
  on error and declines an application head. Both inferred types must be sorts; using a
  numeric `imax` callback yields zero exactly for a zero body. The shared
  LEAN-14 `level::product_universes` checks the fold up to four domains over
  three numeric levels. Actual sort IDs are **not** numbers to maximize:
  production uses the guarded level join, not the proof callback.
* `application`: arbitrary inputs select the codomain and substitution of
  the supplied term exactly for a product and matching domain ID.
* `binder_cutoffs` checks child selection, binder depth, reconstruction and
  preservation of leaves including constant heads for arbitrary children and
  all reachable cutoffs. `variable_edits` checks
  the index laws, overflow and replacement callback arguments for arbitrary
  machine indices.

These are local implications, not an induction over the recursive walks.
They assume correct subjudgments, interning, scoped sort IDs, callback
implementations and prior context construction. They do not verify signature
publication or import, the whole normalizer, recursion, parser, dispatch,
final comparison or executable.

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
