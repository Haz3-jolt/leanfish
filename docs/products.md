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

* Infer `Sort u : Sort (succ u)`. Look up `#i` in the prefix before its
  binder, lifting the stored type by `i + 1` when using it here.
* For `∀ x : A, B`, require `A : Sort u` before extending by **A**, not
  by `Sort u`. Require `B : Sort v` in that extended context. Pop the
  binder and use `Scope::product_sort(&[u], v)` for `Sort (imax u v)`.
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
* Require the declared type to inhabit a sort, specifically `Prop` for a
  theorem. Compare the entire inferred type of the value with that declaration.
  The conservative `whnf`/`defeq` interface here handles identical interned
  nodes, products, let substitution and applied, previously checked definitions
  of the form `fun (X : Sort u) => X`. It is not general conversion. Unresolved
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
  and field bounds, assuming verified descriptor and receiver judgments.

These are local implications, not an induction over the recursive walks.
They assume correct subjudgments, interning, scoped sort IDs, callback
implementations and context construction. They do not verify the whole
normalizer, recursion, parser, dispatch, final comparison or executable.

## Verification and integration

LEAN-60 AC-1: Check universes, constants, dependent application and binder
scope across products, lambdas, lets and verified projections; reject invalid
arguments, unverified bodies, forward references and forged fields.
Test: `cargo test --locked --workspace && bash scripts/check-release.sh target/release/leanfish`

LEAN-60 AC-2: `paired_binders_match_separate_walks` compares the compact
decisions with shared checking on 4,096 generated type/value pairs in each
declaration mode. `dependent_projection_under_binders` uses an earlier definition,
a projected proposition and a let in both declaration kinds. The pinned
release differential includes `recover`, `transportProof`, `recoverAlias`
and five mutations. With general structure dependencies, `--structures`
additionally checks `instHAdd`, `chooseRight` on a newly constructed renamed
pair and forged companions (including changing just the return field type). Set
`MATHLIB_PREFIX` to the private 512-record prefix to test through record 244.
`--combined` also requires the projection equation after conversion integration.
Test: `bash scripts/check-inference.sh` and, on the integrated release, `bash scripts/check-inference.sh --combined`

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
