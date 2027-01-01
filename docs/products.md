# Scoped product domains (LEAN-22)

When the [format profile](export31.md) permits it, `check_declaration` restarts
both walks on `product::DOMAIN` or a later `Unsupported` after a product binder.
`arrow_binder_then_quantified_argument` exercises a `P → P` binder followed
by an ignored quantified argument: the argument still has to be a proposition,
not a product ending in a proof. The retry in `src/kernel/product.rs` starts
with an empty context and fresh level scope. A product type cannot fit a
single `BinderType::Var` or `Sort`. Instead, intern syntax with normalized
sort IDs per declaration. Equal IDs mean identical syntax modulo binder
names, binder info and level normalization. Infer each use of an open
expression in its own context. Within a product telescope, reuse successful
domain judgments only when the checked term needs no enclosing binders.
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
consults either judgment cache.
The fallback shares earlier verified declarations with the simple walk.
`Checker` also checks [inductive telescopes](inductives.md), with an isolated
family overlay during constructor checking. A constant node carries its name
and an interned list of normalized universe arguments. `Scope::with_arguments`
checks arity and caller scope before lowering the closed signature in that
instance. Inference uses the checked signature even for a definition whose
body is a sort. The term, including one nested in a product, can instead
refer to a deferred sort keyed by declaration name and normalized arguments
at every formal slot occurring in its level. `Scope::parameter_slots` walks
each immutable level root once per scope for aliases and sort identities.
Only the set of syntactically referenced names is shared by root. Each
declaration selects its own slots in formal order, even for a shared body.
`Scope::capture_sort` retains the corresponding
normal forms by checker-local ID, not raw level ID: a temporary substitution
used to lower a signature may be gone by the time the sort is needed.
This does not skip arity or scope checks on unused arguments or change the
key for the declared type.

Expose the body when a type must itself be a sort, or when comparing
different sort or alias nodes. Rebind the captured forms in a fresh memo
under the same level budget and cache only successful normalization.
Comparison skips identical nodes and checks both children of differing
products, lambdas or applications on a work stack, charging a visit per
decomposition. A mismatch under an application still declines.
Other definition heads that obstruct a sort,
function or equality judgment require conversion, unlike rigid constants.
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
  proof irrelevance, eta, general beta reduction or general unfolding here. Exceeding
  128 nested recursive steps or 100,000 combined visits per checker also
  declines. Products along a telescope and applications along a spine charge
  visits rather than recursion depth. Rewrites use an explicit stack, visiting
  children in reverse order so rebuilding pops them in their original order.
  Each interned node records the number of enclosing binders needed to close
  it; an edit below that many local binders or more cannot affect it.
  The level budget applies separately.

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
  the supplied term exactly for a product with a matching domain ID or a
  successful comparison of the actual type with the domain. The comparison
  result is symbolic; the proof does not establish alias conversion itself.
* `binder_cutoffs` checks child selection, binder depth, reconstruction and
  the loose-variable bound for arbitrary child bounds at cutoffs below 128.
  `variable_edits` checks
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
