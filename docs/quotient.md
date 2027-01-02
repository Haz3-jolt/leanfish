# Quotient prerequisites

Can a declaration with the type of `Quot.mk` act as a quotient constructor?
Not on that evidence alone. The [release decoder](../src/export.rs) checks
references in a `quot` record and then declines it. The [model](../src/quotient.rs)
below runs only in tests and standalone Kani. It asks what would be needed
to justify computation with a genuine primitive.

## Conditional rule

`check` takes a lookup by resolved identity, not rendered name. It requires
the canonical `Eq` family and `Eq.refl` constructor of one **checked** group,
then the primitive `Quot`, `Quot.mk` for construction or computation, and
the requested eliminator for computation. A missing or unchecked prerequisite
is unsupported. An axiom with the exact `Quot.mk` type or a definition named
`Quot` cannot supply a primitive. `Quot.sound` is a separate axiom, not a
fifth primitive or a consequence of reduction.

The internal terms use de Bruijn indices, not binder names or expression
numbers. For distinct declared parameters `u,v`, `α : Sort u`, `r : α → α → Prop`:

* `Eq.{u} α : α → α → Prop` and `Eq.refl.{u} α a : Eq.{u} α a a`.
* `Quot.{u} r : Sort (max 1 u)` and `Quot.mk.{u} r : α → Quot r`.
* `Quot.lift.{u,v}` takes `β : Sort v`, `f : α → β`,
  `∀ a b, r a b → Eq.{v} β (f a) (f b)` and returns `Quot r → β`.
* `Quot.ind.{u}` takes `p : Quot r → Prop`, `∀ a, p (Quot.mk r a)`
  and returns `∀ q : Quot r, p q`.

Given already typed spines in the same environment and context, `Rule::reduce`
asks for the weak head of the sixth lift or fifth induction argument. It
requires exactly `Quot.mk α r a` with matching universe, carrier and relation
IDs. It returns the fourth argument applied to `a` and preserves any remaining
arguments. Noncanonical inputs requiring conversion are outside this fragment;
failure to reduce is not proof of inequality. No type checking of spines, WHNF,
freshness, safety, positivity or group checking is performed by this module.

Integration would require scoped lookup of constants and checked `Eq`
identities from the group checker, not booleans from JSON.
Validate against the preceding environment, check the whole application
(including respectfulness or the minor premise), and bind rules to that
environment before enabling reduction. The recursive fixture reader is for
small trusted tests only; do not use it as a production parser.

## Verification

Run `cargo test --locked quotient` for the model and the [stdin
regression](../tests/cli/quotient.rs). The [handwritten 3.2.0 fragment](../tests/fixtures/quotient.ndjson)
assumes `Eq`; it isn't a complete Lean export. Unit tests supply mock
checked signatures, change the origin of `Quot.mk` and mutate types,
parameters and argument lists. The CLI declines at the first `Quot` record
even when a later record replaces the constructor with an axiom. That
decline says nothing about whether the forgery was detected.

The [Kani runner](../CONTRIBUTING.md#choose-additional-checks) includes
three [quotient harnesses](../src/quotient/proofs.rs):

- `prerequisite_gate` checks propagation of the first failure across six
  supplied lookup outcomes.
- `provenance_and_universes` checks origins and lists of up to three
  universe parameters.
- `computation` checks the selected argument, result and remaining arguments
  for up to seven eliminator and four constructor arguments, with up to
  three and two universe levels respectively.

Recursive signature equality is tested, not proved. The harnesses don't
establish that the supplied environment or arguments are well typed.

## Compare with Lean

With the [pinned Lean distribution](../tests/fixtures/README.md) on `PATH`,
run `bash scripts/check-quotient.sh`. The [script](../scripts/check-quotient.sh)
checks Lean elaboration of `makeClass`, `liftClass` and `indClass`, compares
the reductions of `Quot.lift` and `Quot.ind` with `f a` and `h a`, and
requires Leanfish to decline all three genuine exports. The first unsupported
record can precede the quotient declaration itself.

Why compare the reductions structurally? Two proofs of the same proposition
can be equal by proof irrelevance even if the eliminator didn't reduce to
the expected term. The [probe](../tests/fixtures/QuotientReduction.lean)
opens the binders and compares the kernel's weak-head result directly.
[The negative example](../tests/fixtures/BadQuotient.lean) uses a foreign
axiom in Lean source, not tampered JSON. Lean must reject the claimed
equation at `rfl`.

The [quotient workflow](../.github/workflows/quotient.yml) records the
tested revision. Earlier differential and replay results are preserved at
`4523f25508489cb81504771bee24d199a2d21982:docs/quotient.md`. They don't
establish release support or replace a [comparison of the actual revisions](performance.md#comparing-revisions).
