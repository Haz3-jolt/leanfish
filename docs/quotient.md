# Quotient prerequisites (LEAN-24)

**No new acceptance.** `src/quotient.rs` is compiled for tests and standalone
Kani only. The release decoder still declines `quot` after reference checks.
There is no registry, reduction hook, or authorization based on an export tag.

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

Integration needs LEAN-12 constant terms and canonical scoped lookup, and
LEAN-16 checked Eq identities from the group checker, not booleans from JSON.
Validate against the preceding environment, check the whole application
(including respectfulness or the minor premise), and bind rules to that
environment before enabling reduction. The recursive fixture reader is for
small trusted tests only; do not use it as a production parser.

## Verification

* AC-1: `tests/fixtures/quotient.ndjson` is a handwritten 3.2.0 fragment
  relative to Eq, not a complete Lean export. Unit tests supply mock checked
  Eq signatures and change only the origin of `Quot.mk`, then mutate types,
  parameters and spines. The CLI declines both streams at `Quot` (line 18).
  Test: `cargo test --locked quotient`
* AC-2: Three Kani 0.69.0 harnesses check first failure propagation for all
  six validation outcomes, provenance and parameter lists of length 0–3,
  and reduction for 0–7 arguments, 0–4 constructor arguments and 0–3/0–2
  levels respectively. Run `bash scripts/check-proof.sh`. Recursive signature
  equality is tested, **not proved**. The pinned Lean differential needs
  `lean` and `leanexport` 4.38.0-rc1 on PATH; provisioning is pending. It
  requires Lean to check the constructor and both equations and reject `rfl`
  on a same-typed foreign axiom. That source is not a replay of edited JSON.
  The three Lean exports must still decline on locked release stdin.
  Test: `bash scripts/check-quotient.sh`
* AC-3: Require CI, independent review, and independent paired runs on the
  refreshed base and integrated draft, including full Mathlib. Record verified
  declarations separately from parsed records, first unsupported record,
  decisions, instructions, peak RSS and time. Require zero wrong answers,
  lost decisions, errors and timeouts. These operator checks remain pending.
  Test: `python3 scripts/check-arena.py "$archive" "$base" "$bin"` and the operator's full paired Mathlib run

## Local replay (R-108)

Save `base` from the unmodified locked release at `a27137ea968c` before building
the candidate. Use the same Rust 1.100.0 toolchain for both.

```bash
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
mkdir -p target/arena
tar -xzf "$archive" -C target/arena
cargo build --locked --release
bin="${CARGO_TARGET_DIR:-target}/release/leanfish"
python3 scripts/check-arena.py "$archive" "$base" "$bin"
for input in target/arena/{good/tutorial/12[3-8]*,bad/bad-prelude/forged-quot-*}.ndjson; do
    echo "$input"
    "$bin" < "$input" || echo "exit: $?"
done
cargo test --locked --lib frozen_quotient_signatures_and_equations -- --ignored
```

All 493 public verdicts unchanged: 258 good declined, 8 bad rejected
(5 invalid, 3 malformed), 227 bad declined. No wrong or lost decisions,
errors or timeouts. All eight targeted exports decline at the first `Eq`
constant (line 19 in tutorials, 20 in forgeries). **Zero additional fully
checked declarations.** Only the isolated replay assumes group verification
after first asserting unsupported, checks the exported Eq and primitive types
in 123–128, matches the RHS in 127–128 and detects the forged constructor
axiom and forged quotient definition. It does not check the final declarations
or authorize the axiom in 126. The public archive excludes full Mathlib.
