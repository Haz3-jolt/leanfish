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
  equality is tested, **not proved**. Put `lean` and `leanexport` 4.38.0-rc1
  on PATH as in `tests/fixtures/README.md`. Proof irrelevance suffices for
  `indClass` even with an unrelated proof on the right. The separate
  `QuotientReduction.lean` probe opens each theorem's binders and compares
  the kernel weak-head result structurally with the RHS, not by proof equality.
  `only_reduce_matching_saturated_spines` checks the Rust result directly.
  Test: `bash scripts/check-quotient.sh`
* AC-3: Require CI, independent review, and independent paired runs on the
  refreshed base and integrated draft, including full Mathlib. Record verified
  declarations separately from parsed records, first unsupported record,
  decisions, instructions, peak RSS and time. Require zero wrong answers,
  lost decisions, errors and timeouts. These operator checks remain pending.
  Test: `python3 scripts/check-arena.py "$archive" "$base" "$bin"` and the operator's full paired Mathlib run

## Pinned differential (R-202)

`bash scripts/check-quotient.sh` passed on reviewed `aa991e630325` and on
provider merge `36d7c089331a` with Lean and leanexport revision
`4b0b4e960f459d46bcc702df65fcda065cba602f`. Lean accepted `makeClass`,
`liftClass` and `indClass`. Each genuine 3.2.0 export on locked release
stdin returned 2 (`unsupported: expression`, first `Eq` constant, line 19).
`BadQuotient.lean` exited 1 with a type mismatch at `rfl` for
`Quot.lift f h (Forged.Quot.mk r a) = f a`. This is a foreign axiom in Lean
source, not a claim that Lean read the tampered NDJSON.

The strengthened script passed on the refreshed checkout: `Kernel.whnf`
returned `f a` for lift and `h a` for induction. In a negative control,
replacing `h a` by a fresh proof `other : p (Quot.mk r a)` still elaborated
with `rfl`, but the probe rejected `h a` versus `other`. All 13 workspace
Kani harnesses passed, including the three quotient harnesses.

## Local public replay (R-202)

The provider integrated `aa991e630325` with base
`e795b0b76a86e5c01349cb16c65ff8b1dc1d6fcd` as
`36d7c089331a573275ada1e75ef0dbea7d04ac6f`. Build both with Rust 1.100.0:

```bash
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
mkdir -p target/arena target/quotient-base
tar -xzf "$archive" -C target/arena
git archive e795b0b76a86 | tar -xf - -C target/quotient-base
cargo build --locked --release --manifest-path target/quotient-base/Cargo.toml \
    --target-dir target/quotient-base/target
base=target/quotient-base/target/release/leanfish
cargo build --locked --release
bin="${CARGO_TARGET_DIR:-target}/release/leanfish"
python3 scripts/check-arena.py "$archive" "$base" "$bin"
for input in target/arena/{good/tutorial/12[3-8]*,bad/bad-prelude/forged-quot-*}.ndjson; do
    echo "$input"
    "$bin" < "$input" || echo "exit: $?"
done
cargo test --locked --lib frozen_quotient_signatures_and_equations -- --ignored
```

`cmp` found byte-identical release executables. All 493 verdicts and decline
reasons matched: 28 good accepted (28 checked definitions across complete
exports), 230 good declined, 19 bad rejected (15 invalid, 4 malformed),
216 bad declined. Zero gains, losses, wrong answers, errors or timeouts.
Local base/candidate timings summed over `check` calls were 1.417/1.097 s
wall and 0.407/0.398 s child CPU. Separate file-stdin runs with GNU time
reported maximum RSS 2604/2608 KiB. These single runs are not evidence of
a speedup. All eight targeted exports decline at the first `Eq`
constant (line 19 in tutorials, 20 in forgeries). **Zero additional fully
checked declarations.** Only the isolated replay assumes group verification
after first asserting unsupported, checks the exported Eq and primitive types
in 123–128, matches the RHS in 127–128 and detects the forged constructor
axiom and forged quotient definition. It does not check the final declarations
or authorize the axiom in 126.

**Independent gate still open.** Operator report P-749 compared `e795b0b76a86`
with **pre-refresh** `aa991e630325` (39 lost decisions; full Mathlib declined
on expression on both). It did not measure the integrated candidate. P-776
requests a fresh independent pair. The local archive excludes full Mathlib;
neither binary identity nor the local replay supplies that result or its
instruction counts. Keep the draft on hold for the published head's AC-3
evidence, CI and review.
