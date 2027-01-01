# Function eta (LEAN-28)

**Not in the release acceptance path.** At `e795b0b76a86`, `check_domain`
declines product domains and `check_prop` declines type applications. The
`Sort`/`Var` telescope cannot represent `P f` or the type of `f : ∀ x, B x`.
`kernel::eta` is compiled for tests and Kani only. No second type checker,
equality axiom, structure eta or fallback to an external verdict is used.

## Conversion contract

After head reduction (LEAN-23), try `function_eta` for a lambda and a
variable or neutral application, in either order. `Ok(false)` means this
rule supplies no evidence, **not** that the terms are unequal. Propagate
errors, including unsupported premises. The scoped product checker (LEAN-22)
must provide `Conversion` before removing the module gate:

1. `infer_pi` checks each operand, including the lambda annotation and body,
   in the same context Γ. Return its inferred type in weak head form as a
   domain in Γ and a codomain **already under** the product binder. Return
   `None` only for a known non-product. Unresolved typing must decline.
2. `convertible` checks domains in Γ. Under one fresh binder of the first
   domain, check both codomains, then compare the lambda body against
   `(lift f) #0`. The codomains are not lifted again. The converter must
   restore the context, share a decreasing work budget across recursive calls
   and never assume the original pair. Proof irrelevance (LEAN-27) is a
   separate rule of that same converter.
3. `view` and `intern` must preserve expression identity in a scoped scratch
   arena, never append to the export numbering. Weakening shifts indices at
   or above the cutoff; only binder bodies increase that cutoff. Overflow or
   more than 128 visited nodes in one lift declines. Additional expression
   forms need explicit weakening rules or a decline on integration.

Rust tests supply explicit typing premises and structural conversion over
interned expressions. Kani `fresh_index` checks every `usize` index and
cutoff. `typed_expansion` uses distinct model IDs, not an export arena. It
runs the implementation for a lambda against a single variable, both
orientations, symbolic index, product availability and three independent
conversion results. It checks the actual comparison operands, binder choice
and fresh application. It does not prove the
callbacks, recursive tree lifting, normalization or release soundness.
Nested products, lambdas and application spines have regression tests.
Weakening preserves a constant's identity, including the order of its
universe arguments, while shifting free term variables in its application.

## Replay and gates

Use the [fixture toolchain](../tests/fixtures/README.md) with `lean`,
`leanexport` and `leanchecker-paranoid` from revision `4b0b4e96` on `PATH`.
Set `ARCHIVE` to `cb9adefe/lean-arena-tests.tar.gz`, build with
`cargo build --locked --release` and set `HEAD=${CARGO_TARGET_DIR:-target}/release/leanfish`.
`BASE` is the separately preserved locked release from `e795b0b76a86`.

The script exports the three theorems independently. To replay the rejected
source `BadEta.lean`, it changes the inner application in `etaOuter` from
`g y` to `g x` under the lambda (argument expression 5 → 6). The final
argument remains `#0`, so stripping a trailing application alone is unsound.
The frozen streams are unmodified. Shared inference now reaches the product
conversion check on all three, but release conversion does not implement eta.

| Stdin | Lean kernel | Local release |
| --- | --- | --- |
| `etaPlain`, `etaDependent`, `etaOuter` | 0 | 2, product requires conversion |
| `etaCaptured` mutation | 1, type mismatch | 2, product requires conversion |
| 113, 114 | 0 | 2, product requires conversion |
| 115 | 1, type mismatch | 2, product requires conversion |

AC-2: Require the isolated valid, dependent and capture-sensitive conversions,
the bounded proofs and the differential results above. The declines are
prerequisite controls, not successful decisions.
Test: `cargo test --locked --lib kernel::eta && bash scripts/check-proof.sh && bash scripts/check-eta.sh "$HEAD" "$ARCHIVE"`

AC-3: Before constant support, the eta-only 493-input pair was unchanged:
28 good accepted, 15 bad invalid, 4 bad malformed, 230 good and 216 bad
declined. Zero gained or lost decisions, wrong decisions or errors.
This is **not** independent integrated evidence. Keep
the draft on hold for CI, review and independent same-revision paired Arena
and full Mathlib reports. Require no wrong or lost decisions, crashes,
timeouts or other errors; count only checked decisions as gains. Full
Mathlib was not available here.
Test: `python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"` and the Factory independent paired cb9adefe and full Mathlib verification on the integrated revision.
