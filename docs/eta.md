# Function eta

**Not in the release acceptance path.** The equation `(fun x => f x) = f`
requires care about types and bound variables. The [scoped product
checker](products.md) handles some function types, but it doesn't call
[`kernel::eta`](../src/kernel/eta.rs). That module is compiled only for tests
and Kani. No equality axiom or external verdict substitutes for conversion.

## Conversion contract

After head reduction, try `function_eta` for a lambda and a
variable or neutral application, in either order. `Ok(false)` means this
rule supplies no evidence, **not** that the terms are unequal. Propagate
errors, including unsupported premises. The scoped product checker
must provide `Conversion` before removing the module gate:

1. `infer_pi` checks each operand, including the lambda annotation and body,
   in the same context Γ. Return its inferred type in weak head form as a
   domain in Γ and a codomain **already under** the product binder. Return
   `None` only for a known non-product. Unresolved typing must decline.
2. `convertible` checks domains in Γ. Under one fresh binder of the first
   domain, check both codomains, then compare the lambda body against
   `(lift f) #0`. The codomains are not lifted again. The converter must
   restore the context, share a decreasing work budget across recursive calls
   and never assume the original pair. Proof irrelevance is a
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

## Reproduce the boundary

Use the [fixture toolchain](../tests/fixtures/README.md) with `lean`,
`leanexport` and `leanchecker-paranoid` from revision `4b0b4e96` on `PATH`.
Set `ARCHIVE` to `cb9adefe/lean-arena-tests.tar.gz`, build with
`cargo build --locked --release` and set `HEAD=${CARGO_TARGET_DIR:-target}/release/leanfish`.

The script exports the three theorems independently. To replay the rejected
source `BadEta.lean`, it changes the inner application in `etaOuter` from
`g y` to `g x` under the lambda (argument expression 5 → 6). The final
argument remains `#0`, so stripping a trailing application alone is unsound.
The frozen streams are unmodified.

Run `bash scripts/check-eta.sh "$HEAD" "$ARCHIVE"`. With the locked release
at `eef75463ee4932f5950d07bb4b23786732f87c82`:

- Lean accepts `etaPlain`, `etaDependent` and `etaOuter` and rejects the
  `etaCaptured` mutation. Leanfish declines all with `product requires conversion`.
- Lean accepts tutorials 113 and 114 and rejects 115. Leanfish declines
  the first two at an application in a type and the last at a constant in
  a scoped product.

These are controls for the boundary, not Leanfish decisions. Run
`cargo test --locked --lib kernel::eta` for the isolated rule and the
[proof runner](soundness.md#machine-checked-obligations) for its bounded checks.
