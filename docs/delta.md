# Unfolding a checked definition

If `A` is defined to be `Nat`, can a definition of type `A` return `1`?
Yes. The release checker can unfold `A` during [conversion](conversion.md).
[`whnf`](../src/kernel/product/conversion.rs) uses a body published by
[`check_records`](../src/lib.rs) after checking the definition. It doesn't
call [`Prefix::unfold`](../src/kernel/delta.rs), a separate model compiled
only for tests and Kani.

## Why the prefix shrinks

`kernel::delta::Prefix::unfold` takes one constant head at a time. Given a
checked prefix of length `n`, a reference to `c.{ls}` may expose the body of
`c` at ordinal `i` only if the lookup succeeded under the same name, `i < n`,
the argument count matches, and a transparent body is available. The body
callback runs inside the simultaneous substitution of `ls` for the declaration
parameters and receives prefix `i`. This strict decrease excludes a cycle of
definition heads. It is not a termination proof for arbitrary reduction.

Using the model in a reduction loop would require three safeguards:

1. Project `Checked` from the single committed environment, **not** from a
   decoded record. Ordinals are zero-based commit positions, not name or
   expression IDs. Publish `Some(value)` only after checking a safe,
   nonrecursive definition in the previous prefix. Never expose an opaque
   declaration, axiom or theorem body. `Ok(None)` means stuck, not equal.
   The caller still has to check the reference's type and levels. Missing
   prerequisites must decline before lookup; `None` as input means a genuinely
   absent name in a complete prefix.
2. Delegate as the [test adapter](../src/level/delta.rs) does to
   `Scope::with_arguments`. It normalizes actuals in the caller, uses fresh
   callee memoization and shares the sort interner and budget. Return a scoped
   result, not a raw body ID to be interpreted in the caller.
3. Reduce the closed body in an empty term context. Preserve the
   application spine, caller argument scopes and operand validation. Do not
   apply the body's reduced prefix to the caller's arguments. Bound reduction
   work and decline unsupported heads; do not equate stuck expressions.

## Evidence and limits

`kernel::delta::checked_delta_step` checks the model's `unfold` function
with arbitrary names, ordinals, prefix lengths, optional `u32` body handles
and zero to two formals and actuals (actual levels fixed at zero). It checks
exact slice forwarding, gating
of substitution and body access (including failed instantiation), strict prefix
descent and result propagation. The scope is a probe, not a proof of level
normalization, environment construction, body typing or end-to-end conversion.
Rust tests exercise the real level evaluator, including swapped parameters,
shadowing, unbound actuals, arity errors, stuck heads and a two-node cycle.
Run `cargo test --locked delta` for the model and [CLI tests](../tests/cli/delta.rs).
For the bounded proof, follow the [Kani instructions](../CONTRIBUTING.md#choose-additional-checks).

## Compare with Lean

[The fixture](../tests/fixtures/delta.ndjson) is a synthetic 3.2.0 encoding of
[`Delta.lean`](../tests/fixtures/Delta.lean), not exporter output. `Sort u` has type
`Sort (u + 1)`, which `deltaSort.{u + 1}` unfolds to. Changing only the
actual from level 2 to 1 yields `deltaSort.{u}`, which is too small.
The CLI tests also remove the required level and introduce a self-reference.
Both must be invalid.

With elan, Python 3.10 or newer and the [frozen archive](performance.md#local-arena-replay)
at `$ARCHIVE`, run the [comparison](../scripts/check-delta.py) from the
repository root. It checks the revision of `lean` beside `leanchecker-paranoid`.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.38.0-rc1
elan toolchain install "$ELAN_TOOLCHAIN"
export PATH="$(dirname "$(elan which lean)"):$PATH"
cargo build --release --locked
head=${CARGO_TARGET_DIR:-target}/release/leanfish
python3 scripts/check-delta.py "$head" "$ARCHIVE"
```

The script requires both checkers to accept the alias and reject the
mutation. For the five `perf` exports it also allows Leanfish to decline.
Lean must report a kernel type mismatch naming `deltaUse`,
`loop_unfolded_once_bad` or `unfold_before_literal_bad` on the respective
bad inputs. A parser error doesn't count.

The regression `delta_checks_natural_literal_against_type_alias` extends the
checked `naturals.ndjson` export. Both checkers accept the literal `1` at an
alias of `Nat`. Changing only the alias body to `Nat → Nat` must produce
`invalid: product type mismatch` in leanfish. With the pinned checker enabled,
Lean must exit 1 with `(kernel) declaration type mismatch, 'deltaLiteral'`.
This exercises existing production conversion, not the test-only `Prefix::unfold`.

```sh
LEANFISH_TEST_BIN="$head" LEANFISH_TEST_LEANCHECKER="$(command -v leanchecker-paranoid)" \
    cargo test --locked --test cli delta:: -- --nocapture
bash scripts/check-naturals.sh
```

## Comparing releases

The historical measurements at `4523f25508489cb81504771bee24d199a2d21982:docs/delta.md`
refer to earlier builds, not a current score. Follow the [paired replay
procedure](performance.md#comparing-revisions) with distinct base and
candidate binaries. Check the frozen archive and full Mathlib separately.
Report any lost decisions or errors. A later decline is still a decline.
