# Checked definition heads (LEAN-26)

**Prerequisite only.** Base `a34c43517832` already checks the isolated
sort alias pair through [product conversion](products.md). Its `whnf` in
`src/kernel/product/conversion.rs` handles aliases and checked definition
bodies independently of `Prefix::unfold`. The delta module is compiled for
tests and Kani only. It adds no axiom or production acceptance path.

## Rule and handoff

`kernel::delta::Prefix::unfold` takes one constant head at a time. Given a
checked prefix of length `n`, a reference to `c.{ls}` may expose the body of
`c` at ordinal `i` only if the lookup succeeded under the same name, `i < n`,
the argument count matches, and a transparent body is available. The body
callback runs inside the simultaneous substitution of `ls` for the declaration
parameters and receives prefix `i`. This strict decrease excludes a cycle of
definition heads. It is not a termination proof for arbitrary reduction.

If integrating this step into the existing reduction loop:

1. Project `Checked` from the single committed environment, **not** from a
   decoded record. Ordinals are zero-based commit positions, not name or
   expression IDs. Publish `Some(value)` only after LEAN-14 validates a safe,
   nonrecursive definition in the previous prefix. Never expose an opaque
   declaration, axiom or theorem body. `Ok(None)` means stuck, not equal.
   The caller still has to check the reference's type and levels. Missing
   prerequisites must decline before lookup; `None` as input means a genuinely
   absent name in a complete prefix.
2. Keep the delegation in `src/level/delta.rs` to LEAN-12's
   `Scope::with_arguments`. It normalizes actuals in the caller, uses fresh
   callee memoization and shares the sort interner and budget. Return a scoped
   result, not a raw body ID to be interpreted in the caller.
3. Reduce the closed body in an empty term context. LEAN-23 keeps the
   application spine, caller argument scopes and operand validation. Do not
   apply the body's reduced prefix to the caller's arguments. Bound reduction
   work and decline unsupported heads; do not equate stuck expressions.

## Evidence and limits

AC-1: `kernel::delta::checked_delta_step` checks the same `unfold` function
with arbitrary names, ordinals, prefix lengths, optional `u32` body handles
and zero to two formals and actuals. It proves exact slice forwarding, gating
of substitution and body access (including failed instantiation), strict prefix
descent and result propagation. The scope is a probe, not a proof of level
normalization, environment construction, body typing or end-to-end conversion.
Rust tests exercise the real level evaluator, including swapped parameters,
shadowing, unbound actuals, arity errors, stuck heads and a two-node cycle.
The CLI test requires rejection of a missing level and a self-reference,
acceptance of the valid alias and a type mismatch for the mutated instance.
Test: `cargo test --locked delta && bash scripts/check-proof.sh`

AC-2: `tests/fixtures/delta.ndjson` is a synthetic 3.2.0 encoding of
`tests/fixtures/Delta.lean`, not exporter output. `Sort u` has type
`Sort (u + 1)`, which `deltaSort.{u + 1}` unfolds to. Changing only the
actual from level 2 to 1 yields `deltaSort.{u}`, which is too small.
With the pinned Lean v4.38.0-rc1 `leanchecker-paranoid` on PATH, compare the
same exports against Lean and the locked release binary. The replay also
checks the five frozen perf inputs. Omit `--blocked` to require acceptance
and typing rejection on the isolated pair. In local replay
Lean accepted the valid alias and three valid perf exports. For the invalid
companions the replay requires exit 1 and a kernel declaration type mismatch
naming `deltaUse`, `loop_unfolded_once_bad` or `unfold_before_literal_bad`,
respectively. A parser error does not count as a rejection. The locked release
checker agreed on the isolated pair and declined all five perf inputs.
The script checks `lean --githash` next to the
resolved `leanchecker-paranoid`, not a separate `lean` on `PATH`.

If the Ubuntu reviewer image lacks `elan`, run this from the repository
root to provision it under the ignored build directory without `sudo`:

```sh
mkdir -p target/lean-tools
(cd target/lean-tools && apt download elan && dpkg-deb -x elan_*.deb .)
export ELAN_HOME="$PWD/target/lean-tools/elan"
export PATH="$PWD/target/lean-tools/usr/bin:$PATH"
```

With `elan` available, expose the pinned toolchain in the same shell:

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.38.0-rc1
elan toolchain install "$ELAN_TOOLCHAIN"
export PATH="$(dirname "$(elan which lean)"):$PATH"
```

From the repository root set:

```sh
cargo build --release --locked
head=${CARGO_TARGET_DIR:-target}/release/leanfish
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
```

Test: `python3 scripts/check-delta.py "$head" "$archive"`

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

AC-3: Provider merge `5049cfc6f9ec` combines `fdd456a07f6f` with main
`a34c43517832`. Both proof scripts differ from main only by the registration
of `checked_delta_step`. The LEAN-65 proof snapshot and concurrency checks
and LEAN-66 replay guards are intact. Local locked release replay against
`a34c43517832` (P-10455) matches all 493
downloadable cases, including decline reasons: 172/258 valid accepted,
157/235 invalid rejected (128 invalid, 29 malformed), 164 declines, zero
gains, losses, wrong decisions or errors. The 19 decisions recovered on
`fdd456a07f6f` (P-10164) are not new decisions from delta.
`args-before-unfold` stops at `unsupported: scoped product limit`; both
`loop-unfolded-once` and both `unfold-before-literal` inputs stop at
`unsupported: positive natural recursor`.

On this refresh `bash scripts/test-kani-setup.sh` passed the concurrency
regression and all 63 distinct harnesses with 176/176 covers in one run.
`checked_delta_step` passed 309 checks and five covers. No proof bounds or
timeouts changed. `bash scripts/test-replay-inputs.sh` also passed, checking
that the same ordered inputs reach both builds, including the one using a
separate manifest.

Local replay excludes nine large cases and full Mathlib. Keep AC-3 open
until independent replay (including full Mathlib), hosted CI and review
pass on the published revision. Repeat the pinned Lean checks after each
refresh. Hosted `check` requires `scripts/check-proof.sh` via
`scripts/test-kani-setup.sh`. `bash scripts/test-kani-concurrency.sh` checks
that both runs invoke `checked_delta_step` and the natural literal harnesses;
it checks registration, not proof success. With `base` and `head` the paired
release binaries and `mathlib` the operator's full export, require no wrong
decisions, lost decisions or errors. A decline is not a gain.

```sh
paired_delta() {
    python3 scripts/check-arena.py "$archive" "$base" "$head" || return 1
    previous=2
    for binary in "$base" "$head"; do
        status=0
        timeout 1800 env -i "$binary" < "$mathlib" || status=$?
        case "$previous:$status" in
            2:2|2:0|0:0) previous=$status ;;
            *) return 1 ;;
        esac
    done
}
```

Test: `paired_delta`
