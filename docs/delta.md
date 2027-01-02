# Checked definition heads (LEAN-26)

**Prerequisite only.** Base `663afe97ffb5` already checks the isolated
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

## AC-3: Integration evidence (open)

Provider merge `0833fa620fee` combines `7e63ca98c7e8` with `663afe97ffb5`
(LEAN-34). Its proof commands are the exact parent union: 72 + 73 − 71 shared
= 74. The only addition to the second parent's runner is `checked_delta_step`.
`bash scripts/test-kani-concurrency.sh` now requires at least 74 distinct
commands per run. Removing `lookup_selection_and_lift` passed the inherited
72-command floor but fails this one. Renaming `safety_permissions`,
`safe_prefix_publication` or `checked_delta_step` also fails at unchanged
count. These checks establish registration, not proof success. No solver,
timeout or proof bound changed.

Local `bash scripts/test-kani-setup.sh` verified 68 harnesses, including both
safety proofs and `checked_delta_step` (309 checks and five covers), then
timed out at `strictly_positive_function_fields` (exit 124, F-1481). The six
remaining commands passed separately at the same limits: 74 distinct proofs
and 214/214 covers **across runs only**. `bash scripts/test-complete-signature.sh`
also passed three times with 3/3 covers each. The uninterrupted gate remains open.

Local locked release replay against `663afe97ffb5` matched all 493 public
cb9adefe cases, including decline reasons: 172/258 valid accepted, 157/235
invalid rejected (128 invalid, 29 malformed), 164 declines, no gains, losses,
wrong decisions or errors. Both isolated pairs agreed with pinned Lean.
`args-before-unfold` hit the scoped product limit; both `loop-unfolded-once`
and both `unfold-before-literal` inputs declined on positive natural recursion.
The four frozen unsafe/partial cases in `scripts/check-safety.py` still
declined on definition safety. Local replay excludes full Mathlib and nine
large valid cases. **No fully checked gain is attributed to delta.**

**Historical results.** The 67-command floor belonged to `b186036e0353`.
The 72 local successes on `7e63ca98c7e8` (P-11783) came from separate runs,
not an uninterrupted hosted pass. P-11793 found parity between that head
and `663afe97ffb5`, not their merge.

**Outstanding verification.** P-11895 compared `7e63ca98c7e8` with newer
main `35f6812faa23`: three lost valid acceptances (172 vs 175), no gains,
wrong decisions or errors, and unchanged Mathlib decline. Pinned Lean accepts
`055_reduceCtorParam`, `118_reduceCtorParamRefl` and `119_reduceCtorParamRefl2`;
both local builds above declined all three on nested recursive occurrence.
This does not isolate a delta regression. Per P-11908, refresh through the
provider against current main and verify recovery of all three. Require the
pinned differentials, independent paired replay including full Mathlib,
uninterrupted hosted `bash scripts/test-kani-setup.sh`, CI and independent
review on the same published revision. Nine omitted cases remain unassessed.

With `origin/main` current and the published head checked out, use `base`
and `head` built with `cargo build --release --locked` from those revisions
respectively, and `mathlib` set to the operator's full export. Require no
wrong decisions, lost decisions or errors. A decline is not a gain.

```sh
paired_delta() {
    git merge-base --is-ancestor origin/main HEAD || return 1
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
