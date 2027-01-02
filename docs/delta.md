# Checked definition heads (LEAN-26)

**Prerequisite only.** Main already checks the isolated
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

**Provider refresh.** Merge `14f58c66e60a` combines `592092a121d6` with
`1947f6399e5b` (including LEAN-41 and LEAN-80). The ancestry check below
passes for this base. Comparing the expanded proof commands gives the exact
parent union: 75 + 76 − 74 shared = 77. Main contributes `eligible_positions`
and `nested_spines`; this branch adds only `kernel::delta::checked_delta_step`
to main's runner. No proof bounds, timeouts or solver settings changed.

`bash scripts/test-kani-concurrency.sh` requires at least 77 distinct commands
per run and checks both nested commands against `examples/nested/rules.rs`.
Removing `lookup_selection_and_lift` fails the floor. Renaming either nested
proof or `checked_delta_step` fails even with 77 commands. This tests
registration, not proof success.

Local `bash scripts/test-kani-setup.sh` on the refreshed tree verified all
77 harnesses in one uninterrupted run with 225/225 covers, excluding the
mock runner output. `checked_delta_step` passed 309 checks with five covers;
`eligible_positions` and `nested_spines` satisfied three and four covers
respectively. This is not hosted CI.

**Local replay.** Locked release builds of `1947f6399e5b` and the refreshed
tree matched on all 493 public cb9adefe cases, including decline reasons:
175/258 valid accepted, 157/235 invalid rejected (128 invalid, 29 malformed),
161 declines, zero gains, losses, wrong decisions or errors. Pinned Lean and
both builds accepted `055_reduceCtorParam`, `118_reduceCtorParamRefl` and
`119_reduceCtorParamRefl2`. The refreshed checker agreed with Lean on both
isolated pairs. `args-before-unfold` still hit the scoped product limit; the
`loop-unfolded-once` and `unfold-before-literal` pairs still declined on
positive natural recursion. **No fully checked gain is attributed to delta.**

**Historical results.** Merge `0833fa620fee` had a 74-command floor, 74 local
proof successes across separate runs (F-1481) and 172 valid acceptances.
The three lost acceptances in P-11895 were recovered on `592092a121d6`.
That revision had 75 local proofs and 218/218 covers (P-12169). P-12184 and
P-12230 independently confirmed 332 correct decisions, 161 declines, no
gains, losses, wrong decisions or errors, and unchanged Mathlib decline.
Those comparisons were between separate tips, not the refreshed merge.

**Outstanding verification.** Per P-12277, require pinned Lean differentials,
independent paired replay of the 493 cases and full Mathlib, uninterrupted
hosted `bash scripts/test-kani-setup.sh`, CI and independent review on the
same published integrated revision. Local replay excludes full Mathlib and
nine omitted large valid cases. If main moves, refresh and remeasure.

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
