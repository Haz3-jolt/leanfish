# Checked definition heads (LEAN-26)

**Prerequisite only.** Base `69dfb2566ac5` checks the first definition in
both isolated exports and publishes its signature, not its body or commit
ordinal. It resolves the constant and checks its universe arguments, but
`kernel::type_head` declines both exports with `constant in a type`. The
delta module is compiled for tests and Kani only. No additional axiom or
acceptance path is enabled.

## Rule and handoff

`kernel::delta::Prefix::unfold` takes one constant head at a time. Given a
checked prefix of length `n`, a reference to `c.{ls}` may expose the body of
`c` at ordinal `i` only if the lookup succeeded under the same name, `i < n`,
the argument count matches, and a transparent body is available. The body
callback runs inside the simultaneous substitution of `ls` for the declaration
parameters and receives prefix `i`. This strict decrease excludes a cycle of
definition heads. It is not a termination proof for arbitrary reduction.

For integration:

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
The CLI test also requires rejection of a missing level and a self-reference
before the unsupported conversion step.
Test: `cargo test --locked delta && bash scripts/check-proof.sh`

AC-2: `tests/fixtures/delta.ndjson` is a synthetic 3.2.0 encoding of
`tests/fixtures/Delta.lean`, not exporter output. `Sort u` has type
`Sort (u + 1)`, which `deltaSort.{u + 1}` unfolds to. Changing only the
actual from level 2 to 1 yields `deltaSort.{u}`, which is too small.
With the pinned Lean v4.38.0-rc1 `leanchecker-paranoid` on PATH, compare the
same exports against Lean and the locked release binary. The replay also
checks the five frozen perf inputs. Use `--blocked` on this base; omit it
after integration to require actual acceptance and typing rejection on the
isolated pair, and update `tests/cli/delta.rs` accordingly. In local replay
Lean accepted the valid alias and three valid perf exports. For the invalid
companions the replay requires exit 1 and a kernel declaration type mismatch
naming `deltaUse`, `loop_unfolded_once_bad` or `unfold_before_literal_bad`,
respectively. A parser error does not count as a rejection. The locked release
checker declined all seven. The script checks `lean --githash` next to the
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

Test: `python3 scripts/check-delta.py --blocked "$head" "$archive"`

On reviewed revision `998496f9606d`, the pinned replay recorded four Lean
accepts, the three named type mismatches and seven leanfish declines
(LEAN-26 P-5134). Factory C-20 changed from pending to passing at event
15819 on that revision (P-5141). The hosted `check` job runs the full
`scripts/check-proof.sh` suite via `scripts/test-kani-setup.sh`, including
`checked_delta_step`. The seven-input Lean replay is separate from CI;
repeat both checks after a refresh.

AC-3: The local locked release pair versus `69dfb2566ac5` is unchanged on all 493
downloadable cases: 43/258 valid accepted, 57/235 invalid rejected, 393 declines,
zero gains, losses, wrong decisions or errors. Both accept `renovation/066_PBox`
and `perf/level-max-imax`;
`bash scripts/check-wide.sh "$archive"` also checks its invalid mutation against
Lean. Both `loop-unfolded-once` inputs stop at `unsupported: structure formation or field`;
`args-before-unfold` stops at `unsupported: constant in a type` and both
`unfold-before-literal` inputs stop at `unsupported: structure shape`.
None reaches delta conversion.
This does not measure the nine omitted large cases or Mathlib.
Require independent replay on the integrated revision,
including full Mathlib, CI and review. With `base` and `head` the paired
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
