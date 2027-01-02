# Checked head beta (LEAN-23)

`src/kernel/beta.rs` pairs the inferred type vector with an optional body.
When present, the body is a variable, sort or checked proposition arrow
beneath exactly `ty.len() - 1` lambdas. A lambda adds a domain without
changing that body. The converse does not hold: a function type does not
imply a lambda. Ordinary constant signatures and variables of arrow type have
no tracked body. A saturated, checked recursor may supply a selected variable.
Expanding an arrow result also clears the body, since
the extra domain is not a syntactic binder. [Definitions](definitions.md)
can check a product value's sort without representing its body.

`context::apply` first checks
the entire argument type, then substitutes in the codomain. If its returned
length is `m` and a body is present, `context::instantiate` consumes the
outermost lambda by substituting in the body at depth `m - 1`. A replacement
arrow lifts both endpoints. Only singleton arguments can supply a replacement:
the body under a lambda does not stand for the entire argument. A missing
body for a matching `Sort` argument declines. A neutral proof can be used by
type alone; if substituted for the body variable, the result has no tracked
body either. An unused argument still requires typing. There is no
second traversal to normalize it, and no lift unless the binder occurs.
Inference tracks the body without rewriting the arena.

An application in a theorem domain or lambda annotation must infer a singleton
sort; one in the conclusion must infer exactly `[Sort(0)]`. Both require a
tracked body in the same context. Computed annotations inside inference use explicit
frames. Traversal descends only to earlier arena IDs. To bound repeated work
on shared applications, each declaration has 4,000,000 units: one per visited
application plus the inferred function vector length before saving it to
visit the argument. Right-nested applications can retain many copies of a
shared lambda spine before the first contraction. Each copy is charged
once, not again at contraction. Exhaustion declines this walk; this is not a
bound on total memory or time. Where the format allows it, any decline retries
the complete declaration through [shared inference](products.md), including
when the simple walk lacks a computed type body. Invalid results do not retry.

Like a syntactic domain, a computed annotation opens a fresh binder prefix
for the recursor cache. `computed_annotation_opens_a_fresh_recursor_scope`
uses the same `Switch.rec` expression in an annotation and its lambda body.
Index zero changes from a proposition to a proof, so the second application
must fail even though the arena IDs match. Removing the major premise in
`enumeration_preserves_pending_beta_and_annotation` now reaches shared
inference, which rejects the resulting function where a proposition is required.

`pending_applications_charge_shared_spines_before_visiting_arguments`
uses eight pending applications of the same 64-binder lambda. At 527 units
the checker declines before visiting the innermost argument. At 528 units
it reports the unbound variable, or, with that variable in scope, checks
the inner contraction and rejects the outer argument type mismatch.

## Implementation proof

For arbitrary function and argument vectors of lengths 0–4 and 0–2,
and arbitrary optional bodies, the `kernel::beta::checked_head_step`
harnesses check production `Inferred::apply` against the [separately checked codomain
operation](soundness.md#application_and_substitution) and an independent
body equation using a `u128` lift. A missing function body remains absent
on success. `checked_head_step_short` covers lengths 0 and 1 separately
and asserts that both `context::apply` and `Inferred::apply` reject every
such call. The other three harnesses check lengths 2, 3 and 4 respectively,
each at the same 120-second, 4 GiB limit. They check the argument restrictions, truncated vector,
body and singleton-sort test before any result expansion, with covers for
mismatch, missing bodies, lift under two binders, an unused overflowing
replacement, sort and arrow insertion and overflow. Unwind bound 6. This does not
establish the spine invariant for the entire traversal or prove general
definitional equality.

Run `bash scripts/test-kani-setup.sh` uninterrupted. Require six covers for
`application_and_substitution`, two for the short partition and eight for
each remaining head step. Pending-frame budgeting and preservation of outer frames
during enumeration reduction are Rust regression tests, not Kani claims.

## Release stdin

`tests/fixtures/beta.ndjson` is a hand-constructed 3.2.0 stream for
`∀ P Q : Prop, P → (fun X Y : Prop => X) P Q`, proved by returning the
hypothesis. Changing both hypothesis annotations from `P` to `Q` would pass
if substitution captured the first argument. Put the [pinned Lean
v4.38.0-rc1](../tests/fixtures/README.md) toolchain's `bin` on `PATH`.
The replay checks the revision of `lean` beside `leanchecker-paranoid`.
CI runs both isolated pairs with `--fixtures` on each revision. The archive
replay runs those pairs first, then tutorials 006–009.

For qualification, use a clean checkout with current remote refs. The setup
test checks the proof runner snapshot, including all four beta commands and
the separate `decimal_comparison` command, before running the proofs. Pin the
full `BASE_REV` and `HEAD_REV` from the independent measurement request and
set `BASE` to a separate locked release executable built from `BASE_REV`.
Check both ancestry and publication: a provider merge can contain current
main while C-21 still points to its stale first parent. Repeat `verify_pair`
with refreshed refs and the **same pins** when collecting the final results.

```bash
set -euo pipefail
verify_pair() {
    test "$(git rev-parse origin/main)" = "$BASE_REV"
    test "$(git rev-parse HEAD)" = "$HEAD_REV"
    git merge-base --is-ancestor "$BASE_REV" "$HEAD_REV"
    test "$(git rev-parse origin/factory/lean-23)" = "$HEAD_REV"
    test "$(factory change status C-21 | jq -er .head_sha)" = "$HEAD_REV"
    git diff --quiet HEAD
}
verify_pair
printf 'base=%s head=%s\n' "$BASE_REV" "$HEAD_REV"
bash scripts/test-kani-setup.sh
bash scripts/test-application-and-substitution.sh
cargo build --release --locked
HEAD_BIN=${CARGO_TARGET_DIR:-target}/release/leanfish
ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
bash scripts/check-beta.sh "$BASE" "$ARCHIVE"
bash scripts/check-beta.sh "$HEAD_BIN" "$ARCHIVE"
python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD_BIN"
verify_pair
```

R-1882 compared `edc9e216395f` locally with the provider merge `cc199eaa3a23`
plus proof-only changes. Both locked builds agree with pinned Lean on the
isolated pairs (0/1 each), tutorials 006–009 (0/0/0/1) and the three cases
lost in P-12974: `nat-log2-not-native`, `nat-log2-not-native-bad` and
`nat-lit-ble` (0/1/0). All 493 public outcomes agree: 177 accepted, 129
invalid, 29 malformed, 158 unsupported. Restoring LEAN-70 is not a beta
gain. This pair does not cover the later base `5f3533e4` in P-13168 or
full Mathlib and does not qualify the published revision.

### Historical baseline

The historical results below are from R-933, comparing `69dfb2566ac5`
with its merge into `71dacf56d88d`.
The reference is Lean `4b0b4e960f45`.
Exit 0 accepts, 1 rejects and 2 declines.

| Input | Lean | Base | Merge | Merge result |
| --- | ---: | ---: | ---: | --- |
| Isolated `beta.ndjson` | 0 | 2 | 0 | Checked proof of `P` |
| Capture mutation | 1 | 2 | 1 | Proof of `Q` does not prove `P` |
| `Switch.on` in a beta annotation | 0 | 2 | 0 | Selected `Q` |
| `Switch.off` mutation | 1 | 2 | 1 | Selected `P` instead of `Q` |
| Computed `unpack` branch annotation | 0 | 2 | 0 | Checked branch and payload |
| Value instead of type in annotation | 1 | 2 | 1 | Argument type mismatch |
| `006_betaReduction` | 0 | 2 | 2 | Definition result `ie=10` |
| `007_betaReduction2` | 0 | 2 | 2 | Definition result `ie=10` |
| `008_forallSortWhnf` | 0 | 2 | 2 | Product domain `ie=11` |
| `009_forallSortBad` | 1 | 2 | 2 | Product domain `ie=11` |

`enumeration_preserves_pending_beta_and_annotation` appends the synthetic
`beta-enumeration.ndjson` suffix to `enumeration.ndjson`. The definition
expects `∀ P Q : Prop, Q → Q`. Its last lambda binds a proof of
`(fun X : Prop => X) (Switch.rec (fun _ => Prop) P Q Switch.on)` and returns it.
Enumeration reduction must leave both the pending beta application and the
annotation frame intact. Removing the major premise declines rather than
consuming a surrounding frame. Neither parent decides the on/off pair:
`71dacf56d88d` declines the group size and the base declines the annotation.

Both builds check the tutorial prefixes up to the last declaration, then
decline `application in a type`. The applications require unfolding checked
constants; 006–007 also use a product argument. The isolated decisions
are **not Arena gains**. `structure_minor_checks_computed_annotation` changes
the branch domain of `unpack` to `(fun X : Type u => X) α` or substitutes
`value : α` for `α`. The recursor checks both operand types but supplies no
body for beta reduction. In earlier CLI pairs (R-630), Lean and the merge
agree on arrow capture and unused neutral proof arguments (0/1 each). A
constant applied in a goal requires unfolding (Lean 0, merge 2); both reject
its ill-typed operand mutation.

The local cb9adefe pair had 43/258 valid accepts, 57/235 invalid rejections
(28 malformed, 29 invalid) and 393 declines on each build. All 493 decisions
matched: zero gains, losses, wrong decisions or errors. Only tutorials
099 and 100 changed decline reason, from `application in a type` to
`computed type argument`. Relative to `71dacf56d88d`, the merge restores
10 accepts and 13 rejections previously blocked at group size or structure
shape. These recoveries are already present on the pinned base.
This sample excludes nine large valid cases and full Mathlib.
Per P-6049, retain HOLD for independent paired cb9adefe and full Mathlib
measurements, CI and independent review on the same published revision.
The local comparison uses the pinned merge parent, not the later `26a35317856e`.

## Acceptance checks

AC-1: Check capture, typed unused operands, scope, computed annotations,
arguments and termination. Tests: `cargo test --locked --test cli beta::`
and `cargo test --locked --lib pending_applications_charge_shared_spines_before_visiting_arguments`

AC-2: Match Lean on the isolated pair, report tutorial decisions separately
and verify both substitution steps. Test: `bash scripts/check-beta.sh "$HEAD_BIN" "$ARCHIVE" && bash scripts/check-proof.sh`

AC-3: Require CI (including the combined proofs and pinned Lean replay) and
independent review on `HEAD_REV`. Factory must independently compare both
cb9adefe and full Mathlib on that same pair without wrong decisions, losses
or errors. If the base or published head changes, repeat qualification;
matching local verdicts alone do not qualify a new pair.
Test: the [guarded release pair](#release-stdin), including the proof-runner
snapshot regression and public comparison, plus Factory's independent full
Mathlib replay.
