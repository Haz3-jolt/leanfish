# Checked head beta reduction

In `(fun X Y : Prop => X) P Q`, substituting `P` for `X` must leave it
pointing past the binder for `Y`. Otherwise the second application returns
`Q` instead of `P`. The simple checker can do this substitution as it
checks the application, without first normalizing the whole term.

[`Inferred`](../src/kernel/beta.rs) pairs the inferred type vector with an optional body.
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

From the repository root, check capture, unused operands, computed
annotations, scope and the work limit. The last command compares the
fixtures with Lean, without an Arena download.

```sh
cargo test --locked --test cli beta::
cargo test --locked --lib pending_applications_charge_shared_spines_before_visiting_arguments
cargo build --release --locked
bash scripts/check-beta.sh target/release/leanfish --fixtures
```

For the [implementation proofs](soundness.md#machine-checked-obligations),
run `bash scripts/test-kani-setup.sh` followed by
`bash scripts/test-application-and-substitution.sh`. The setup test checks
the proof runner snapshot, including all four beta commands and the separate
`decimal_comparison` command, before running the proofs.

## Compare two revisions

Use the [frozen archive and checksum](performance.md#local-arena-replay)
and set `ARCHIVE` to its path. Set `BASE_REV` and `HEAD_REV` to full commit
IDs available locally. Run this from the repository root. It builds both
revisions separately and uses the current scripts and fixtures for both.
The beta script allows a tutorial decline, so read its output as well as
its status. A decline isn't agreement with Lean.

```bash
set -euo pipefail
git merge-base --is-ancestor "$BASE_REV" "$HEAD_REV"
printf 'base=%s head=%s\n' "$BASE_REV" "$HEAD_REV"
mkdir -p target
pair=$(mktemp -d target/beta.XXXXXXXX)
for revision in "$BASE_REV" "$HEAD_REV"; do
    mkdir "$pair/$revision"
    git archive "$revision" | tar -x -C "$pair/$revision"
    cargo build --locked --release --bin leanfish \
        --manifest-path "$pair/$revision/Cargo.toml" --target-dir "$pair/$revision/target"
    bash scripts/check-beta.sh "$pair/$revision/target/release/leanfish" "$ARCHIVE"
done
python3 scripts/check-arena.py "$ARCHIVE" \
    "$pair/$BASE_REV/target/release/leanfish" "$pair/$HEAD_REV/target/release/leanfish"
```

For a proposed change, check that the published base and head still match
the pins before and after the run. Ancestry alone doesn't establish that
the tested merge was published. Require CI (including proofs and the pinned
Lean comparison), independent review and independent replays of the archive
and full Mathlib on that pair. Report Mathlib separately. Check for losses,
wrong decisions and errors. Repeat if either revision changes.

## Historical comparisons

These local comparisons aren't official results. Both use `cb9adefe`
(258 good and 235 bad inputs, excluding nine large valid cases and full
Mathlib) and Lean `4b0b4e960f45`. Exit 0 accepts, 1 rejects and 2 declines.
The merge commits are in the history of pull request 21, not the squash on
`main`. Resolve the IDs with `git rev-parse` in a checkout with that history.

For `edc9e216395f` versus `86a1766ce849` (merge `cc199eaa3a23` with
proof changes), the comparison above matched Lean on both isolated pairs
(0/1 each) and tutorials 006–009 (0/0/0/1). All 493 public outcomes agreed:
177 accepted, 129 invalid, 29 malformed, 158 unsupported. Both already
decided `nat-log2-not-native`, `nat-log2-not-native-bad` and `nat-lit-ble`
(0/1/0). These aren't beta gains.

### Before shared conversion

Compare `69dfb2566ac5` with `ed2f3252c951`, its merge into `71dacf56d88d`.
For this older pair, run the archive comparison without the `check-beta.sh`
line: the base declined all six isolated inputs, which would stop that
script on the first fixture. The merge and Lean agreed on all three pairs:

- `beta.ndjson` proved `P`. The capture mutation returned a proof of `Q`
  instead and failed.
- `Switch.on` selected `Q` in an annotation. `Switch.off` selected `P`
  instead and failed.
- The computed `unpack` branch annotation checked along with its payload.
  Substituting a value for the type caused an argument type mismatch.

Both builds declined the definition result at `ie=10` in tutorials
`006_betaReduction` and `007_betaReduction2` and the product domain at
`ie=11` in `008_forallSortWhnf` and `009_forallSortBad`. Lean accepted
the first three and rejected the last.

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
body for beta reduction. In additional CLI pairs, Lean and the merge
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
