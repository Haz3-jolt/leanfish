# Checked head beta (LEAN-23)

`src/kernel/beta.rs` pairs the inferred type vector with an optional body.
When present, the body is a variable, sort or checked proposition arrow
beneath exactly `ty.len() - 1` lambdas. A lambda adds a domain without
changing that body. The converse does not hold: a function type does not
imply a lambda. Earlier checked constants and variables of arrow type have
no tracked body. Expanding an arrow result also clears the body, since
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
once, not again at contraction. Exhaustion declines; this is not a bound
on total memory or time.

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
on success. The three harnesses partition function lengths (0–2, 3, 4) so
each has its own time limit. They check the argument restrictions, truncated vector,
body and singleton-sort test before any result expansion, with covers for
mismatch, missing bodies, lift under two binders, an unused overflowing
replacement, sort and arrow insertion and overflow. Unwind bound 6. This does not
establish the spine invariant for the entire traversal or prove general
definitional equality.

R-833 ran `bash scripts/test-kani-setup.sh` on the integrated checkout.
All 30 harnesses passed with 101/101 covers, including six for
`application_and_substitution`, eight per head step and five across
`strictly_positive_function_fields` and `occurrence::higher_order_ih_preserves_bindings`.
The pending-frame budget check is a Rust regression test, not a Kani claim.

## Release stdin

`tests/fixtures/beta.ndjson` is a hand-constructed 3.2.0 stream for
`∀ P Q : Prop, P → (fun X Y : Prop => X) P Q`, proved by returning the
hypothesis. Changing both hypothesis annotations from `P` to `Q` would pass
if substitution captured the first argument. Put the [pinned Lean
v4.38.0-rc1](../tests/fixtures/README.md) toolchain's `bin` on `PATH`.
The replay checks the revision of `lean` beside `leanchecker-paranoid`.
Set `BASE` to a locked release executable from `b37515c42d91`.

```sh
git merge-base --is-ancestor b37515c42d91 HEAD || exit 1
cargo build --release --locked
HEAD_BIN=${CARGO_TARGET_DIR:-target}/release/leanfish
ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
bash scripts/check-beta.sh "$HEAD_BIN" "$ARCHIVE"
python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD_BIN"
```

R-833 compared that base with the provider merge `491e1c192285`
(`6195277f9bff` plus `b37515c42d91`) including the pending-frame fix.
The reference is Lean `4b0b4e960f45`.
Exit 0 accepts, 1 rejects and 2 declines.

| Input | Lean | Base | Merge | Merge result |
| --- | ---: | ---: | ---: | --- |
| Isolated `beta.ndjson` | 0 | 2 | 0 | Checked proof of `P` |
| Capture mutation | 1 | 2 | 1 | Proof of `Q` does not prove `P` |
| Computed `unpack` branch annotation | 0 | 2 | 0 | Checked branch and payload |
| Value instead of type in annotation | 1 | 2 | 1 | Argument type mismatch |
| `006_betaReduction` | 0 | 2 | 2 | Definition result `ie=10` |
| `007_betaReduction2` | 0 | 2 | 2 | Definition result `ie=10` |
| `008_forallSortWhnf` | 0 | 2 | 2 | Product domain `ie=11` |
| `009_forallSortBad` | 1 | 2 | 2 | Product domain `ie=11` |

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

The local cb9adefe pair had 33/258 valid accepts, 44/235 invalid rejections
(23 malformed, 21 invalid) and 416 declines on each build. All 493 outcomes
matched: zero gains, losses, wrong decisions or errors. Both builds and Lean
accept `renovation/066_PBox` and `tutorial/044_natDef` and reject tutorials
116 and 117. Lean rejects the recursive occurrences, whereas both release
builds reject inconsistent recursor parameters. `05c0b6332cd0` declined
044, 116 and 117 at group size.
The [direct recursion checks](recursive.md) from the base recover all three;
they are not beta gains.
This sample excludes nine large valid cases and full Mathlib.
Per P-5258, retain HOLD for independent paired cb9adefe and full Mathlib
measurements, CI and independent review on the same published revision.
The comparison of `6195277f9bff` against `b37515c42d91` predates integration
and does not satisfy those gates.

AC-1: Check capture, typed unused operands, scope, computed annotations,
arguments and termination. Tests: `cargo test --locked --test cli beta::`
and `cargo test --locked --lib pending_applications_charge_shared_spines_before_visiting_arguments`

AC-2: Match Lean on the isolated pair, report blocked tutorials separately
and verify both substitution steps. Test: `bash scripts/check-beta.sh "$HEAD_BIN" "$ARCHIVE" && bash scripts/check-proof.sh`

AC-3: Require CI, review and independent matched-revision public and Mathlib
pairs without wrong decisions, losses or errors. Test: `python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD_BIN"` and Factory's independent integrated Mathlib replay
