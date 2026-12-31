# Checked head beta (LEAN-23)

`src/kernel/beta.rs` pairs the inferred type vector with the body beneath
the remaining lambdas. In this fragment variables and sorts have singleton
types and no variable has function type. A lambda adds one domain without
changing that body. Thus an inferred vector of length `n + 1` represents
**exactly n lambdas** over a variable or sort in theorem inference.
[Definitions](definitions.md) additionally allow a product value: its
checked sort is available for comparison, but its body is `None`. This
marker survives contraction and cannot serve as an annotation or a beta
argument. The spine argument does not extend to arbitrary function-typed
constants or neutral heads.

Application consumes the outermost lambda. `context::apply` first checks
the entire argument type, then substitutes in the codomain. If its returned
length is `m`, `context::instantiate` also substitutes in the body at depth
`m - 1`. This includes proof bodies; only the codomain forbids substituting
a proof for a type. An unused argument still requires typing. There is no
second traversal to normalize it, and no lift unless the binder occurs.
Inference tracks the body without rewriting the arena.

An application in a binder annotation must infer a singleton sort; one in
the conclusion must infer exactly `[Sort(0)]`. Both use the resulting body
in the same context. Computed annotations inside inference use explicit
frames. Traversal descends only to earlier arena IDs. To bound repeated work
on shared applications, each declaration has 4,000,000 units: one per visited
application plus the function vector length at contraction. Exhaustion
declines; this is not a bound on total memory or time.

## Implementation proof

For arbitrary function and argument vectors of lengths 0–4 and 0–2,
arbitrary optional bodies and a fresh budget, `kernel::beta::checked_head_step`
checks production `Inferred::apply` against the [separately checked codomain
operation](soundness.md#application_and_substitution) and an independent
body equation using a `u128` lift. A missing argument body always fails;
a missing function body remains absent on success. The harness checks both
cases and the truncated vector, body and singleton-sort test, with
covers for mismatch, lift under two binders, an unused overflowing
replacement, sort insertion and overflow. Unwind bound 6. This does not
establish the spine invariant for the entire traversal or prove general
definitional equality.

## Release stdin

`tests/fixtures/beta.ndjson` is a hand-constructed 3.2.0 stream for
`∀ P Q : Prop, P → (fun X Y : Prop => X) P Q`, proved by returning the
hypothesis. Changing both hypothesis annotations from `P` to `Q` would pass
if substitution captured the first argument. Put the [pinned Lean
v4.38.0-rc1](../tests/fixtures/README.md) toolchain's `bin` on `PATH`.
The replay checks the revision of `lean` beside `leanchecker-paranoid`.
Set `BASE` to a locked release executable from `e795b0b76a86`.

```sh
cargo build --release --locked
HEAD_BIN=${CARGO_TARGET_DIR:-target}/release/leanfish
ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
bash scripts/check-beta.sh "$HEAD_BIN" "$ARCHIVE"
python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD_BIN"
```

R-295 replayed the provider merge `65cfd5bd9c43` (including `e795b0b76a86`)
against Lean `4b0b4e960f45`. `scripts/check-proof.sh` passed all 11 bounded
harnesses and 37 covers, including the beta and recursive field checks.
Exit 0 accepts, 1 rejects and 2 declines.

| Input | Lean | Base | Merge | Merge result |
| --- | ---: | ---: | ---: | --- |
| Isolated `beta.ndjson` | 0 | 2 | 0 | Checked proof of `P` |
| Capture mutation | 1 | 2 | 1 | Proof of `Q` does not prove `P` |
| `006_betaReduction` | 0 | 2 | 2 | First `const`, `ie=6` |
| `007_betaReduction2` | 0 | 2 | 2 | First `const`, `ie=7` |
| `008_forallSortWhnf` | 0 | 2 | 2 | First `const`, `ie=8` |
| `009_forallSortBad` | 1 | 2 | 2 | First `const`, `ie=8` |

Both builds decline the tutorials before beta. On the merge each prefix
through the leading definition checks, then adding the constant yields
`unsupported: expression`. Constant lookup and unfolding remain prerequisites;
006–007 also use a product argument. The two isolated decisions are **not
Arena gains**.

The local cb9adefe pair had 28/258 valid accepts, 19/235 invalid rejections
and 446 declines on each build. All 493 outcomes matched: zero gains, losses,
wrong decisions or errors. Of 436 expression declines, the first unsupported
form was `const` in 433 and `letE` in three. This sample excludes nine large
valid cases and full Mathlib. Per P-1154, retain HOLD for independent paired
cb9adefe and full Mathlib measurements, CI and independent review on the
published integrated snapshot. P-843 measured the older head, not this merge.

AC-1: Check capture, typed unused operands, scope, computed annotations,
arguments and termination. Test: `cargo test --locked --test cli beta::`

AC-2: Match Lean on the isolated pair, report blocked tutorials separately
and verify both substitution steps. Test: `bash scripts/check-beta.sh "$HEAD_BIN" "$ARCHIVE" && bash scripts/check-proof.sh`

AC-3: Require CI, review and independent matched-revision public and Mathlib
pairs without wrong decisions, losses or errors. Test: `python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD_BIN"` and Factory's independent integrated Mathlib replay
