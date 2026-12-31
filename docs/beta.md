# Checked head beta (LEAN-23)

`src/kernel/beta.rs` pairs the inferred type vector with the body beneath
the remaining lambdas. In this fragment variables and sorts have singleton
types and no variable has function type. A lambda adds one domain without
changing that body. Thus an inferred vector of length `n + 1` represents
**exactly n lambdas** over a variable or sort. This argument does not
extend to arbitrary function-typed constants or neutral heads.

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
on shared applications, each theorem has 4,000,000 units: one per visited
application plus the function vector length at contraction. Exhaustion
declines; this is not a bound on total memory or time.

## Implementation proof

For arbitrary function and argument vectors of lengths 0–4 and 0–2,
arbitrary bodies and a fresh budget, `kernel::beta::checked_head_step`
checks production `Inferred::apply` against the [separately checked codomain
operation](soundness.md#application_and_substitution) and an independent
body equation using a `u128` lift. Success requires both operations. The
harness checks the truncated vector, body and singleton-sort test, with
covers for mismatch, lift under two binders, an unused overflowing
replacement, sort insertion and overflow. Unwind bound 6. This does not
establish the spine invariant for the entire traversal or prove general
definitional equality.

## Release stdin

`tests/fixtures/beta.ndjson` is a hand-constructed 3.2.0 stream for
`∀ P Q : Prop, P → (fun X Y : Prop => X) P Q`, proved by returning the
hypothesis. Changing both hypothesis annotations from `P` to `Q` would pass
if substitution captured the first argument. With Lean v4.38.0-rc1's
`leanchecker-paranoid` on `PATH`, and `BASE` a locked release executable
from `a27137ea`:

```sh
cargo build --release --locked
HEAD_BIN=${CARGO_TARGET_DIR:-target}/release/leanfish
ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
bash scripts/check-beta.sh "$HEAD_BIN" "$ARCHIVE"
python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD_BIN"
```

The isolated pair changes from 2/2 to Lean's 0/1. Frozen tutorials 006–009
give Lean 0/0/0/1 but both checker builds decline at the leading definition,
before beta. They need declaration support, constant lookup and unfolding;
006–007 also use a product argument. The local 493-case comparison has
eight unchanged rejections, 485 unchanged declines and **zero new decisions**.
Independent integrated and full Mathlib results remain pending, not passes.

AC-1: Check capture, typed unused operands, scope, computed annotations,
arguments and termination. Test: `cargo test --locked --test cli beta::`

AC-2: Match Lean on the isolated pair, report blocked tutorials separately
and verify both substitution steps. Test: `bash scripts/check-beta.sh "$HEAD_BIN" "$ARCHIVE" && bash scripts/check-proof.sh`

AC-3: Require CI, review and independent matched-revision public and Mathlib
pairs without wrong decisions, losses or errors. Test: `python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD_BIN"` and Factory's independent integrated Mathlib replay
