# Uniqueness for conversion

**No attributable release gains.** Both measured revisions already use
LEAN-61's `Checker::typed_equality` and `Checker::unique` in
[`src/kernel/product/conversion.rs`](../src/kernel/product/conversion.rs).
After establishing a common type, the release checker can use proof
irrelevance, descend under a product binder or inspect an instantiated
constructor telescope. The data rule requires a single constructor, eta,
projections and no indices. A valid declaration alone need not justify
equality: the release checker accepts `NoEta` but rejects its mutated theorem.

LEAN-31's separate `kernel::unit_like::is_unit_like` is built for tests and
Kani only. Its question is whether **any two checked inhabitants of the same
type** are definitionally equal, not whether the type has an inhabitant.
`Ok(false)` leaves ordinary conversion available. A consumer must first check
both terms and establish a common type by conversion. The isolated consumer
in `tests/fixtures/unit_types.rs` models locals in a checked context. It
compares both types in the later declaration's prefix, lifting the earlier
type's free indices past intervening locals but not indices bound by products
or previous fields. Only after an exact match does it query uniqueness in
that same prefix, with variable identity as a fallback. It is not an export
checker.

`CheckedTypes` must supply the following evidence, never raw export flags:

- `head` reduces a well-scoped type. `Proposition` means its inhabitants are
  proofs subject to established proof irrelevance, not that the type is `Prop`.
- For data, check the declaration, arity, constructor count and structure eta
  eligibility independently. Indexed data declines. Exactly one constructor
  with eta admits the field rule. Zero **fields** succeeds vacuously; zero
  **constructors** does not. `field` supplies each instantiated field type in
  a child context with the parameters substituted and earlier fields bound.
  Every field must qualify. A missing field still declines after a non-unit one.
- For a product, `codomain` supplies a child context extended by an arbitrary
  fresh argument and the result type in that context. Only the result has to
  qualify. Neither constructor nor function eta expansion is performed here.

Provider errors propagate. Missing evidence and exhaustion of the 128-node
per-query budget (including cycles) are unsupported, not mismatches.
The release checker does not use this adapter. In particular, the isolated
predicate declines indexed data; the production checker can check
`Indexed true` and reject the proposed equality without applying the uniqueness rule.

## unit_like_baseline

Use the [pinned toolchain](../tests/fixtures/README.md) with `lean`,
`leanexport` and `leanchecker` on PATH (Lean 4.38.0-rc1, `4b0b4e96`).
Use Bash and `jq` from the repository root. For a new pair, check out the
published draft and verify it integrates the main revision being measured.
If main has advanced, refresh through the provider. If refresh is unavailable,
set `BASE_REVISION` to the full SHA of the actual integrated base (P-9956).
The check below rejects both moving main and an older, superseded base.

```sh
set -eo pipefail
mkdir -p target
base=$(git rev-parse "${BASE_REVISION:-origin/main}")
candidate=$(git rev-parse HEAD)
test "$base" = "$(git merge-base origin/main "$candidate")"
printf 'base %s\nhead %s\n' "$base" "$candidate"
for revision in "$base" "$candidate"; do
  tree=target/"$revision"
  mkdir -p "$tree"
  git archive "$revision" | tar -x -C "$tree"
  cargo build --release --locked --manifest-path "$tree/Cargo.toml" --target-dir "$tree/target"
done
base_bin=target/$base/target/release/leanfish
head_bin=target/$candidate/target/release/leanfish
export LEAN_PATH=target
test "$(lean --githash)" = 4b0b4e960f459d46bcc702df65fcda065cba602f
lean -R tests/fixtures -o target/UnitLike.olean tests/fixtures/UnitLike.lean > target/kernel.txt
status=0
lean tests/fixtures/BadUnitLike.lean || status=$?
test "$status" -eq 1  # four P x vs P y mismatches
for name in emptyFields flagControl dependent nested resultControl indexControl noEtaControl; do
  leanexport UnitLike -- "$name" > "target/$name.ndjson"
done
for name in flagControl resultControl indexControl noEtaControl; do
  jq -sc 'map(select(.bvar == 1).ie)[0] as $right |
          (map(has("app")) | rindex(true)) as $last |
          .[$last].app.arg = $right | .[]' "target/$name.ndjson" > "target/bad-$name.ndjson"
done
replay() {
  local status=0 bin
  leanchecker --from-export "$1" || status=$?
  echo "Lean $status"
  for bin in "$base_bin" "$head_bin"; do
    status=0
    "$bin" < "$1" || status=$?
    echo "$bin $status"
  done
}
for name in emptyFields dependent nested flagControl resultControl indexControl noEtaControl; do
  echo "$name"
  replay "target/$name.ndjson"
  if [[ $name == *Control ]]; then replay "target/bad-$name.ndjson"; fi
done
```

The first independent pair, before Rust changes: `emptyFields` uses `h : P x`
as `P y` for arbitrary `x y : U`; Lean accepts (0). Lean rejects `bad-flagControl`
(1, declaration type mismatch). Its **synthetic** stream changes the valid
`flagControl` conclusion from `P x` to `P y` (argument `bvar 2` → `bvar 1`
under `h`, not a change to `h`'s type). Lean accepts the control (0).
**Historical baseline only:** `e795b0b` declined all three with exit 2,
`unsupported: expression` at `const` (line 6 for `U`, 7 for both `Flag`
streams). Both integrated binaries accept `emptyFields` and `flagControl`
with empty stderr and reject `bad-flagControl` at the theorem with exit 1,
`invalid: product type mismatch`.

Run the revised assertions from this checkout against the locked release:

```sh
cargo build --release --locked
export LEANFISH_UNIT_LIKE_DIR=target
bash scripts/check-release.sh "${CARGO_TARGET_DIR:-target}/release/leanfish"
cargo test --locked --lib unit_like
bash scripts/check-proof.sh
```

`UnitLike.lean` runs `Kernel.isDefEq` on distinct fresh locals. For the nested
and dependent positives it submits theorem terms directly with `addDecl`:
elaboration of bare `h` can fail even when the kernel accepts the term.
`unit_like_differential` exercises the same Rust predicate on model inputs.
The directory variable additionally checks live `kernel.txt` against the
recorded results and runs `unit_like_release_boundary` on inductive prefixes,
complete exports, renamings and four synthetic conclusion mutations. CI
regenerates these inputs under `target/unit-like` with pinned Lean and sets
the directory for the release check. Without it, local tests still exercise
the isolated comparisons and renamed constant prefixes. No Lean result is
passed to the checker.

| Type of distinct locals | Lean kernel | Isolated comparison |
|---|---|---|
| `U` | true | true |
| `Flag` with a Bool field | false | false |
| `(bit : Bool) → Tag bit` | true | true |
| `Certified` with `Cell U` and a dependent proof | true | true |
| `U → Bool` | false | false |
| `Indexed true` | false | unsupported |
| `NoEta` with a U field | false | false |

Lean and both locked binaries accepted all seven genuine exports (exit 0),
including the four reflexive controls. Changing only those controls' conclusions
to `P y` gave four rejections (exit 1): Lean reported a declaration type
mismatch and both binaries reported `invalid: product type mismatch`. All
inductive and pre-theorem prefixes checked. Renaming the theorem preserved
both release outcomes. None of these exports declined.

## Bounded proofs

`src/kernel/unit_like/proofs.rs` runs the actual decision with symbolic
providers, Kani 0.69.0, unwind 3 and unwinding checks enabled. Both harnesses
use leaves drawn from an empty eligible record, proof, two-valued type or
missing evidence. `unit_like_structure_rule` ranges over both eligibility
and index flags, 0–255 constructors and 0–2 fields. Its independent oracle
checks membership of a missing or distinguishable field in the active slots,
not the traversal loop. Five covers include zero fields, proof plus empty
record, later mismatch and both causes of decline. `unit_like_product_rule`
checks one binder and a result family selecting either the outer or fresh
local's evidence, asserting that the body is queried only in the child.
Four covers include both directions of domain/result disagreement and
missing binder or result. These do not prove provider correctness, arbitrary
recursion, Lean's eta or proof irrelevance rules, or end-to-end soundness.

## unit_like_frozen_replay

Continue in the same shell with the two pinned binaries and `replay` above.

```sh
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
python3 scripts/check-arena.py "$archive" "$base_bin" "$head_bin"
tar tf "$archive" | grep -E '/(tutorial/1(0[789]|10)|renovation/1(2[89]|3[0-5]))_' |
while read -r name; do
  tar xOf "$archive" "$name" > target/case.ndjson
  echo "$name"
  replay target/case.ndjson
done
```

Historical exit codes for the integrated P-9361 pair (`61faa1a5388083e8221919538f86070d2e0d1b76`
→ `7604ffcd7e602f9ec6d1647bd54e6d7685e49f23`). Both releases accepted eight with empty
stderr and rejected four with `invalid: product type mismatch`. No case
declined. Case 134 checks the declaration; 135 tests the invalid equality.

| Frozen case | Lean | Base `61faa1a53880` | Candidate `7604ffcd7e60` |
|---|---:|---:|---:|
| tutorial/107_unitEta1 | 0 | 0 | 0 |
| tutorial/108_unitEta2 | 0 | 0 | 0 |
| tutorial/109_unitEta3 | 0 | 0 | 0 |
| tutorial/110_indexedUnitEta | 1 | 1 | 1 |
| renovation/128_unitLikePi | 0 | 0 | 0 |
| renovation/129_unitLikeStruct | 0 | 0 | 0 |
| renovation/130_unitLikeProofField | 0 | 0 | 0 |
| renovation/131_unitLikeNested | 0 | 0 | 0 |
| renovation/132_notUnitLikeStruct | 1 | 1 | 1 |
| renovation/133_notUnitLikePi | 1 | 1 | 1 |
| renovation/134_UnitFieldNoEta | 0 | 0 | 0 |
| renovation/135_notUnitLikeNoEta | 1 | 1 | 1 |

These decisions are inherited from the base, not gains from the isolated
predicate. Local paired replay of cb9adefe preserved all 493 outcomes: 172
accepted, 128 invalid, 29 malformed and 164 unsupported. Independent P-9361
reported the same 329 correct decisions, **zero gains, losses, wrong decisions
or errors**, and a separate unsupported full Mathlib run for both revisions.

Historical parity does not establish results for a new head. In particular,
P-9760 compared a head that did not integrate its measured base. Per P-9956,
record the independent 493-case and full Mathlib results on the Factory board
after publication, not in a new commit. Include both full SHAs, first declines,
attributable gains, losses, wrong decisions and execution errors. A Mathlib
decline is not a completed check. Require zero losses, wrong decisions and
errors, plus passing CI, proofs and independent review on that same head.
