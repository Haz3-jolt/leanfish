# Inductive groups: structural validation

`Inductive::check_structure` in `src/export/inductive.rs` borrows the decoder
and expression arena. It cannot install a declaration. Publication requires
a separate semantic check for [field-bearing structures](structures.md),
[closed zero-field singletons](singletons.md),
[empty types and enumerations](enumerations.md),
[indexed reflexivity families](indexed.md) or [direct recursion](recursive.md),
followed by `CheckedGroup::publish`.

- AC-1: Check nonempty, non-nested groups, including mutual groups, by canonical
  name, not raw index. Test: `cargo test --locked --test cli inductives`
- AC-2: Compare independent Lean examples and adversarial variants, including
  negative recursion, with the boundary below. Test: `tests/cli/inductives.rs`
- AC-3: No structural result authorizes a constant or counts as acceptance.
  Compare real stdin decisions separately on the published draft.
  Test: `cargo test --locked --test cli inductives::recursive_sprout_requires_semantic_validation -- --exact`

## What is checked

Declaration names are nonanonymous and distinct within the group. Each `all`
lists the types in declaration order. Universe parameters are distinct and
nonanonymous; the types and constructors agree on their ordered list and
parameter count. A recursor may prepend a fresh universe parameter. Leading
`forallE` counts must match parameters plus indices (types), parameters plus
fields (constructors), or parameters, motives, minor premises, indices and
the major premise (recursors). A short prefix ending in an application, constant,
let or projection can require reduction; decline rather than rule that out.

Each listed constructor consumes one declaration with the specified owner
and local `cidx`; none may remain. Match `T.rec` by name, not array position.
Check one motive per group type and one minor per group constructor. Within a
recursor, match rule names and field counts exactly once against **its**
type's constructors and resolve each RHS. Empty rules are possible without
large elimination (see `Truce`). Nested groups can have auxiliary recursors
with rules referring outside the group; check references but decline that
shape before enforcing the ordinary recursor correspondence.

`bash scripts/check-proof.sh` includes `counts_leading_products` in
`src/export/inductive/arity.rs`. Kani checks the production walk's count and
terminal node against a bottom-up specification for every starting node of
a six-node table with absent or strictly backward body links. Both cover
goals (zero and five products) passed. This assumes the decoder's acyclic
arena and correct selection of Pi bodies. It does not prove those assumptions,
the grouping checks, unbounded traversal, or soundness of inductive types.

## Lean differential

Use the [identity fixture's pinned Lean toolchain](../tests/fixtures/README.md)
with `lean` and `leanexport` on PATH. The checked-in NDJSON is unmodified
exporter output. The negative file intentionally fails: two raw declarations
use Lean's `addDecl`; the last is a source-level negative occurrence.

```bash
set -eu
mkdir -p target
lean -R tests/fixtures -o target/Inductives.olean tests/fixtures/Inductives.lean
LEAN_PATH=target leanexport Inductives -- Hollow Sprout Truce > target/inductives.ndjson
cmp tests/fixtures/inductives.ndjson target/inductives.ndjson
if lean tests/fixtures/BadInductives.lean >target/inductive-errors 2>&1; then exit 1; fi
for msg in 'duplicate universe level parameter' 'incorrect number of parameters' 'non positive occurrence'; do
  grep -F 'error: (kernel)' target/inductive-errors | grep -F "$msg"
done
cargo build --release --locked
LEANFISH_TEST_BIN="${CARGO_TARGET_DIR:-target}/release/leanfish" cargo test --locked --test cli inductives
```

Lean accepts empty `Hollow`, polymorphic recursive `Sprout` and propositional
`Truce`. It rejects the three variants for the indicated reasons. Lean does
not export failed declarations. The Rust tests synthesize their counterparts,
not Lean verdicts for arbitrary edited JSON. In particular, changing `grow`'s
field from `Sprout α` to `Sprout α → Sprout α` preserves the outer binder
count. Even lying about `isRec` cannot make this pass the checker. The
structural pass alone does **not** detect the negative occurrence.

## Frozen replay (LEAN-11, R-59)

Local paired **unmodified** stdin runs: `a2d52e80` vs this worktree on that
base (Rust 1.100.0, locked release, 10 s limit per file). This is not a
measurement of the later universe or constants integration. Public `cb9adefe`
archive SHA256 `724fa9f521ab5dfe29cae682312253dbb7eb2a58fb99bf2445771cd2145e5d6a`.

| Public exports | Base | With structural checks |
|---|---:|---:|
| Valid accepted / declined | 0 / 258 | 0 / 258 |
| Invalid rejected / declined | 5 / 230 | 7 / 228 |
| Wrong answers / crashes / timeouts | 0 / 0 / 0 | 0 / 0 / 0 |

Only `047_inductBadNonSort2` and `049_inductTooFewParams` changed, both
from declaration decline to invalid telescope arity. The seven rejections
are four invalid and three malformed. First declines: 420 universe level,
57 expression, 6 declaration, 2 format, 1 product domain. No checked groups.

For the targeted replay use the release binary from each checkout. The
second invocation is a **test-only projection** to reach the group before
levels and forward constants are supported. It keeps name and expression
indices and Pi edges, not typing. Never count its results as Arena verdicts.

```bash
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
mkdir -p target/arena
tar -xzf "$archive" -C target/arena
bin="${CARGO_TARGET_DIR:-target}/release/leanfish"
for file in target/arena/{good/tutorial/{036_empty,062_emptyRec},bad/tutorial/{048_inductLevelParam,049_inductTooFewParams,054_indNeg}}.ndjson; do
  echo "$file"
  "$bin" < "$file" || echo "raw: $?"
  jq -c 'select(has("il")|not) | if has("sort") then .sort=0 elif has("const") then {ie,bvar:0} else . end' "$file" |
    "$bin" || echo "projected: $?"
done
```

On this base with the patch, raw `049` exits 1; the other four exit 2 on
levels. Projected `036` and `062` reach the semantics decline; `048` and
`049` fail level uniqueness and arity respectively. Projected `054` has a
placeholder recursor with zero motives and minors: its rejection is **not**
a positivity check. In a separate structural cross-check of all public good
groups, retaining canonical names and Pi spines, 1,925 reached the semantics
decline and 17 declined nested recursors. These are group occurrences, not
completed files.

**Independent draft measurements pending:** the public archive does not
include full Mathlib or the nine large valid inputs. Request paired raw
verdicts, first blockers and fully checked declaration counts from the
operator on the published revision; no Mathlib gain is claimed here.
`Empty` occurs at line 10 before its group at 18 and a later definition;
the operator reports `Zero.{u}` at line 12 before line 81 in Mathlib.
For additional fragments, the inductives owner must check scoped references, parameter
and index typing, constructor results, universes, recursive occurrences and
strict positivity, elimination restrictions, generated recursors and their
computation rules together. Only then publish the entire group atomically.
Neither metadata flags nor an earlier reference grant lookup permission.
