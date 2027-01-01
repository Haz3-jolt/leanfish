# Inductive groups: structural validation

`Inductive::check_structure` in `src/export/inductive.rs` borrows the decoder
and expression arena. It cannot install a declaration. Publication requires
a separate semantic check for [field-bearing structures](structures.md),
[closed zero-field singletons](singletons.md),
[empty types and enumerations](enumerations.md),
[indexed reflexivity families](indexed.md) or [direct recursion](recursive.md),
followed by `CheckedGroup::publish`.

For example, a mutual group can pass the name and arity checks, but
[`check_semantics`](../src/export/structure.rs) requires a single type
and a single recursor. It declines rather than making those names available
to later proofs. See the [stdin regressions](../tests/cli/inductives.rs),
especially `recursive_sprout_requires_semantic_validation`.

## What is checked

Declaration names are nonanonymous and distinct within the group. Each `all`
lists the types in declaration order. Universe parameters are distinct and
nonanonymous; the types and constructors agree on their ordered list and
parameter count. A recursor may prepend a fresh universe parameter. Leading
`forallE` counts must match parameters plus indices (types), parameters plus
fields (constructors), or parameters, motives, minor premises, indices and
the major premise (recursors). A short prefix ending in an application or constant can
require reduction; decline rather than rule that out.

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

## Reading failures

Earlier structural experiments replaced levels and constants to reach a
group before the decoder could handle those expressions. Such a transformed
input can expose an arity error, but cannot establish a verdict for the
original stream. Likewise, rejecting a placeholder recursor with inconsistent
counts does not demonstrate a positivity check. Compare unmodified files
using the [release replay](performance.md#local-arena-replay).

To support another fragment, check scoped references, parameter
and index typing, constructor results, universes, recursive occurrences and
strict positivity, elimination restrictions, generated recursors and their
computation rules together. Only then publish the entire group atomically.
Neither metadata flags nor an earlier reference grant lookup permission.
