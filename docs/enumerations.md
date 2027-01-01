# Empty types and enumerations in 3.2.0

The [general validator](inductives.md) now derives all signatures. This page
describes the enumeration fragment and its retained execution adapter.
Only a complete validation returns a `CheckedGroup`
in family, constructor-tag, recursor order. Publication uses the same atomic
preflight and declaration table as [structures](structures.md).

An enumeration here has at least two constructors, none taking fields.
The empty case has no constructors at all. A single nullary constructor
has a [separate rule](singletons.md).

## Rule

First run [structural checks](inductives.md), including canonical
identity, constructor ownership, tag positions, exact recursor name, arities,
and rule membership. Require a single closed `T : Sort s` with zero or `n ≥ 2`
nullary constructors. No term or universe parameters, indices, fields, mutual
groups, unsafe declarations, recursion, K, eta or projections. Require each
large eliminator to use Lean’s generated root universe name `u` because
the family has no universe parameters. A consistent rename changes the
exported recursor and fails the pinned differential. Require each
constructor result to be exactly `T` with no universe arguments. In this
fragment there is no recursive argument to justify by positivity.

Use the normalized closed sort and constructor count to bound the permitted
elimination. `hasLargeElim` can restrict that permission, never extend it:

- Large elimination uses `T → Sort u` with recursor parameter `u`. Empty
  groups, including empty propositions, have no rules. Nonempty data
  outside `Prop` needs one rule per constructor.
- Small elimination uses `T → Prop` with no universe parameters and no
  rules. It is mandatory for nonempty propositions in this fragment.

Check `Π (M : T → Sort u) (b₀ : M c₀) … (bₙ₋₁ : M cₙ₋₁) (t : T), M t`
with `Sort u` replaced by `Prop` for small elimination. At minor `i`, `M` is
bound variable `i`; at the result it is `n+1`, and `t` is `0`. For each rule
require the canonical constructor at tag `i` in rule position `i`. Constructor
record storage order is independent of this order.
Check the *same* motive and minor domains on the RHS lambdas, followed by
exactly bound variable `n-1-i`. A swapped branch can pass a constant-motive
application type check but violates this equation. The walk checks generated
syntax, not general conversion. Exceeding the shared group traversal budget,
or an arity shortfall ending in an application, declines.

## Downstream use

For the [compact forwarding check](../src/kernel/enumeration.rs) on a safe
definition forwarding a checked enumeration recursor, require the
same arena type ID, the same validated universe parameters and each formal
instantiated by itself. The value may be the constant or a lambda prefix
over exactly the corresponding product domains, applying the constant to
those variables in binder order. Under `k` binders, stripping applications
from outside in must encounter `#0` through `#(k-1)`. By the product rules
each application reinstates its own binder in the codomain. The head is a
closed checked constant, so no free term variable needs lifting. No general
conversion, unfolding or inheritance of the recursor descriptor is implied.

The compact checker can also select a variable branch for a constant
motive and a known constructor. It checks every branch, not just the one
selected. More general calls use [shared inference](products.md) and the
[shared converter](conversion.md). Application inference
checks the motive, every minor (including unselected alternatives) and the
major against the instantiated telescope. When the major reduces to a checked
constructor, its rule selects the corresponding minor; extra arguments are
reapplied in order. A neutral major stays stuck. Empty families have no
constructor redex and small elimination has no computation rules.

## Evidence and limits

`scripts/check-proof.sh` runs four Kani harnesses:

- `enumeration_telescope`: prefix walk for 0, 2 and 3 constructors, symbolic
  names, classified domains and missing steps.
- `enumeration_elimination`: both modes for all machine-word counts except
  one; RHS selection against the wider equation `tag + index + 1 = n`.
- `enumeration_application`: specialized stack extraction
  and selection for 0, 2 and 3 distinct constructor names on stacks up to six
  entries. This doesn't verify shared reduction.
- `enumeration_forwarding`: stripping zero or two lambdas in a fixed arena
  with symbolic annotation IDs and argument indices.

The first two check standalone rules, not the shared group validator.
These do not prove the decoder, arena classification, environment, major or
minor typing, universe substitution, unbounded induction or kernel soundness.
Rust tests use the production checker. They exercise successful publication,
reversed storage, forged final rules, and a collision at each canonical name
including a second wire ID for the final recursor. Both failed validation and
failed publication leave the old environment intact. The synthetic suffixes
`enumeration-application.ndjson` and `enumeration-forward.ndjson` each append
to `enumeration.ndjson` independently.

## Differential protocol

`bash scripts/check-enumerations.sh` requires the [pinned Lean toolchain](../tests/fixtures/README.md).
Lean checks the positive module, including the empty and binary signatures
and the computation equations. The negative module must produce exactly one
type mismatch per named case, identifying the expected signature and recursor
or the false equation. A parser error on the same line is not evidence.

Lean generates recursors rather than importing forged ones. For each signature
ascription, export the **candidate type** as the value of a definition. Move
the generated group after its expression dependencies, replace the recursor
type with that value and derive the minor count from the candidate telescope
(subtract motive and major). Drop the helper definition. For the false equation,
assign the `off` rule's RHS to the `on` rule, keeping the same motive and minors.
Run the locked release on each resulting stream.

Lean accepts `EmptySignature`, `SwitchSignature` and true selections;
the release checker must accept the complete corresponding batches.
`MissingBranch` fails at the recursor parameter count. `SwappedTags`,
`WrongMotive` and `LargeChoice` fail at the motive or minor, and using
`selectedOn` to claim `off` fails at the branch. On the Lean side these
are type mismatches, not errors parsing the module.

CI checks both `bash scripts/check-enumerations.sh --fixtures` and the
required Lean 4.38.0-rc1 (`4b0b4e960f459d46bcc702df65fcda065cba602f`)
differential. `SmallEnumerations.lean` uses `addDecl` to generate restricted
eliminators for an empty type and a binary data type. `pickOn`, `pickOff`
and `pickMiddle` make the selected type observable via dependent application.
`pickValue` exercises a local type motive and the two forwarding definitions
exercise a bare and a lambda-wrapped recursor. No Lean tools run in leanfish.

## Public replay

The combined checker reaches definitions using anonymous names. Rejecting
the name alone would reject a valid definition. The decoder now resolves
name zero through the checked signature table. A pinned Lean differential
tests an anonymous declaration and its use. Separate Rust tests cover
missing, duplicate and self references. Both anonymous examples with
unsupported types decline before computation.

On `eef75463ee4932f5950d07bb4b23786732f87c82` with the frozen `cb9adefe`
archive and pinned Lean toolchain, both accept tutorials 036–038, 062 and
063. Lean also accepts 064; the release checker declines at a constant in
a scoped product, not at the earlier two-field structure. Both reject 073:
Lean reports universe arity, Leanfish malformed recursor parameters.

Set `ARCHIVE` to the [downloaded archive](performance.md#local-arena-replay).

```bash
mkdir -p target/arena
tar -xzf "$ARCHIVE" -C target/arena
cargo build --locked --release
head="${CARGO_TARGET_DIR:-target}/release/leanfish"
for file in target/arena/{good/tutorial/{03[678],06[234]},bad/tutorial/073}_*.ndjson; do
    echo "$file"
    leanchecker-paranoid --from-export "$file" || echo "Lean: $?"
    "$head" <"$file" || echo "release: $?"
done
find "$PWD/target/arena" -type f | sort | cargo test --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture
```

These examples cover selected combinations of rules. For a broader
comparison, [replay complete streams](performance.md#local-arena-replay)
and measure [Mathlib separately](structures.md#independent-operator-replay).
