# Empty types and enumerations in 3.2.0

**No release authorization pending independent verification.** After structural
validation, `src/export/inductive/enumeration.rs` derives signatures from the
shared decoder and arena. Only a complete validation returns a `CheckedGroup`
in family, constructor-tag, recursor order. Publication uses the same atomic
preflight and declaration table as [structures](structures.md).

- AC-1: Validate canonical empty and multi-constructor groups, recursor types
  and each computation rule. Test: `cargo test --locked --lib enumeration`
- AC-2: Check the implementation lemmas and compare positive and adversarial
  cases with pinned Lean, keeping unsupported prerequisites explicit.
  Test: `bash scripts/check-proof.sh && bash scripts/check-enumerations.sh`
- AC-3: Require independent paired public and full Mathlib runs on the
  integrated draft, no wrong or lost decisions or errors, CI and review.
  Test: `python3 scripts/check-arena.py "$archive" "$base" "$head"` and the paired Mathlib check below

## Rule

First run [LEAN-11 structural checks](inductives.md), including canonical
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

| Group | Motive | Recursor universe parameters | Rules |
| --- | --- | --- | --- |
| Large, empty (including an empty proposition) | `T → Sort u` | `u` | none |
| Large, nonempty data outside `Prop` | `T → Sort u` | `u` | one per constructor |
| Small, any supported group (mandatory for nonempty `Prop`) | `T → Prop` | none | none |

Check `Π (M : T → Sort u) (b₀ : M c₀) … (bₙ₋₁ : M cₙ₋₁) (t : T), M t`
with `Sort u` replaced by `Prop` for small elimination. At minor `i`, `M` is
bound variable `i`; at the result it is `n+1`, and `t` is `0`. For each rule
look up the tag `i` by canonical constructor identity, not rule array order.
Check the *same* motive and minor domains on the RHS lambdas, followed by
exactly bound variable `n-1-i`. A swapped branch can pass a constant-motive
application type check but violates this equation. The walk checks generated
syntax, not general conversion. More than one million minor visits across
RHSs, or an arity shortfall ending in an application, declines.

## Downstream use

For a safe definition forwarding a checked enumeration recursor, require the
same arena type ID, the same validated universe parameters and each formal
instantiated by itself. The value may be the constant or a lambda prefix
over exactly the corresponding product domains, applying the constant to
those variables in binder order. Under `k` binders, stripping applications
from outside in must encounter `#0` through `#(k-1)`. By the product rules
each application reinstates its own binder in the codomain. The head is a
closed checked constant, so no free term variable needs lifting. No general
conversion, unfolding or inheritance of the recursor descriptor is implied.

For reduction in the simple inference path, require a large eliminator and
exactly the motive, `n` minors and major at the top of the application stack.
Remaining frames are preserved. The major must be a bare constructor from
the checked descriptor; an empty family has no such redex. Accept motives
`fun (_ : T) => A` for a local type or a sort at the supplied elimination
universe. Check **every** minor as a local variable of type `A`, including
unselected alternatives. Resume inference at the minor for the major's tag,
in the original context. A selected type variable therefore participates in
ordinary dependent application. Small elimination has no computation rules.
Neutral majors, computed branches and general dependent motives decline.

## Evidence and limits

`scripts/check-proof.sh` runs four Kani harnesses on implementation functions:

- `enumeration_telescope`: prefix walk for 0, 2 and 3 constructors, symbolic
  names, classified domains and missing steps.
- `enumeration_elimination`: both modes for all machine-word counts except
  one; RHS selection against the wider equation `tag + index + 1 = n`.
- `enumeration_application`: extraction and selection on stacks up to six
  entries for 0, 2 and 3 distinct constructor names, including partial stacks,
  unknown majors and surrounding frames.
- `enumeration_forwarding`: stripping zero or two lambdas in a fixed arena
  with symbolic annotation IDs and argument indices.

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

| Source check | Expected Lean result | Required release result |
| --- | --- | --- |
| `EmptySignature`, `SwitchSignature`, generated groups and true selections | success | complete batch |
| `MissingBranch` | `Switch.rec` type mismatch | inconsistent recursor parameters |
| `SwappedTags`, `WrongMotive` | `Switch.rec` type mismatch | incorrect motive or minor |
| `LargeChoice` | `ChoiceProof.rec` type mismatch | incorrect motive or minor |
| `selectedOn` used to claim `off` | equation type mismatch | incorrect branch |

CI checks both `bash scripts/check-enumerations.sh --fixtures` and the
required Lean 4.38.0-rc1 (`4b0b4e960f459d46bcc702df65fcda065cba602f`)
differential. `SmallEnumerations.lean` uses `addDecl` to generate restricted
eliminators for an empty type and a binary data type. `pickOn`, `pickOff`
and `pickMiddle` make the selected type observable via dependent application.
`pickValue` exercises a local type motive and the two forwarding definitions
exercise a bare and a lambda-wrapped recursor. No Lean tools run in leanfish.

## Public replay

R-765 local locked stdin pair against `dfda29fef86c`, cb9adefe (493 streams,
nine large valid streams omitted). Not an independent run or a Mathlib result.

| Metric | Base | Integrated |
| --- | ---: | ---: |
| Accepted valid / 258 | 33 | 41 |
| Rejected invalid / 235 | 44 | 55 |
| Declined | 416 | 397 |
| Wrong, lost or errored decisions | 0 | 0 |
| Parsed records (diagnostic) | 23,106 | 26,267 |
| Published signatures (diagnostic) | 303 | 595 |
| Published groups (diagnostic) | 60 | 153 |

`structures::frozen_progress` counts signatures even before later declines;
these are not additional completed decisions. First unsupported variants on
the integrated streams were 363 inductives, 19 definitions, 5 natural literals,
3 lets, 2 axioms, 2 constants, 2 projections and one theorem. Both revisions
accept `066_PBox` and `044_natDef` and reject `116_reflOccLeft` and
`117_reflOccInIndex` for inconsistent recursor parameters. The seven requested
tutorials all declined at group size on the base. The Lean column records the
pinned reference results from R-696, not a fresh Lean run.

| Tutorial | Pinned `leanchecker-paranoid` | Integrated release |
| --- | --- | --- |
| 036, 037, 062, 063 | accept | accept |
| 038, 064 | accept | decline at record 63: field-bearing structure, four signatures published |
| 073 | reject at recursor universe arity | reject earlier: inconsistent recursor parameters |

```bash
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
mkdir -p target/arena
tar -xzf "$archive" -C target/arena
cargo build --locked --release
head="${CARGO_TARGET_DIR:-target}/release/leanfish"
for file in target/arena/{good/tutorial/{03[678],06[234]},bad/tutorial/073}_*.ndjson; do
    echo "$file"
    leanchecker-paranoid --from-export "$file" || echo "Lean: $?"
    "$head" <"$file" || echo "release: $?"
done
find "$PWD/target/arena" -type f | sort | cargo test --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture
```

## Integration gate

After integration, have the independent runner set `base` and `head` to the paired locked binaries,
`archive` as above and `mathlib` to the full valid export. Report the SHAs,
verified declarations and first stops separately from stream verdicts. Retain
CI and independent review even with unchanged decisions.

```bash
set -eu
python3 scripts/check-arena.py "$archive" "$base" "$head"
previous=2
for binary in "$base" "$head"; do
    status=0
    timeout 1h "$binary" <"$mathlib" 2>target/mathlib-stderr || status=$?
    echo "$binary: $status"
    cat target/mathlib-stderr
    case "$status" in
        0) test ! -s target/mathlib-stderr ;;
        2) test "$previous" = 2 && grep -q '^unsupported:' target/mathlib-stderr || exit 1 ;;
        *) exit 1 ;;
    esac
    previous=$status
done
```
