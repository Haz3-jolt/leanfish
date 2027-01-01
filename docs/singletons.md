# Closed singletons (3.2.0)

`Inductive::check_structure` validates the complete group, names, level lists,
owner, tag, rule references, counts and telescope lengths first. After the
single-owner, single-recursor and single-constructor checks, `check_semantics`
dispatches only zero parameters, zero indices and zero fields to `singleton`.
Zero or multiple constructors never reach this arm. Indexed reflexivity is
checked before it; field-bearing structures remain on their own path.
Unsafe, recursive, nested and non-literal family sorts requiring reduction are
outside this rule. There is no dispatch on the name of a family or constructor.

## Declaration rule

For the distinct declared universe parameters `p`, require `T.{p} : Sort l`
with `l` in scope, and `c.{p} : T.{p}`. The constructor result must use exactly
the declared parameters in order. There are no fields, recursive premises or
indices to recover. Reuse `Scope` to distinguish a level identically zero
from one that can be zero: all supported level operations are monotone, so
substituting zero for every parameter tests the minimum. This relies on the
existing level normalizer, not an additional conversion algorithm.

- The two K bits must agree. K requires an always-Prop family, not merely a
  family that can be instantiated at Prop. K is optional, not inferred from
  the result being Prop alone.
- This shape is eligible for projections and eta, but eta requires projections.
  Impredicative declarations require Prop, no projections and small elimination.
- Large elimination requires an always-positive sort, K or eta. Permission
  for large elimination does not require the exporter to use it.

For large elimination, require one fresh generated motive level before `p`:
the first root name in `u`, `u_1`, `u_2`, … not already in `p`. Resolve each
through the decoder's canonical table; a missing name cannot be skipped.
Consistently renaming this level throughout the export is not sufficient.
Direct recursion and closed enumerations share this check. In contrast,
for small elimination, exactly `p` and motive codomain `Prop`. The shared
`Family` builder matches the entire type and the large rule against the arena:

```text
M   := (t : T) → Sort target
rec : (motive : M) → (minor : motive c) → (t : T) → motive t
rhs := fun (motive : M) (minor : motive c) => minor
```

`target` is zero for small elimination and **no rules** are permitted then.
For large elimination require exactly the rule for `c` with zero fields,
including both lambda annotations and the final bound variable. Binder display
names do not affect the match. No RHS, eta, projection, K reduction or execution
descriptor is installed. Only after all checks does `CheckedGroup::publish`
preflight collisions and publish all three signatures in the existing table.

## Evidence

`singleton::singleton_declarations` runs the release stdin cases.
`bash scripts/check-structures.sh` regenerates fixtures and runs the
otherwise ignored `singleton::singleton_reference` with the [pinned Lean
toolchain](../tests/fixtures/README.md). `singleton_publication_is_atomic`
checks both empty and populated environments after failures.

Kani checks `singleton_elimination` for all sort classes and flag
combinations and `motive_universes` for two inherited names and zero to
three recursor names. These are [implementation checks](soundness.md#machine-checked-obligations),
not proofs of decoding, normalization, schema reconstruction, publication
or end-to-end soundness.

## Historical local replay

The second parent `69dfb2566ac55bd140d53bfcf5806e053701fe56` includes #26
on #47 (`df458343660e55a3e19f1ae98e76c0944fe8c94f`). Compare its locked
release with the merge of that parent into
`68f467fd38a6954b2ea2f0432ee6556ee6d75aa4`. The measured `src` tree IDs
(`git rev-parse HEAD:src` in each revision) are respectively
`965b487f51db814aa3e2a7e6e46ea1344f58b8d9` and
`400cb11c66171823de0d187d9136ae62298c4bfb`. These identify the checker
sources, not the commit containing this report.

On the [frozen public archive](performance.md#local-arena-replay), use
`python3 scripts/check-arena.py "$archive" "$base" "$head"` with the
two locked release binaries. Of 258 valid streams, acceptances rose from
43 to 53; of 235 invalid streams, rejections rose from 57 to 68. Declines
fell from 393 to 372. Neither binary gave a wrong answer or execution
error. Separate diagnostics counted 36,541 versus 39,594 decoded records,
1,677 versus 1,995 published signatures and 457 versus 558 groups.

No completed decision was lost. Of the 79 streams initially stopped at
closed singleton shapes, 21 finish (+10 valid, +11 invalid) and **58 only
reach a later decline**. `PUnit` accounts for 2 completions and 35 later
declines; `True` for 1 and 14. Fourteen later declines are at `PProd`.
For prefix counts, feed the same sorted list of 493 extracted paths to
`cargo test --locked --release --lib structures::frozen_progress -- --ignored --exact --nocapture`
in each tree. The base counts one recursor descriptor per checked group;
the merge counts successful publications, including descriptorless singletons.
Resolve the reported record's declaration name through the input name table;
for inductives count parameters, indices and fields on that record only.

These results predate the broader field-bearing structure rule. They
describe only that local pair, not a full Mathlib run or an official score.
The original first-stop breakdown and earlier comparisons are preserved at
`eef75463ee4932f5950d07bb4b23786732f87c82:docs/singletons.md`.
