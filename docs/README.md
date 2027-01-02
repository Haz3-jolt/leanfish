# Leanfish guides

## Start with a proof

- [Run the checker and read the verdict](../README.md#check-a-proof).
- [Trace a proof through the kernel](walkthrough.md), then change its return value.
- [Regenerate the fixture](../tests/fixtures/README.md) or [report a failure](../CONTRIBUTING.md#report-a-failing-example).

## Understand the rules

[What a successful run means](soundness.md) describes the main 3.2.0
decoder, typing rules and assumptions. For a specific input, follow its
first unfamiliar construct:

- [Export 3.1.0](export31.md) has a separate, narrower decoding profile.
- [Wide universe scopes](wide-levels.md) covers level parameters and limits.
- [Definitions](definitions.md) and [scoped products](products.md) cover
  checking a value against a signature and handling functions as arguments.
- [Head beta reduction](beta.md) follows substitution under a lambda and
  shows how a captured variable would change the goal.
- [Declaration safety](safety.md) explores why using a signature and unfolding
  a definition need separate checks. [Unfolding a definition](delta.md)
  contrasts the release implementation with a model of one unfolding step.
- [Conversion](conversion.md) explains how different terms can be equal.
  [Projections](projections.md) and [function eta](eta.md) distinguish
  release checks from the earlier models used in bounded proofs.
- [Inductive groups](inductives.md) explains why checking names and arities
  isn't enough. Continue with [field-bearing structures](structures.md),
  [closed singletons](singletons.md), [empty types and enumerations](enumerations.md),
  [indexed reflexivity](indexed.md) or [recursive fields](recursive.md).
- Can a recursive field and its constructor's result have different indices?
  The [changing indices probe](recursive-indexed.md) checks that part of the
  constructor, not the full declaration.
- The [nested occurrence probe](nested.md) checks one field, not the whole
  declaration. The [nested inductives experiment](nested-production.md) builds
  a separate checker with an overlay. The release checker still declines
  nested recursors.
- [Elimination from Prop](prop-elim.md) compares an isolated motive check
  with the release rules for using proofs to compute data.
- [Quotient prerequisites](quotient.md) shows why even a declaration with
  the right name and type need not be a trusted primitive. The release
  checker declines quotient declarations.
- [Natural literals](naturals.md) explains why a declaration named `Nat`
  alone can't give a numeral its type. [Closed comparisons](nat-ble.md)
  explains how the checker verifies `Nat.ble` before comparing digits.
  Two experiments outside the release
  path address different questions: [which definitions qualify for native
  operations](nat-eligibility.md) and [how to compute with checked operands](nat-mul-div.md).

## Check the evidence

- [Bounded proofs](soundness.md#machine-checked-obligations) and
  [limits and trust](soundness.md#limits-and-trust) separate what the
  harnesses establish from what the implementation assumes.
- [Performance notes](performance.md) distinguish costs, complete stream
  verdicts and diagnostic progress. [Local benchmarks](../bench/README.md)
  give the workload and sampling procedure.
- [Contributing](../CONTRIBUTING.md) covers the Rust workflow, optional
  toolchains and the evidence to send with a change.
