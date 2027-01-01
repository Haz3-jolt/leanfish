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
- [Wide universe scopes](wide-levels.md) explains level parameters and limits.
- [Definitions](definitions.md) and [scoped products](products.md) cover
  checking a value against a signature and handling functions as arguments.
- [Inductive groups](inductives.md) explains why matching names and arities
  isn't enough. Continue with [field-bearing structures](structures.md),
  [closed singletons](singletons.md), [empty types and enumerations](enumerations.md),
  [indexed reflexivity](indexed.md) or [direct recursion](recursive.md).

The semantic rules for [projections](projections.md) and [function eta](eta.md)
are experiments compiled for tests and Kani, not release acceptance paths.

## Check the evidence

- [Bounded proofs](soundness.md#machine-checked-obligations) and
  [limits and trust](soundness.md#limits-and-trust) separate what the
  harnesses establish from what the implementation assumes.
- [Performance notes](performance.md) distinguish costs, complete stream
  verdicts and diagnostic progress. [Local benchmarks](../bench/README.md)
  give the workload and sampling procedure.
- [Contributing](../CONTRIBUTING.md) covers the Rust workflow, optional
  toolchains and the evidence to send with a change.
