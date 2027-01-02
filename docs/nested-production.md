# Nested inductive groups

The [release checker](../src/export/inductive.rs) declines nested inductive
recursors. This experiment asks what it would take to check a group like
`Lean.Syntax`, where recursion goes through a container. The
[overlay](../scripts/nested-production.patch) connects the nested rules to
the existing group validator in a separate build. It doesn't change the
binary you built in the [quick start](../README.md#check-a-proof).

## Reproduce

The [replay script](../scripts/replay-nested.sh) needs historical source
trees and probe commits that a fresh checkout alone doesn't provide. The
full replay also needs a private Mathlib prefix. With the inputs described
below staged under `target/operator-inputs/`, run:

```bash
bash scripts/replay-nested.sh
```

The first line identifies the scratch directory. `--integrated-only` needs
just `integrated/` and the probe commits below. It assembles the production
tree, checks formatting, strict Clippy, workspace tests, enumeration and
structure fixtures and the release CLI. Both modes run the concurrency and
registration test separately, then install Kani 0.69.0 in the scratch tree
and require `bash scripts/check-proof.sh` to pass there. Allow network access
for toolchain setup. The full command also requires `trial332/`,
`mathlib-11086.ndjson` and the historical wiring at `669451bf`.
It fails if the expected stops or the real group test
are absent. `structures::frozen_progress` alone only reports the stop.

## Reading the replay

The local experiment recorded in `a34c43517832:docs/nested-production.md`
used the same 11,086-record Mathlib prefix for each build. It counted
checked declarations and published groups before the first unsupported record:

- `integrated/` (`a990e938`) stopped at record 352, a `natVal` expression,
  with 25 declarations and 6 groups, both with and without the overlay.
- `trial332/` (`ce6c864f`) with the original nested wiring removed stopped
  at record 9824, the nested recursors, with 362 declarations and 46 groups.
- Adding the overlay to that control moved the stop to record 11086, where
  a theorem exhausted the work budget, with 413 declarations and 49 groups.

Both trial builds had the same experimental support for earlier declarations.
The script reverses only the four old kernel hooks, then applies the new
hooks and nested module from the integrated build. The trial predates
`Checker::push_telescope`; its scratch copy uses
`Terms::uniform` plus scoped `push_type` for that one check. Neither the
adapter nor other trial changes belong in production. None of the builds
accepted the entire prefix. This is [diagnostic progress](performance.md),
not verification of Mathlib or an Arena score.

On the assembled `a990e938` tree, Kani 0.69.0 (CBMC 6.11.0) verified all
60 harnesses with 164/164 cover properties satisfied: 52 existing harnesses,
six probe harnesses
and `temporary_rollback` and `restored_constructor` (two covers each). These
bounded checks apply to the integrated overlay, not the trial or the release
checker.

The trial binary with the overlay accepted the first 9824 records, rejected
three separate index mutations and a changed recursive operand (exit 1),
and declined the full diagnostic input (exit 2). Comparing these verdicts
with pinned Lean is a separate check.

## Direct integration

The tested API is `a990e938` (`Formation`, `Terms`, `Checker::push_telescope` and
`CheckedGroup::publish`). Use #39 `264023d2` for classification, its recursive
probe visibility changes, fixture, tests and counting helper; use #34
`27b7b63d` for specialization, term operations, fixtures and tests. The
assembly in `scripts/replay-nested.sh` lists the exact prerequisite paths.
It takes the proof scripts from `a990e938`, not the older probes.

In a scratch copy of that stack with the overlay files present, apply
`git apply --check scripts/nested-production.patch` then
`git apply scripts/nested-production.patch` once on that stack. The patch
moves the probe implementations under `src` so the source-only release and
the probes share code. It hooks discovery into group formation and schema
comparison, updates the former refusal test and registers the probe and new
Kani harnesses. If the probe proof scripts have already landed, reconcile
their paths rather than duplicating or dropping harnesses. On the assembled
tree also run the pinned Lean and Kani gates:

```bash
bash scripts/check-nested.sh
bash scripts/check-nested-production.sh
bash scripts/check-proof.sh
```

The public Lean differential includes `Outline` with Array and List. Only
on a stack that supports the earlier Mathlib declarations, pass the **9824**
record prefix to `check-nested-production.sh` for the private differential.
The Rust replay runs the private atomicity test without requiring Lean.

## What the overlay checks

Discovery accepts a single safe unindexed type with large elimination and
up to two type parameters in the same `Type u` (or `Type 0`). It checks
constructor prefixes in family scope, rejects recursive occurrences in Pi
domains and requires uniform relocated arguments. A checked declaration alone
does not prove positivity: traverse the checked container constructors,
allowing direct parameters and uniform applications to all parameters only.
Containers must be single unindexed families with one or two parameters.
Follow wrappers transitively; reject conflicting specializations of one head.
Limits include eight containers, eight constructors per container, eight
fields per container constructor, 64 origin constructors and shared work bounds.
Unsupported shapes decline rather than using an exported auxiliary type.

The closure determines the number of unindexed motives and ordered minors.
Compare every recursor's counts before checking telescope length. Reserve
private identities, specialize, restore each constructor and check the forward
round trip. Recheck the resulting branches through ordinary formation.
The shared schema checks the restored major prefixes, binders, levels,
hypotheses and complete ordered computation rules, including each recursive
call operand. Derive publication counts from those checked families and
branches. Temporary terms are discarded on success or failure. Publish the
original family and constructors and the validated recursor signatures as
one group. Auxiliary recursors get no ordinary iota descriptor: container
parameters are not the origin parameter prefix.

The full replay also runs `syntax_registration_is_atomic` on the real group.
It checks reordered declarations, all three forged index counts, all seven
forged rule bodies, swapped types and rules, a changed call and unchanged
prior signatures. The integrated tests cover strict positivity, parameter
mapping, collisions and unsupported cases. A later stop alone wouldn't
show that the checker rejected those mutations.
