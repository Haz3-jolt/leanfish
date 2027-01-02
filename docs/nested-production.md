# Nested inductive groups (LEAN-68)

This is a **stacked production overlay**. The Factory base `eef7546` lacks
the shared group validator and both probes. Its checker still declines nested
groups. The overlay builds a checker in a separate, ignored scratch tree;
there is no runtime patching, input exception or second group validator.

## Reproduce

Run from the Factory checkout with the staged `target/operator-inputs/`:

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

| Staged tree | First unsupported record | Verified declarations | Published groups |
| --- | --- | ---: | ---: |
| `a990e938` before and after overlay | 352, `natVal` expression | 25 | 6 |
| `ce6c864f` minus original nested wiring | 9824, nested recursors | 362 | 46 |
| Same control plus this wiring | 11086, theorem work budget | 413 | 49 |

The last two rows use the **same unmodified input** and the same experimental
support for earlier declarations. The script reverses only the four old
kernel hooks, then applies the new hooks and nested module from the integrated
build. The trial predates `Checker::push_telescope`; its scratch copy uses
`Terms::uniform` plus scoped `push_type` for that one check. Neither the
adapter nor other trial changes belong in production. The full prefix is
not accepted. The diagnostic comparison does not show that `a990e938` can
pass record 352, or replace published-head Arena, Mathlib or performance gates.

R-1296 passed 164 checkout and 235 integrated workspace tests and reproduced
the paired stops and `syntax_registration_is_atomic`. On the assembled
`a990e938` tree, Kani 0.69.0 (CBMC 6.11.0) verified all 60 harnesses with
164/164 cover properties satisfied: 52 existing harnesses, six probe harnesses
and `temporary_rollback` and `restored_constructor` (two covers each). These
bounded checks apply to the production overlay, not the experimental trial.

In R-1283 the trial release binary accepted the 9824 prefix, rejected three
separate index mutations and a changed recursive operand (exit 1), and
declined the full diagnostic input (exit 2). The pinned Lean differential
remains a separate integration gate.

## Direct integration

Keep #53 → #54 → #55 order and existing review and CI gates. The tested
API is `a990e938` (`Formation`, `Terms`, `Checker::push_telescope` and
`CheckedGroup::publish`). Use #39 `264023d2` for classification, its recursive
probe visibility changes, fixture, tests and counting helper; use #34
`27b7b63d` for specialization, term operations, fixtures and tests. The
assembly in `scripts/replay-nested.sh` lists the exact prerequisite paths.
It takes the proof scripts from `a990e938`, not the older probes.

With those paths present and the new files from this change, apply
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

## Checked boundary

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

- AC-1: `syntax_registration_is_atomic` checks the real group, reordered
  declarations, all three forged index counts, all seven forged rule bodies,
  swapped types and rules, a changed call and unchanged prior signatures.
  The integrated tests cover strict positivity, parameter mapping, collisions
  and unsupported cases. Test: `bash scripts/replay-nested.sh`
- AC-2: Require the paired 9824 → 11086 advancement, independent integrated
  checks and the real group test, not merely a successful progress reporter.
  Test: `bash scripts/replay-nested.sh`
