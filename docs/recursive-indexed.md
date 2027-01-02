# Changing indices in direct recursive constructors

A recursive field can use different indices from the constructor's result.
The family parameters, by contrast, must stay fixed. The
[constructor probe](../examples/recursive_indexed/main.rs) checks this
**prerequisite**, not a whole export. It reuses `examples/recursive/input.rs`
for strict JSON records and backward table references. It has no declaration
environment and no path into
`leanfish` acceptance. Exit 0 reports constructor evidence only; exit 1 reports
malformed input or a rule violation; exit 2 declines an unresolved prerequisite.

## Rule and limits

* One final safe, monomorphic, non-nested family in `Prop` or `Type`, format
  3.2.0, input at most 1 MiB. Decline oversized input before decoding UTF-8,
  even if the read limit splits a character. Check 0–2 parameters, 1–2 indices,
  1–8 listed constructors and 0–8 fields per constructor. Check the family telescope,
  constructor ownership, parameter domains and field domains before using them.
  Ordinary domains are `Prop`, `Type` or a local previously bound at one of
  those sorts. Decline `Type` fields in a `Type` family. Other field types
  must be direct applications of the family.
* For each recursive field and the final result, require the owner at the
  empty universe instance with exactly the declared arguments. Resolve
  de Bruijn index `i` to slot `depth - 1 - i` at **that** occurrence. Parameter
  argument `j` must select original slot `j`. Using the result depth for a
  field would count the field itself and possibly later fields.
* Mark self references bottom-up through both edges of applications, products
  and lambdas, regardless of the universe instance or `isRec`. Reject any
  marked index before restricting the remaining indices to locals. Check
  each local's actual domain against the index domain, substituting the
  selected slots of earlier indices for dependent domains. No equality
  between the field and result index vectors is required. `ConstructorEvidence`
  retains zero-based field ordinals and the separate vectors of binder slots.
  In `Carry.step`, the very same expression IDs `[13, 7]` mean `[0, 2]` in
  the field and `[1, 3]` in the result.
* No conversion, global lookup, general positivity, higher-order recursion,
  mutual groups, equality specialization or projections. Unsupported syntax,
  unresolved heads and nonlocal index computation do not supply evidence.
  Recursor declarations, elimination flags and computation rules are **not**
  verified by this probe; it does not infer permission to register a group.

## Reproduction

Start with Rust 1.100.0 and Cargo's default target directory. The
[Rust tests](../tests/recursive_indexed.rs) exercise the probe. The last
command runs the release checker on the same `Shift` fixture. Expect silent
success, not a probe diagnostic.

```bash
cargo test --locked --test recursive_indexed
cargo build --release --locked
target/release/leanfish < tests/fixtures/recursive-indexed.ndjson
```

For the [three-way comparison](../scripts/check-recursive-indexed.sh), put
Lean 4.38.0-rc1 (`4b0b4e9`) and its `leanexport` and `leanchecker` on `PATH`.
Set `ARCHIVE` to the [checksum-verified frozen Arena archive](performance.md#local-arena-replay).

```bash
bash scripts/check-recursive-indexed.sh "$ARCHIVE"
```

The differential builds locked release binaries and compiles
`tests/fixtures/RecursiveIndexed.lean`. It compares `Shift` and `Carry` exports
byte-for-byte with `recursive-indexed.ndjson` and `recursive-indexed-dependent.ndjson`;
`Stride` is generated temporarily. The tests clone the `Shift.step` telescope
with one altered application or change `Carry α β y` to `Carry α α y` for
`y : β`, preserving backward edges, arity and the original recursor. Each
case goes unchanged to `leanchecker --from-export /dev/stdin`,
the isolated probe and release `leanfish`. The `recursion-flag` control changes
only `Shift`'s `isRec` to false. The script checks these outcomes:

- Lean and Leanfish accept `Shift`, `Carry` and `Stride`. The probe passes
  all three, including the cases with different indices.
- For `result-parameter` and `field-parameter`, Lean rejects the parameter
  application. The probe finds a nonuniform parameter. Leanfish reports
  `invalid: inductive eliminator or rule`.
- In `result-index` and `field-index`, the probe finds the family in its
  own index. Lean rejects the return type and the occurrence in argument 4,
  respectively. Leanfish reports `invalid: recursive family in index` for both.
- For `dependent-index`, Lean finds an application type mismatch, the probe
  rejects the index type and Leanfish reports `invalid: product type mismatch`.
- **`recursion-flag` passes the probe.** Lean rejects the inductive type.
  Leanfish declines with `unsupported: inconsistent recursion flag`.

In `bad/tutorial/053_inductInIndex.ndjson`, `F (F (∀ p : Prop, p))` occurs
despite `isRec = false`. Lean rejects the return type and the probe finds a
self-reference in the index. Leanfish stops for a different reason: the
zero-motive recursor gives `malformed: inconsistent recursor parameters`.

Three projection controls have additional records, so the probe declines
them. Lean and Leanfish accept `good/tutorial/095_projDataIndexRec.ndjson`.
Lean rejects projections 1 and 2 in `bad/tutorial/096_projIndexData.ndjson`
and `bad/tutorial/097_projIndexData2.ndjson` respectively. Leanfish reports
`invalid: projection receiver type mismatch` for both. These controls test
integration, not the probe's constructor checks.

## Implementation proofs

Follow the [Kani 0.69.0 setup and proof commands](soundness.md#machine-checked-obligations).
The [standalone harnesses](../examples/recursive_indexed/spine.rs) call the
same functions as the probe, with unwind 7:

* `uniform_prefix_at_depth` checks splitting chains of 0–5 applications
  (argument IDs are positions), the order at exact saturation and acceptance
  of the prefix against explicit 0/1/2-parameter patterns. Variable lookups
  are arbitrary optional indices, with 0–8 prior fields and 1–2 index slots.
  Covers include two uniform parameters, a changed parameter and different
  in-scope field/result slots under the correct shifted parameter.
* `no_family_in_indices` checks the bottom-up flags and suffix test against
  reverse reachability from one or two arbitrary roots of a five-node DAG
  with strictly backward binary edges. Covers include a nested occurrence
  and a family reference outside both index subgraphs.

At `06d268f35dd7` both harnesses passed, with all five cover goals reached.
That tree was merged as `6a2839ef0a02`. These results assume correct node
classification, telescope counts and
table ordering. They do not prove parsing, domain inference, dependent
substitution, the entire constructor validator or release soundness.

## Release boundary and coverage

The release checker validates indexed constructors independently during
[formation](../src/export/inductive/formation.rs). `Formation::application` checks the
parameter prefix with `Terms::variable` (the generic `inductive eliminator or
rule` diagnostic) and rejects family references in indices. `constructor`
checks field types and calls `Checker::check_indices` on the result.
`Inductive::check_semantics` still requires flag and eliminator checks
before returning a checked group. In particular, the `recursion-flag` control
passes the probe but stops at `Formation::flags` with exit 2. The probe's
bounded proofs do not establish those production checks.

### Paired replay

Adding the probe didn't change the release binary. In a **historical local
replay** of `edc9e216395f` against `ff97045f536b`, the two locked builds
were byte-identical. Every verdict stayed the same on the frozen `cb9adefe`
archive. Of 258 good inputs, both accepted 177. Of 235 bad inputs, both
reported 129 invalid and 29 malformed. That gives 335 correct decisions
and 158 declines in 493 cases, with no wrong answers or execution errors.
This isn't an official score or a measurement of today's checker.

The first reason for declining was also unchanged:

- A positive natural recursor stopped conversion on a `Node::Nat` major
  premise in 42 good and 33 bad inputs. For the later rule, see
  [natural literals](naturals.md).
- Nested inductive recursors and unsupported declarations each stopped
  10 good and 10 bad inputs. The scoped product limit stopped 18 good and
  2 bad inputs. Axioms stopped 1 good and 4 bad inputs.
- The other declines were all bad inputs: unchecked natural type (7),
  definition safety (4), expression (2), 3.1.0 constant (2), mixed mutual
  universes (1), inductive result requiring reduction (1) and product
  requiring conversion (1).

Both builds already accepted `bugs/nat-log2-not-native` and `other/nat-lit-ble`
and rejected `bugs/nat-log2-not-native-bad`. None was a gain from the probe.

To reproduce the comparison, use `ARCHIVE` as above and a checkout with
both commits available locally. The second commit is in the history of
pull request 79, not the squashed commit on `main`. If needed, fetch
`refs/pull/79/head` from the upstream repository. Run this Bash block from
the repository root. It builds each revision in its own directory under `target`.

```bash
set -euo pipefail
BASE_SHA=edc9e216395fed44cde086b28375d9dffd83b43a
HEAD_SHA=ff97045f536bdd72f4875563dde51e3f0c4d4c49
git merge-base --is-ancestor "$BASE_SHA" "$HEAD_SHA"
mkdir -p target
pair=$(mktemp -d target/replay.XXXXXXXX)
for revision in "$BASE_SHA" "$HEAD_SHA"; do
    mkdir "$pair/$revision"
    git archive "$revision" | tar -x -C "$pair/$revision"
    cargo build --locked --release --bin leanfish \
        --manifest-path "$pair/$revision/Cargo.toml" --target-dir "$pair/$revision/target"
done
python3 scripts/check-arena.py "$ARCHIVE" \
    "$pair/$BASE_SHA/target/release/leanfish" "$pair/$HEAD_SHA/target/release/leanfish"
```

For a new comparison, start from a clean checkout of the published head.
Fetch both revisions and substitute their full commit IDs. Confirm the base
and head still match the public revisions before and after the run. If either
moves, repeat. Report all transitions and first declines, including any lost
decisions, wrong answers or errors. The archive excludes full Mathlib;
report that stream separately, never counting a checked prefix as success.

### Check a change

Run the [contributor checks](../CONTRIBUTING.md) on the same revision,
including the release suite and the three-way comparison above. For the
additional proof and differential checks, use the Kani prerequisites and set
`OLD_BIN` and `NEW_BIN` to the Lean 4.37.1 and 4.38.0-rc1 `bin` directories
respectively. Keep `ARCHIVE` set to the frozen file.

```bash
bash scripts/test-kani-setup.sh
bash scripts/test-application-and-substitution.sh
export PATH="${NEW_BIN:?}:$PATH"
bash scripts/check-nat-ble.sh --fixtures
python3 scripts/check-nat-eligibility.py "$ARCHIVE" target/release/leanfish
bash scripts/check-indexed.sh
bash scripts/check-wide.sh "$ARCHIVE"
bash scripts/check-products.sh
bash scripts/check-export31.sh "$OLD_BIN" "$NEW_BIN"
```

`test-kani-setup.sh` checks concurrent setup and proof runs with simulated
tools, then runs the real combined proof suite. On the historical pair,
the two constructor harnesses raised the proof command count from 81 to 83.
By `6a2839ef0a02`, `scripts/test-kani-concurrency.sh` required at least 84
distinct invocations per simulated run: the 82 on `6c5e312d1ef8` (including
`optional_field_annotation`) plus the two constructor harnesses. It checks
the exact commands for `decimal_comparison`, `uniform_prefix_at_depth` and
`no_family_in_indices` and the `nat_eligibility` names `addition_and_scope`,
`multiplication_dependency` and `ordered_equality`. The runner now checks
four more commands for [head beta reduction](beta.md#implementation-proof).
The separate `test-application-and-substitution.sh` requires zero failed
properties and all six covers for that harness.
Compare the actual proof invocations, not just totals. Keep the full
[application obligation](soundness.md#application_and_substitution), quotient,
delta and natural eligibility proofs alongside both constructor harnesses.
The simulated runs don't prove these properties. Require the real proofs,
independent replay without losses, wrong answers or errors, CI and independent
review on the same revision.
