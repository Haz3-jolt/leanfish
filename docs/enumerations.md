# Empty types and enumerations: isolated prerequisite

**No release authorization.** On `a27137e`, `const` declines before even the
first inductive in these examples. The test-only checker in
`src/export/inductive/enumeration.rs` returns `Result<(), CheckError>`, not
an environment entry, a stream verdict or permission to reduce.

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
constructor result to be exactly `T` with no universe arguments. In this
fragment there is no recursive argument to justify by positivity.

Use the normalized closed sort, not `hasLargeElim`, to determine elimination:

| Group | Motive | Recursor universe parameters | Rules |
| --- | --- | --- | --- |
| Empty, including an empty proposition | `T → Sort u` | `u` | none |
| Nonempty data | `T → Sort u` | `u` | one per constructor |
| Multi-constructor proposition | `T → Prop` | none | none |

Check `Π (M : T → Sort u) (b₀ : M c₀) … (bₙ₋₁ : M cₙ₋₁) (t : T), M t`
with `Sort u` replaced by `Prop` for small elimination. At minor `i`, `M` is
bound variable `i`; at the result it is `n+1`, and `t` is `0`. For each rule
look up the tag `i` by canonical constructor identity, not rule array order.
Check the *same* motive and minor domains on the RHS lambdas, followed by
exactly bound variable `n-1-i`. A swapped branch can pass a constant-motive
application type check but violates this equation. The walk checks generated
syntax, not general conversion. More than one million minor visits across
RHSs, or an arity shortfall ending in an application, declines.

## Evidence and limits

`enumeration_telescope` proves the actual prefix walk against an unrolled
specification for 0, 2 and 3 constructors with arbitrary names, classified
domains and missing steps. `enumeration_elimination` checks the policy for
all machine-word counts except one and checks the selector against the wider
equation `tag + index + 1 = n`. Both Kani harnesses passed, with all five
cover goals. These are not proofs of decoding, classification of arena nodes,
the major/result check, general telescope induction, registration or consistency.

`tests/fixtures/enumeration.ndjson` is an independently written `Switch`
example. The existing Lean export `inductives.ndjson` supplies `Hollow`,
`Sprout` (unsupported) and `Truce`. Tests retain flags that the release
decoder discards. To reserve expression IDs on this base, the fixture reader
uses an out-of-scope variable for each constant and a separate ID-to-name
lookup for bare constants only. Parameter lookup uses decoded `param` records.
No variable alone can supply a constant. The reader stops at a definition or
theorem and is not a stream checker. An ignored build probe using LEAN-12
`ae636c89`'s arena and actual `Expr::Const` nodes gave the same tutorial results.

`bash scripts/check-enumerations.sh` requires the [pinned Lean toolchain](../tests/fixtures/README.md).
It checks four inductives, source-level computation and five invalid uses,
then checks the generated groups in isolation and the locked release decline.
Lean generates recursors; the forged wire records are Rust mutations, not
Lean inputs. **Fresh Lean differential pending:** the toolchain is absent
and provisioning was denied. The checked-in exports do not replace that run.

## Public replay

```bash
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
mkdir -p target/arena
tar -xzf "$archive" -C target/arena --wildcards 'good/tutorial/03[678]*' 'good/tutorial/06[234]*' 'bad/tutorial/073*'
cargo build --locked --release
head="${CARGO_TARGET_DIR:-target}/release/leanfish"
for file in target/arena/{good/tutorial/{03[678],06[234]},bad/tutorial/073}_*.ndjson; do
    echo "$file"
    "$head" <"$file" || echo "release: $?"
    cargo test --locked --lib inspect_enumerations -- --ignored --nocapture <"$file"
done
```

| Tutorial | First release stop (line) | Isolated groups only |
| --- | --- | --- |
| 036, 062 | `const` (10) | empty data passes |
| 037, 063 | `const` (7) | two constructors pass |
| 038, 064 | `const` (7) | same, then `TwoBool` has fields and declines |
| 073 | `const` (9) | empty proposition passes, LEAN-11 rejects the next recursor counts |

All seven raw exports exit 2 with **zero verified declarations**. As extra
isolated checks, dependency-renumbered groups at `good/perf/grind-field-kernel-cancel`
line 1619 (`Ordering`, three constructors) and `good/perf/magma-string-n4`
line 11011 (`FirstByte`, five) passed. Replacing each last RHS with the first
failed the selector. These are not decisions on the containing exports.

Local paired locked releases against `a27137e` on cb9adefe: 258 good declines,
227 bad declines, eight bad rejections (five invalid, three malformed) on
both sides. **Zero gains, losses, wrong decisions or errors.** No full
Mathlib data was mounted. Independent integrated results remain outstanding.

## Integration gate

The LEAN-15 draft `3e86fde176ba` is absent from this checkout. On provider
refresh, replace the fixture lookups with the shared arena, retain the flags
in production and feed only a successful group to LEAN-15's `CheckedGroup`
builder. Its original three-signature contract needs `n+2` signatures (type,
constructors in tag order, recursor). Preflight all names before one atomic
publication. Do not add another environment or enable application reduction
without a checked major and the corresponding kernel proof.

Have the independent runner set `base` and `head` to the paired locked binaries,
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
