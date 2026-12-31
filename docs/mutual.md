# Simultaneous family prerequisite (LEAN-37)

**No production authorization.** `tests/mutual.rs` compiles
`src/kernel/mutual.rs` against a fixture adapter. The release binary does
not compile this path. On base `8dbedd9c043f664f938124f93e33b2882ec64991`
`Decoder::next_record` declines `const` and `check_stream` has a duplicate
name set, not a checked environment. Do not treat a successful family check
as checking a declaration, its recursors, or the containing stream.

## Rule and handoff

`validate_family(&FamilyInput)` checks all proposed names (including
recursors) against each other and a read-only prior occupancy query. There
is no operation to insert a name. Headers may use only scoped sorts and
earlier locals, not even earlier members. After **every** header succeeds,
`FamilyScope` can resolve all their signatures while checking constructors.
It never resolves a provisional constructor or recursor. Sequential checking
would miss `Twig.grow : Bud → Twig`; publishing a prefix would leak `Twig`
if the last constructor `Bud.sprout : Twig → Twig` were supplied instead of
`Twig → Bud`. Counts and structural ownership alone cannot distinguish these.

Borrow `&ValidatedFamily` via `universes()`, `parameters()` and `members()`.
Members retain ordered indices, sort and ordered constructors. Each
constructor carries its fields and checked result; `result.target` is its
owner. `Domain::Direct` carries the recursive target and its arguments.
Slots are absolute from the start of the telescope, not de Bruijn indices.
The first `numParams` application slots must be `0..numParams` in order.
Substitute preceding actual slots into each successive index domain before
comparing the argument's type. The same application check applies to direct
fields with the target selected from the simultaneous signatures.

The only handoff is the complete value on success. On any error there is
no partial result. Neither path publishes anything. LEAN-40 can consume the
layout for mutual recursors; shared LEAN-12/15 integration must rebind the
IDs to the checked arena, check all structural and semantic prerequisites
(including positivity, generated metadata and recursor types and rules),
and authorize a single atomic commit. No successful commit or rollback is
simulated here. Nested families remain separate.

## Supported fragment and assumptions

- The adapter in `tests/mutual/input.rs` selects one fixture group, reusing
  `examples/recursive/input.rs` for strict records, resolved expression
  references and unique names and levels. It declines aliases rather than
  identifying equal names by raw index. It resolves `all`, constructor
  lists, owner/ordinal and canonical recursor names, not recursor semantics.
  It is **not** a stream checker; earlier groups are not imported, remaining
  records are not inspected, and the production structural checks remain
  required. Telescope length uses the shared inductive arity walk.
- Two to 64 members, at most 64 binders per telescope and 64 arguments per
  application. Levels are zero or a declared parameter plus successors.
  Parameter ID zero denotes the constant base. Require identical ordered
  universe names, shared parameter domains, positive successor result sort
  and exact universe instantiations. Binder names and implicitness are not
  part of domain equality. No general conversion or level normalization.
- A simple binder type is a sort or a previous local declared at a sort.
  Simple field sorts must fit the family universe by offset comparison on
  equal bases or a constant lower base. Recursive fields must be direct;
  arguments are variables only. Decline unhandled reductions, references
  outside staged types, complex domains, nonuniform recursive fields,
  nested declarations and unresolved universe bounds. The checker assumes
  the adapter's resolved tables and safe declaration flags. It does not
  claim general dependent typing, positivity or elimination checking.

## Reproduction and evidence

With Lean v4.38.0-rc1 (commit `4b0b4e960f459d46bcc702df65fcda065cba602f`)
and its `leanexport` and `leanchecker` on `PATH`, run
`bash scripts/check-mutual.sh`. It builds locked release, runs the Rust
tests, elaborates `tests/fixtures/Mutual.lean`, exports `Twig PathA` and
compares the unedited bytes to `tests/fixtures/mutual.ndjson`. The second
cycle varies the recursive index so Lean retains one index rather than
promoting it to a parameter. `BadMutual.lean` submits the wrong-owner
declaration directly to the kernel. The corresponding synthetic export
changes only expression 4's codomain from expression 1 to 2. Both are
rejected with `invalid return type for 'Bud.sprout'`. Other Rust mutations
are isolated tests, not attributed to Lean.

Local comparison: base `8dbedd9c043f664f938124f93e33b2882ec64991` and
provider merge `1b7ce3a6bcb12fa4fecf800da09c1535e75406ac` (R-350 changes
only tests and this document). The base is the merge's second parent.

| Input | Lean `leanchecker --from-export /dev/stdin` | Isolated Rust | Locked release stdin (both) |
| --- | --- | --- | --- |
| Two exported cycles | accepts | both validate | 2, unsupported: expression |
| Synthetic wrong owner | rejects | invalid owner | 2, unsupported: expression |
| `good/tutorial/045_rbTreeDef.ndjson` | accepts | not run | 2, unsupported: expression |
| `good/tutorial/071_rbTreeRef.ndjson` | accepts | not run | 2, unsupported: expression |
| `bad/other/mutual-index-member.ndjson` | rejects, unknown `Ty` | not run | 2, unsupported: expression |
| `bad/bugs/inductive-split-all.ndjson` | rejects, unknown `B` | not run | 2, unsupported: expression |

For the four controls, pipe `tar -xOzf "$archive" "$entry"` separately to
each executable. The RBTree inputs are singleton controls. Local
`python3 scripts/check-arena.py "$archive" "$base" "$candidate"` with
`/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz` and locked
release binaries gave:

| Public cb9adefe (493) | Valid accepted | Invalid rejected | Declines | Wrong | Execution errors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `8dbedd9` | 28 | 19 | 446 | 0 | 0 |
| `1b7ce3a` + R-350 tests | 28 | 19 | 446 | 0 | 0 |

Zero changed decisions, zero losses, zero newly fully checked declarations.
This local run excludes full Mathlib and the nine omitted large valid cases.
P-1496 is not integrated evidence: `0bbfe7633f25` did not contain its
comparison base `ed0932c51d12`. Before independent replay, require
`git merge-base --is-ancestor "$base_sha" "$published_sha"`. Attach the
per-input cb9adefe and separate full Mathlib results to C-35 with both
revision IDs, the four control verdicts and any omissions. Require zero wrong
decisions, losses or execution errors, CI, proofs and fresh review on that
published revision.

## Proof boundary

`bash scripts/check-proof.sh` runs Kani 0.69.0 on the same functions in
`src/kernel/mutual/rules.rs` used by the validator, with unwinding assertions:

- `family_agreement`: two ordered universe IDs, a sort and local parameter
  against a prefix of length zero to two, and arbitrary result levels
  (unwind 18, including byte comparison).
- `constructor_result`: two parameters, zero to three fields, one index,
  zero to three supplied arguments, symbolic owner, target and variable
  indices; de Bruijn conversion, ownership, length and uniformity (unwind 6).
- `instantiated_index`: two preceding slots, symbolic position and actual
  local or sort, including mismatched forms and missing positions (unwind 6).
- `complete_batch`: two members, independent symbolic header and body
  successes, complete ordered scope before any body, and complete ordered
  output iff all four checks succeed (unwind 6).

These bounds are not the runtime limits. The harnesses cover successes and
failures; they do not prove the adapter, table resolution, collision query,
full telescope traversal, field universe comparison, downstream gates,
production publication or end-to-end checker soundness.
