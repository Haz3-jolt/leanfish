# LEAN-73: indexing checked declarations

## Local comparison

The isolated parent is `eef75463ee4932f5950d07bb4b23786732f87c82` (#52).
The #53 observation of 65,899,632.5 retired instructions is **not** a control.
On both exports, Callgrind attributed 4,164,341 instruction references (Ir)
to `kernel::check_declaration`, 290,816 to `Scope::new` and 2,025,042 to
hashing `&NameId`. The binder loop overlaps #53–55. Instead, both trials
independently replaced just the declaration map. Both left 704,512 Ir in
`&NameId` hashing; removing that cost alone did not predict the winner.

Each arm used `cargo build --locked --release` (rustc 1.100.0, x86-64),
saved separately and fed each unchanged 4,096-theorem stream on stdin.
All accepted silently. Ir is the median of three Callgrind 3.22.0 runs
(`valgrind --tool=callgrind "$binary" < "$input"`). Native elapsed time
and peak RSS are medians of separate 24-run batches on logical CPU 3 after
two warmups, reversing arm order each round. Elapsed includes process
launch and wait; RSS is GNU time `%M`. The VM was shared and busy; these
are diagnostics, **not** retired-instruction measurements.

| Input | Declaration storage | Ir | Change | ms | KiB |
| --- | --- | ---: | ---: | ---: | ---: |
| VF-9 genuine-v1 | Parent `HashMap` | 71,550,538 | — | 12.764 | 4,660 |
| VF-9 | `BTreeMap` ordered by numeric ID | 72,157,455 | +0.85% | 12.782 | 3,990 |
| VF-9 | Dense signatures + name slots | 69,042,506 | −3.51% | 11.991 | 3,954 |
| VF-8 bench-v2 | Parent `HashMap` | 372,894,958 | — | 107.912 | 7,138 |
| VF-8 | `BTreeMap` ordered by numeric ID | 373,620,350 | +0.19% | 106.532 | 7,068 |
| VF-8 | Dense signatures + name slots | 370,455,802 | −0.65% | 107.320 | 6,806 |

The tree lost on both inputs and was discarded. The dense candidate's
largest Ir was below the smallest parent Ir on both. Local SHA-256:

| Artifact | Digest |
| --- | --- |
| VF-9 | `add28a7fabf34d5be9bff1c2e7ef872d8ea6ca3927336f9dd99cce0960f62a82` |
| VF-8 | `7b7ab2365e093e8c76c8f915999bdb7a9c79be6d5b9024648707f3dd2787a956` |
| Parent executable | `222397f7b943a79ee3e106c9cbf79e70ef2fdf69351b29389222ebb2aca50e20` |
| Tree executable | `1a6224fd54de029c530471c2a053674eb9c6949b48ca2708a2e57a6966005720` |
| Dense executable | `b071c75d3050a03761b22659c239ce0cac9cc0d080c49f4a5c2db62c590b9f93` |

## Lookup boundary

The decoder still checks consecutive name records and resolves references
to canonical IDs **before** publication. Thus a raw out-of-range ID cannot
size the table. Aliases share a slot; distinct IDs never hash or truncate.
The cost of sparse names is one `usize` per position through the largest
published ID, not a full signature per name. The per-stream signature vector
only grows. A new slot records the next vector index; resizing fills holes
with `usize::MAX`, which cannot index a vector. Both lookups are checked.
Replacing a key preserves its index. Production still rejects duplicates
before insertion and validates the entire group before publishing any member.
No inference, context, level, substitution or cross-stream result is cached.
This is a representation argument and executable regression coverage, not a
new formal proof of the decoder or allocator.

## Paired checks

`python3 scripts/check-arena.py "$archive" "$base" "$head"` on the frozen
`cb9adefe` archive returned 64 accepts, 41 invalid, 28 malformed and 360
declines on each arm. All 493 (exit, stdout, stderr) triples matched, with
zero wrong or lost decisions. The release `structures::frozen_progress`
reports matched by path: 43,948 parsed, 2,631 signatures, 757 groups.
The **separate** `mathlib-11260.ndjson` prefix (SHA-256
`511f5c32855249382ff5780dd6054d9bca3d7e2fe82601839ef5e6655ace5e1a`)
stopped on `proj` at record 197 on both arms, 13 signatures in four groups,
exit 2 `unsupported: expression`. This is not full Mathlib acceptance.

To compare progress, run in each checkout with the same sorted absolute
paths on stdin, first all 493 and then just the prefix. Compare the two
output files for each input set using `diff -u`:

```sh
set -eo pipefail
cargo test --release --locked --lib structures::frozen_progress -- \
  --ignored --exact --nocapture < "$paths" | grep -E '^/|^inputs=' > "$report"
```

## Retention (pending publication)

- AC-1: Require the [matched-head guard](performance.md#ac-3-matched-head-instruction-guard)
  on the exact published parent/head, with frozen protocols, matching input
  and binary hashes, six controls and 12 interleaved retired user instruction
  samples per arm per workload. Record both medians, deltas, elapsed and RSS.
  Hold for missing evidence, VF-9 gain within noise or material VF-8 regression.
  If the candidate loses, discard it and profile the remaining group membership
  hashing independently on the integrated parent. Test: LEAN-73 paired VF-9/VF-8 matched-head guard (P-8689)
- AC-2: Fail on any changed verdict, diagnostic, first stop or verified count
  across the 493 cases or separate Mathlib prefix. Require VF-6, CI and
  existing proofs on that same pair. Check sparse and out-of-range IDs,
  duplicates, alias collisions, group atomicity and stream isolation.
  Test: `declarations::tests::sparse_publication_preserves_names_and_rejects_aliases`,
  `bash scripts/check-release.sh "$head"`, `bash scripts/check-proof.sh`,
  `python3 scripts/check-arena.py "$archive" "$base" "$head"` and paired
  `structures::frozen_progress` reports (`diff -u "$base_report" "$head_report"`)
