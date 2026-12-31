# LEAN-3: export record dispatch

Local diagnostics, not a retired-instruction result or a Mathlib score.
The pinned checkout and unchanged [runner](../bench/README.md) were
`43df77be5209b6047017b23d5f627f6c9316ffb4` (including dependent application).
The candidate is identified by source and binary below; Factory assigns its
PR revision after snapshotting. Neither the earlier timing observation nor
an older checker revision was used as a baseline.

## Attribution

Median milliseconds over 12 trials on logical CPU 5. A temporary, separate
release diagnostic rotated five cumulative passes over the same in-memory
bytes. Each pass starts from scratch: `read_line` with a reused string,
JSON syntax (`IgnoredAny`), typed `from_str::<Line>`, `Decoder::next_record`
through EOF with a fresh arena, or `check_export` including declaration and
kernel checks. Intermediate outputs went to `black_box`; full checks had to
succeed. These are estimates, not additive or isolated function timings.

| Input and arm | Read | Syntax | Typed | Decoder | Full |
| --- | ---: | ---: | ---: | ---: | ---: |
| projections base | 0.87 | 4.64 | 37.06 | 41.62 | 64.95 |
| projections candidate | 0.91 | 4.59 | 8.27 | 11.69 | 33.69 |
| shared base | 1.12 | 5.70 | 46.71 | 51.32 | 70.00 |
| shared candidate | 1.13 | 5.66 | 9.92 | 13.37 | 30.49 |
| genuine identity × 1,000 base | 0.26 | 1.21 | 9.89 | 10.31 | 10.60 |
| genuine identity × 1,000 candidate | 0.29 | 1.17 | 2.23 | 2.57 | 2.96 |

Typed input accounted for about 62% of full time across the two local valid
streams. Hypothesis: buffering each record and retrying untagged alternatives
constructs errors even on valid input. The change decodes each map entry as
one typed `Field`, checks the index/payload pair in either order, and requires
the map to end. No error-based variant search or first-key assumption.
For unsupported forms, flattened extras and literal values still undergo
JSON decoding: skipping them outright can hide invalid numbers or surrogates.
The [proof boundary](soundness.md) is unchanged; parsing is not proved.

## Paired release results

Intel Xeon Platinum 8488C VM, Linux 7.0.0-1021-aws, x86_64-unknown-linux-gnu,
Rust/Cargo 1.100.0 (rustc 0ef1bc386, LLVM 23.1.5), no extra Rust flags,
Python 3.12.3, GNU time 1.9, perf 7.0.14. Built both with
`cargo build --release --locked --offline -p leanfish`, saving each binary
before rebuilding. SHA-256:

| Artifact | Digest |
| --- | --- |
| Cargo.lock | `a0a7eeffba21c9554b286500f3c2098ed2703a2f70ee82aac3e92c7c09b2cedc` |
| Candidate src/export.rs | `32ff7319cbbd8d07a2ecd87d5bb56e5dee82e494d2a89c2e889ffc0c77f69eb7` |
| Base executable | `8a00124a4c0a62cc2c6122413f92fb02e61650499f1abf8a428c1876548a6d4a` |
| Candidate executable | `4369cda6e485f81ed082e9eb97e8b9f98a03c385c74a484a857fa5cbad1b4f1a` |
| Local corpus v1.0.0 | `25aca31c52fc9a024b2717d5062696139eb1c5744e2d469d35be7c77be45a1f8` |
| Genuine identity | `2e2f904a08d5b6617c806805aa3da13df65e8b276cb3177066ffa4947efc3282` |

Run `taskset -c 5 python3 -B bench/run.py "$BASE" --head "$HEAD" --samples 10`
once with both paths pointing at the base, then twice with the candidate.
Order alternates within each batch. Base/base medians were 141.77 and 142.12 ms;
the largest absolute paired relative difference set a 4.01% local noise floor
(rounded up). Require a larger median paired reduction and at least 9/10
improving pairs separately in each batch. `instructions:u` was unavailable
on both arms. Elapsed time and RSS are diagnostics only.

| Batch (10 pairs) | Median ms base → candidate | Median paired drop | Faster | Max peak KiB base → candidate |
| --- | ---: | ---: | ---: | ---: |
| 1 | 146.42 → 68.78 | 52.73% | 10/10 | 5252 → 5252 |
| 2 | 147.41 → 68.14 | 53.34% | 10/10 | 5268 → 5260 |

Both arms: projections/shared/identity exit 0, wrong/scope exit 1, axiom
exit 2. All 27 CLI tests passed against each release, including escaped and
duplicate keys, malformed suffixes, bad references and scope. A local sweep
of identity prefixes, field mutations and index/payload permutations matched
status, stdout and stderr on 1,531 inputs (55 accepted, 1,458 rejected,
18 unsupported). Both bounded Kani harnesses passed on each arm.

On the candidate the gap between decoder and full check now dominates the
local synthetic streams, but typed input still dominates the small genuine
fixture. Neither is the frozen genuine workload. Before another optimization,
sample the candidate on that workload to test whether typed input still leads.

## AC-3: matched-head instruction guard

Manual test on the Factory PR reports, requested in P-80 and confirmed in
P-81. Fail retention unless VF-6 passes and **both** comparisons identify
the same pinned PR base and exact head, with revision, binary and frozen input
hashes, six passing controls per workload and 12 interleaved retired user
instruction samples per arm. Check verdicts, elapsed time and peak RSS in
each report. Require a clear VF-9 genuine gain and no supported VF-8 synthetic
regression. Missing counts, an uncertain primary result, changed coverage or
verdicts, weaker implementation proofs or failing CI block retention. Never
average the workloads or substitute local elapsed time; VF-7 is disabled.

Test: matched-head instruction guard (VF-6, VF-9, VF-8 and Factory CI).
