# LEAN-3: export record dispatch

The local profile and [runner](../bench/README.md) timings are diagnostics.
The [independent comparisons](#factory-pr-4-measured-revision) below measure
retired instructions, not a Mathlib score. Both use the merged checker
`43df77be5209b6047017b23d5f627f6c9316ffb4` (including dependent application)
as the baseline, not the earlier uncommitted timing observation.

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

### Factory PR #4: measured revision

The operator relayed the existing dispatcher results in LEAN-3 P-105 for
base `43df77be5209b6047017b23d5f627f6c9316ffb4` and measured head
`38dfd371d460b8070575bcff9728d48ab49c7743`. **The guard passed for that
head only.** VF-6 (VA-1) passed on the head for binder arithmetic only.
Both arms of both comparisons passed all six controls: valid `0`, invalid
`1`, unsupported `2`, truncated `1`, identity `0`, scope `1`. Factory CI
passed, including both bounded Kani harnesses. Review E-23 confirmed
unchanged coverage and proof scope.

| Comparison | Verdict | Median retired user instructions, base → head | Reduction | Elapsed ms, base → head | Peak RSS KiB, base → head |
| --- | --- | ---: | ---: | ---: | ---: |
| VF-9 genuine (VA-4) | Pass | 369,473,402.5 → 118,365,505 | 67.96% | 29.7383 → 10.2484 | 3280 → 3276 |
| VF-8 synthetic (VA-5) | Pass | 2,425,402,771 → 568,753,507.5 | 76.55% | 185.5132 → 43.5285 | 5328 → 5120 |

Each column below lists one arm's 12 interleaved instruction samples in
report order. For each workload separately, the largest head count is
below the smallest base count (12/12 pairs lower). Reduction is
`100 × (1 − median(head) / median(base))`; elapsed time and RSS are diagnostic.

| Pair | VF-9 base | VF-9 head | VF-8 base | VF-8 head |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 369472133 | 118361366 | 2425400904 | 568754573 |
| 2 | 369467212 | 118369058 | 2425409140 | 568751632 |
| 3 | 369469242 | 118363192 | 2425403122 | 568759444 |
| 4 | 369479734 | 118373730 | 2425401607 | 568755592 |
| 5 | 369473721 | 118366662 | 2425399362 | 568753227 |
| 6 | 369473175 | 118360309 | 2425404991 | 568753788 |
| 7 | 369473244 | 118369701 | 2425404988 | 568754876 |
| 8 | 369477344 | 118360751 | 2425406972 | 568752525 |
| 9 | 369479170 | 118369314 | 2425402420 | 568755150 |
| 10 | 369473561 | 118364348 | 2425405177 | 568753163 |
| 11 | 369465371 | 118368208 | 2425400765 | 568751865 |
| 12 | 369473733 | 118364162 | 2425402382 | 568753042 |

| P-105 artifact | SHA-256 |
| --- | --- |
| VF-9 workload | `add28a7fabf34d5be9bff1c2e7ef872d8ea6ca3927336f9dd99cce0960f62a82` |
| VF-9 protocol | `6f2ba61201ef097b80ffa9051666a89585fe8706fd523b66cadad75c829c568d` |
| VF-8 workload | `7b7ab2365e093e8c76c8f915999bdb7a9c79be6d5b9024648707f3dd2787a956` |
| VF-8 protocol | `455cb8b53b93dc93e97afa52e5fba2278f06920a81a41ee94c898579212b4692` |
| Base executable (frozen rebuild) | `54f17fa2d6848dad302d9c4c039e9487c3fac015d6cd91cd73d2f200b7742090` |
| Head executable (frozen rebuild) | `998c68d076bf1398b32e947aac4264e8cda9ce734751d0ffb798e26385a34c08` |

The original temporary measurement binaries were removed. The operator
hashed separate frozen release rebuilds using the same collector recipe,
not the measured binaries or the local builds above. Any later revision,
including a documentation-only update, needs fresh automatic VF-6, VF-9
and VF-8 reports against the pinned base, passing CI and independent review.

# LEAN-5: paired theorem and proof binders

The merged dependent-application baseline
`9cbe48d8f25a3d7a0008c2501ed7ee215dfcb263` calls `check_domain` twice per
matching position, not three times: once during formation and once during
lambda inference. A test-only counter at `check_domain` entry measured these
calls through `check_export` on the fixture and the unchanged local
[v1.0.0 streams](../bench/README.md). Release builds have no counter.

| Input | Separate | Paired | Removed |
| --- | ---: | ---: | ---: |
| Identity | 4 | 2 | 2 |
| Local projections | 1,464,320 | 732,160 | 732,160 |
| Local shared | 765,952 | 382,976 | 382,976 |

For each frozen workload, the 71,680 matching positions reported in LEAN-3
P-103 imply 143,360 → 71,680 domain checks for those binders. This is a
deduction, not a measurement of instructions or an estimate of speedup.

AC-2: Compare [paired and separate walks](soundness.md#paired-binders-lean-5)
and check the fixture count. Test: `cargo test --locked --lib kernel::tests`

AC-3: Apply the [matched-head guard](#ac-3-matched-head-instruction-guard)
to **this PR only**. On `item:LEAN-5` check the operator's VF-6 on the exact
head and VF-9 and VF-8 against its immediate pinned base. Require the same
VM, frozen release recipe, workload and protocol hashes for the two respective
4,096-theorem inputs, 12 alternating observations per arm per workload and
all six controls on each arm. Record both instruction medians and percentage
change, time and peak RSS separately for each workload. Recheck coverage,
adversarial verdicts, implementation proofs and CI. A change to either commit
invalidates the comparison. Test: LEAN-5 matched-head instruction guard

AC-4: Retain only if AC-3 passes, VF-9 shows a clear gain and VF-8 shows no
supported regression. Never pool results or substitute elapsed time. Hold
for missing evidence and report inconclusive results separately. For a
measured loss or demonstrated lack of benefit, discard the change and keep
the conclusion on the board. Test: LEAN-5 independent VF-9/VF-8 retention review

# LEAN-74: canonical binder field decoding

R-1308 used parent `eef75463ee4932f5950d07bb4b23786732f87c82` (#52),
not the #53 observation. In the parent, `canonical_binder::field` including
its callees accounted for 38.54% of synthetic and 17.89% of genuine Callgrind
instructions. Compare three **independent** replacements of the colon search:
scan bytes for a closing quote, select a key by initial bytes then validate
it, or match complete quoted keys including the colon at each dispatch site.
Only the last remains. It consumes nothing on a key mismatch. Field order,
required fields, integer checks and fallback to typed JSON parsing are unchanged.

Local diagnostics: Rust 1.100.0, `cargo build --locked --release`, same VM,
operator-supplied 4,096-theorem stdin streams (workload digests as in P-105).
One Callgrind 3.22 run per cell, separately from 12 timed rounds on CPU 4
after two warmups, reversing arm order each round. Report simulated Ir,
median wall ms including process startup and GNU time, and max RSS KiB.
All arms returned 0 on both streams and identity, 1 on wrong, out-of-scope
and truncated inputs, and 2 on the axiom control.

| Arm | Synthetic Ir | ms | KiB | Genuine Ir | ms | KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Parent | 372,896,694 | 111.434 | 7,204 | 71,544,833 | 17.942 | 4,724 |
| Byte scan | 322,133,228 | 107.742 | 7,208 | 67,476,003 | 18.004 | 4,728 |
| Initial bytes | 330,365,091 | 110.985 | 7,208 | 68,060,678 | 17.962 | 4,728 |
| Complete tokens | 289,456,523 | 93.799 | 7,160 | 64,275,113 | 17.840 | 4,664 |

AC-1: Complete tokens win locally (22.38% and 10.16% fewer simulated Ir).
These are **not retired counts**. Retention requires private paired reports on
the published revision against the pinned parent, same release recipe, frozen
protocols, all controls, 12 interleaved samples per arm, RSS and time. Require
a VF-8 retired-instruction reduction beyond noise and no material VF-9
regression. Hold for missing evidence or a changed pair.
Test: LEAN-74 matched-head VF-8/VF-9 instruction guard and VF-6 arithmetic guard

AC-2: In R-1308 only, `eef75463` and `3545acea` matched exit status and
byte-for-byte stdout and stderr on all 493 frozen cases
(64 good accepted, 41 bad invalid, 28 bad malformed, 360 unsupported) and
accepted 576 identity binder permutations including noncanonical whitespace.
Separately, `mathlib-11260.ndjson` matched: 196 records accepted, record 197
and the full prefix returned `unsupported: expression` (2); no claim about
later records. All 41 Kani harnesses passed with 117/117 covers; parsing
remains outside the proof boundary. Repeat on each pinned pair; require
unchanged decisions, diagnostics and proof coverage. Test:
`cargo test --locked --lib binder_tests`, separate paired Mathlib prefix
and full Mathlib replays, `bash scripts/check-proof.sh` and both checks below.

Use the frozen `cb9adefe` archive and the two locked release binaries.
`check-arena.py` checks verdicts, not byte equality: it ignores stdout and
reduces invalid and malformed diagnostics to categories. The second replay
compares the exit code and both unmodified byte streams for each input.

```sh
python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD" &&
python3 - "$ARCHIVE" "$BASE" "$HEAD" <<'PY'
import subprocess, sys, tarfile

def observe(binary, data):
    run = subprocess.run([binary], input=data, capture_output=True, timeout=30, env={})
    return run.returncode, run.stdout, run.stderr

archive, base, head = sys.argv[1:]
count = 0
with tarfile.open(archive, 'r|gz') as cases:
    for case in cases:
        data = cases.extractfile(case).read()
        if observe(base, data) != observe(head, data):
            raise SystemExit(f'{case.name}: status or output mismatch')
        count += 1
if count != 493:
    raise SystemExit(f'expected 493 cases, got {count}')
PY
```
