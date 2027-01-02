# Scoped product replay

The historical #77-only comparison used locked release builds of merged #77
(`5f3533e4`, same sources as `5cbc6db5`) and candidate `f176e746`. Frozen 493-input
archive SHA-256: `724fa9f521ab5dfe29cae682312253dbb7eb2a58fb99bf2445771cd2145e5d6a`.
Neither the archive nor the cohort list is used by the checker.

1. WHNF used to charge depth on every trip around a loop. Charge one frame
   on entry and a visit on every iteration. Nested calls still receive the
   decremented depth. With **only** this change: 339 → 347 decisions.
2. That does not fix the conversion between `n < UInt32.size` and `n < 2 ^ 32`.
   The same private proof succeeds at the first type, but at the second the
   ordinary path recursively exposes arithmetic via projections and recursors.
   [Checked closed power](naturals.md#closed-powers) bypasses that expansion
   only after validating all six equations. Combined: 184 good accepts,
   134 invalid and 37 malformed bad rejections, 138 declines. No lost or wrong
   decisions, crashes or timeouts. The two new accepts outside the cohort are
   `discarded-argument-chain` and `repeated-subproblem`.

Full Mathlib on that pair: both exited 2 at `Lean.SourceInfo` (line 9466,
`optional constructor field`).

After [#82 added optional fields](inductives.md), `6c5e312d` versus `839620ae`
again gave 339 → 355 correct decisions (+6 accepts, +2 invalid, +8 malformed),
with no regressions. Both now exit 2 on full Mathlib at `Lean.Syntax`
(line 9824, `nested inductive recursors`). The `6a2839ef` versus `a417094b`
refresh reproduced the same 493-case results and original 43 transitions.

## Original 43

Below, omit `.ndjson`. Each entry gives the baseline first declaration and
line. Stack paths are innermost first: **I** = WHNF → iota → WHNF → iota,
**P** = WHNF → iota → WHNF → project, **R** = WHNF → project → WHNF → iota,
**B** = WHNF → nat_head → reduce_ble, **C** = WHNF → reduce → compare_heads.
All five hit depth. **V** hits visits in recursive rewriting during substitution.
Same means a scoped limit at the same declaration, not necessarily the same
internal counter. Limits remain 128 frames and 100,000 visits.

| Case | Declaration : line | Path | Candidate |
| --- | --- | --- | --- |
| bad/bugs/binder-local-reuse-deferred | constEqId : 589 | I | same |
| bad/bugs/nat-pow-huge | natPowTwoHuge : 604 | P | same |
| good/bugs/nat-pow-size | natPowSize._proof_1_1 : 7024 | I | same |
| good/bugs/nat-shift-huge | natShiftRightHuge : 5665 | B | same |
| good/other/nat-lit-add | natAddLit : 478 | V | same |
| bad/other/nat-lit-add-bad | natAddLitBad : 465 | V | same |
| good/other/nat-lit-offset-whnf | natLitOffsetBeq : 565 | C | accepted |
| good/other/nat-lit-open-op | natLitOpenSub : 628 | I | same |
| good/other/nat-lit-sub | natSubLit : 561 | I | same |
| good/other/nat-pow-base-zero-one | natPowOneLarge._proof_1_1 : 2213 | P | same |
| good/perf/grind-field-kernel-cancel | cancelInv_0 : 7977 | I | same |
| good/perf/let-fold | kernel_let_fold : 5951 | R | same |
| good/perf/proj-app-lazy-delta | proj_app_lazy_delta : 2242 | P | same |
| good/perf/proj-applied-struct | proj_applied_struct_1 : 2009 | P | accepted |
| bad/perf/proj-applied-struct-arg-bad | proj_applied_struct_arg_bad_1 : 2009 | P | invalid |
| bad/perf/proj-applied-struct-bad | proj_applied_struct_bad : 1998 | P | invalid |
| good/perf/proj-cheap-struct | proj_cheap_struct : 1540 | P | same |
| good/perf/proj-stuck-struct | step12 : 878 | R | same |
| good/perf/unfold-before-literal | unfold_before_literal_1 : 1175 | R | accepted |
| bad/perf/unfold-before-literal-bad | unfold_before_literal_bad : 1179 | R | same |
| good/perf/unfold-before-literal-fallback | unfold_before_literal_fallback_1 : 1180 | R | accepted |

The remaining 22 all stop at `Char.ofNatAux`, path **P**. Only the eight
malformed cases become decisions. The other fourteen still exit 2.

| Case | Line | Candidate (later stop line if declined) |
| --- | --- | --- |
| good/bugs/str-lit-utf8 | 10207 | expression 10293 |
| bad/bugs/str-lit-utf8-bad | 10207 | expression 10293 |
| bad/bugs/string-fold-instance | 10207 | scoped product limit 10324 |
| bad/other/str-cesu8-surrogate-pair | 10191 | malformed |
| good/other/str-escape-bmp | 10191 | expression 10293 |
| good/other/str-escape-short | 10191 | expression 10293 |
| good/other/str-escape-surrogate-pair | 10191 | expression 10293 |
| bad/other/str-invalid-bytes | 10191 | malformed |
| bad/other/str-lone-low-surrogates | 10191 | malformed |
| bad/other/str-lone-surrogate | 10191 | malformed |
| bad/other/str-lone-surrogates | 10191 | malformed |
| bad/other/str-nul | 10191 | expression 10293 |
| bad/other/str-overlong | 10191 | malformed |
| bad/other/str-reversed-surrogate-pair | 10191 | malformed |
| bad/other/str-utf8-surrogates | 10191 | malformed |
| good/perf/magma-list-deep-n21 | 11297 | expression 11399 |
| good/perf/magma-list-deep-n36 | 11296 | expression 11398 |
| good/perf/magma-string-n4 | 10569 | axiom 14354 |
| good/perf/magma-string-pair-n9 | 10579 | axiom 14364 |
| good/renovation/161_stringToByteArray | 10196 | expression 10298 |
| bad/renovation/162_stringToByteArrayLatin1 | 10196 | expression 10298 |
| good/renovation/163_stringToByteArraySize | 10336 | expression 10438 |

## Reproduce

```sh
bash scripts/check-scoped-product.sh
ARENA_ARCHIVE="$archive" bash scripts/check-scoped-product.sh
python3 scripts/check-arena.py "$archive" "$base" "$head"
python3 scripts/check-scoped-product.py "$archive" "$base" "$head" "$cohort" "$mathlib" "$traces"
```

The first command exports from pinned Init; the second uses the frozen
`str-lit-utf8` prefix. Use the operator TSV (`case`, `depth` or `visits`,
optional extra columns). For the optional traces directory, in a separate
debug build of the baseline print `depth` and `std::backtrace::Backtrace::force_capture()`
on separate lines when `Store::step` runs out of depth, likewise `visits`
when `Store::visit` runs out of visits. Save stderr as `<case>.trace` under
that directory. Prefix bisection and whole-file verdicts use only the two
uninstrumented binaries.
