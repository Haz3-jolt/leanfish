# Factoriet Lean

Build an independent proof checker for Lean 4 and compete in the [Lean Kernel Arena](https://arena.lean-lang.org/).

## Engineering objective

Read a Lean export and check its declarations independently. Reject invalid proofs, accept valid proofs and check Mathlib with as little CPU time and memory as practical. Report unsupported inputs separately. A fast rejection of a valid proof is a correctness failure.

## Evidence for a release

- Pin the checker revision, the Arena revision and the Lean export format so another team can reproduce the run.
- Report invalid proofs accepted, valid proofs rejected, declines, crashes and timeouts separately. Include the full suite and Mathlib. The downloadable test sample omits large files.
- Exercise the rules with additional proofs and deliberately invalid variants. Keep a regression case for each discrepancy.
- Record Mathlib instruction count, peak memory and elapsed time. Compare results within the same round and distinguish local measurements from official results.

Use the [Arena checker interface](https://github.com/leanprover/lean-kernel-arena#contributing-checkers). The checker receives the export through standard input. Use exit code 0 for acceptance, 1 for rejection and 2 for a deliberate decline. Keep the verdict independent of test names, expected outputs and benchmark-specific shortcuts.

Passing tests alone does not establish formal consistency. Any claim of verification must link to a proof and state exactly what it covers.
