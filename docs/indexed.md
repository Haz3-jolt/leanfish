# Indexed reflexivity: isolated draft (LEAN-16)

This is prerequisite evidence only. `src/indexed.rs` is compiled by the
integration test and standalone Kani, **not** by the release checker. There is
no decoder hook, lookup, registration, global reduction rule or export verdict.

- AC-1: Regenerate both independently named examples, check Lean's negative
  diagnostics and replay the Rust mutations. Test: `bash scripts/check-indexed.sh`
- AC-2: Derive the singleton schema, check the recursor and compute on a
  reflexivity witness without trusting flags. Test: `bash scripts/check-proof.sh`
- AC-3: Preserve the decline at every declaration prefix. Keep independent
  review, CI and operator measurements open. Test: `cargo test --locked --test indexed isolated_validation_never_authorizes_exports -- --exact`

## Checked fragment

For a single non-nested family `F`, constructor `c` and recursor `R`, the
accepted syntax, with implicit arguments shown explicitly, is:

```text
F.{u} : (A : Sort u) → A → A → Prop
c.{u} : (A : Sort u) → (a : A) → F A a a
R.{v,u} : (A : Sort u) → (a : A) →
          (M : (b : A) → F A a b → Sort v) →
          (s : M a (c A a)) → (b : A) → (h : F A a b) → M b h
rule for c : fun A a M s => s
```

`Candidate::derive` checks the telescope, parameter split, universe and
constructor result, including the repeated point. No fields means no recursive
occurrence or hidden data. For this indexed Prop the expected flags are K and
large elimination, not impredicativity, projection, eta, recursion or unsafety.
The recursor's K bit must agree. A field `secret : A` instead permits data at
arbitrary universes: decline the genuine restricted group, reject an attempted
K or large-elimination upgrade even if the field count is falsified.

`Schema::check_rec` checks a fresh leading motive universe, each domain and
the result, then the **annotated** four-lambda rule. The motive at the minor
premise uses the constructor's result index; the final result uses the bound
index and proof. `Eliminator::compute` checks an open, polymorphic probe with
those four binders and result `M a (c A a)` under the extra seed binder. It
checks the supplied application `R A a M s a (c A a)` and returns the seed
expression in that context. This is one syntactic substitution and iota case,
not general conversion, arbitrary applications or K reduction on neutral proofs.

The adapter in `tests/indexed.rs` only projects the known exporter vocabulary
into a term table; zero denotes Prop's level and other levels are parameter
identities. It assumes well-formed backward references, canonical distinct
names and the singleton ownership, arities and rule correspondence checked
separately by LEAN-11. It is **not** a second decoder for untrusted input.
Other family shapes are outside scope. A schema mismatch is not a general
Lean rejection criterion: different normal forms or weaker metadata may need
separate handling. Before integration, require the reviewed LEAN-11 structural
pass, LEAN-15 checked-group interface and LEAN-12 scoped lookup. No use of
these isolated results for a verdict until the complete stream is checked.

## Replay

Use x86-64 Linux, Rust 1.100.0 and Lean 4.38.0-rc1 (commit
`4b0b4e960f459d46bcc702df65fcda065cba602f`, bundled leanexport 3.2.0).
From the repo root, with the release binaries on PATH:

```bash
bash scripts/check-indexed.sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo build --release --locked
bash scripts/check-release.sh target/release/leanfish
bash scripts/test-release-paths.sh
# With kani-verifier 0.69.0 installed and kani setup complete:
bash scripts/check-proof.sh
```

`Indexed.lean` checks the dependent eliminator and uses `rfl` to prove the
equation for `TraceAt.here` and a separate declaration `Compass.Bearing.still`
with distinct universe and binder names. The replay compares unedited stdout
for both computations and `HiddenAt` against `tests/fixtures/indexed.ndjson`.
`BadIndexed.lean` includes a successful raw `addDecl` control and eight failures:
bad constructor index, wrong universe, forbidden large elimination, forged K,
wrong reflexivity endpoint, wrong motive result, a false computation equation
and extracting hidden data. Lean generates recursors, not from user-supplied
NDJSON. The Rust forged types, rule annotations and bodies are mutations of
the projected terms, not claims that Lean imported edited exports.

`src/indexed/proof.rs` exercises the implementation with unwind bound 8 on
three fixed acyclic tables. Names, graph topology and other operands are
fixed except as specified:

- `indexed_constructor`: optional hidden field, arbitrary 32-bit field count,
  constructor index variable and level, and all eight projected booleans.
  No flag assignment can admit the hidden branch or an incorrect result.
- `indexed_elimination`: given the derived schema, vary the major and result
  index variables and rule-body variable over all `u32` values.
- `indexed_computation`: given the checked eliminator identities, vary the
  call index and constructor point variables independently. Only the right
  pair returns the seed ID.

These are not proofs of the adapter, all possible term graphs, unbounded
substitution, general inductives or kernel consistency.

## Decisions and gates

Local smoke comparison only, `4fb59ee` versus this isolated worktree:

```bash
python3 scripts/check-arena.py /opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz \
  "$BASE_RELEASE" "${CARGO_TARGET_DIR:-target}/release/leanfish"
```

Set `BASE_RELEASE` to the locked release binary built on that base. All 493
public outcomes were unchanged: 0/258 valid accepted, 5/235 invalid rejected,
488 declines. Two positive local schemas are **zero** newly registered groups,
zero newly checked export declarations and zero new decisions. This checkout
predates the shared interfaces. Per P-534 the operator must still compare the
actual published pair on frozen cb9adefe **and full Mathlib**, reporting verified
declarations separately from parse counts, first unsupported records and
decision deltas. That gate, CI on the published head and independent review
are not replaced by this local replay.
