# Declaration safety: isolated prerequisite

**No new release decisions.** At `61faa1a5` the checked prefix contains signatures
of theorems, safe definitions and supported inductive groups. `check_records`
publishes `Signature.body` only for checked definitions. The decoder declines unsafe and
partial definitions before publication. `src/kernel/safety.rs` is built
under `test` or `kani` only (LEAN-34, P-1227 and P-3642). A decoder decline
is not evidence that the dependency was checked.

## Contract and integration

`Entry` owns the declaration and one private trust result. `quarantine` is a
denied lookup target, **not** a successful stream check. `publish` requires
every resolved edge from the type and value to admit `safe_signature`, then
requires the supplied kernel check to succeed before returning an entry.
Failure returns no entry. This is the inductive step: assuming every eligible
prior entry was justified in its own earlier prefix, a successful declaration
cannot introduce an unsafe dependency. Checking only the final theorem misses
`theorem → apparently safe alias → unsafe identity`.

| Evidence | Safe signature | Delta body |
| --- | --- | --- |
| Checked safe definition | yes | its checked value |
| Checked theorem | yes | none |
| Checked opaque interface with independent witness | yes | none |
| Unsafe declaration | invalid dependency | none |
| Raw partial declaration | unsupported | none |

No reducibility hint establishes trust. `OpaqueWitness` checks a separate
inhabitant of the advertised type, **not** the recursive implementation. The
partial tag is never such a witness. The denied body's absence from delta is
not permission to use its signature.

Integration obligations, not proved or enabled here:

- In `Declarations`, attach trust to the existing `Signature` in one entry
  per canonical `NameId`, not a second resolver. Preserve recursor metadata,
  atomic group publication, duplicate, earlier-prefix, scope and arity checks.
  Require signature permission in the simple checker and shared inference
  (`type_head`, `lookup`, `infer`) before instantiation or recursor dispatch.
  Supply complete dependency iterators for both roots, including implicit
  prelude identities, and the appropriate real typing check. Cache hits must
  not bypass those checks. Propagate missing prerequisites as unsupported.
- LEAN-26: supply `Signature.body` and any `delta::Checked.definition` from
  the **same** entry's `delta_body()` only. This gates `sort_identity_domain`,
  alias recognition and unfolding in `whnf`. Preserve name, ordinal, universe
  parameters and the decreasing prefix on every step, including alias reduction.
- No provider on this base verifies an opaque export's independent witness
  and its correspondence to the public interface. Do not install one based
  on a raw loop, a name, a tag or the outcome of running Lean. Keep unresolved
  unsafe/partial, opaque, mutual and unauthenticated literal paths closed.
  Preserve the checked family requirement for [natural literals](naturals.md).

## Evidence and bounds

`bash scripts/check-proof.sh` uses Kani 0.69.0, unwind 4 for both new library
harnesses. `safety_permissions` ranges over all five input classifications
and checks exact signature/body selection and denial categories.
`safe_prefix_publication` takes three independently classified earlier
entries. Each root has one distinct edge and one shared edge, which may be
unresolved. For arbitrary candidate rule and typing success, publication
succeeds iff typing succeeds and every dependency is resolved and eligible.
It checks the resulting permissions. Both harnesses have five satisfied
covers. IDs are distinct symbolic sites represented by fixed arena handles;
parameters are empty. This is one bounded transition, not a proof of parsing,
dependency extraction, typing, prefix storage, recursion or conversion.

`cargo test --locked safety` checks the real decoded identity with kernel
typing, including a failing witness. The isolated publication tests
supply dependency edges at symbolic root handles and assume typing of
the references. They reuse a checked prefix, exercise denial in either root
and test that an alias cannot expose the opaque witness. This does not test
an integrated cache. CLI tests check the real alias chain, retag either
definition as unsafe or partial, and cover malformed metadata, renaming and
index shifts under the cleared environment in `tests/cli.rs`.

## Reproduction

Use Lean 4.38.0-rc1, commit `4b0b4e960f459d46bcc702df65fcda065cba602f`,
and its bundled leanexport 3.2.0 on `PATH`. `BASE_BIN` is an absolute path
to the locked release saved from `61faa1a5388083e8221919538f86070d2e0d1b76`.

```sh
cargo build --release --locked
HEAD_BIN=$(realpath "${CARGO_TARGET_DIR:-target}/release/leanfish")
ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
bash scripts/check-release.sh "$HEAD_BIN"
python3 scripts/check-safety.py "$HEAD_BIN"
python3 scripts/check-safety.py "$HEAD_BIN" --archive "$ARCHIVE" --base "$BASE_BIN"
python3 scripts/check-arena.py "$ARCHIVE" "$BASE_BIN" "$HEAD_BIN"
```

The script runs `lean -R DIR -o DIR/M.olean DIR/M.lean` with `LEAN_PATH=DIR`
on temporary copies of `tests/fixtures/Safety.lean` and the modules in
`tests/fixtures/safety/`. Export command: `LEAN_PATH=DIR leanexport
--export-unsafe M -- ROOT...`. `Safety -- useKeep` reproduces
`tests/fixtures/safety.ndjson`. Only the export goes to checker stdin.

Lean and leanfish both accept `keep`, the safe alias chain, the direct proof
and the typed binder. Lean rejects
the corresponding unsafe references at the alias, theorem value and binder
type respectively. Retagging the first definition unsafe in each positive
export stops leanfish at `definition safety`, as does exporting `risky` alone.
Lean exports `spin` as opaque, accepts `spin 0 = spin 0` by reflexivity and
rejects `spin 0 = 0` by reflexivity (not definitionally equal). The negative
export changes the equality's right operand to the argument zero, leaving the
proof unchanged. Both exports stop at `unsupported: declaration` on the opaque
`spin` at record 151. The pending projection at 135 clears at 138.

## Frozen comparisons

The archive SHA-256 is `724fa9f521ab5dfe29cae682312253dbb7eb2a58fb99bf2445771cd2145e5d6a`.
These are source **reconstructions**, not Lean verification of mutated NDJSON.
Each row uses the pinned command above on the indicated module and replays the
unchanged `bad/` member bytes separately on each binary. Both now check the
constructorless `False` group. `2 safety` means `unsupported: definition safety`
at the definition tag, before any dependency check on the theorem.

| Member under `bad/` | Lean module and observed outcome | Base | Head |
| --- | --- | --- | --- |
| `tutorial/137_falseFromUnsafe.ndjson` | `UnsafeLoop` 1: kernel rejects use of unsafe `unsafeLoop` | 2 safety | 2 safety |
| `tutorial/138_falseFromPartial.ndjson` | `PartialLoop` 1: `partialLoop` is not a function; then unknown identifier | 2 safety | 2 safety |
| `bad-prelude/unsafe-nat-false.ndjson` | `ForgedNat` 1: numerals are data but expected type is a proposition; also internal exception #3 | 2 safety | 2 safety |
| `bad-prelude/unsafe-string-false.ndjson` | `ForgedString` 0: accepted, no error | 2 safety | 2 safety |

For 137 the script exports the accepted `unsafeLoop : False := unsafeLoop`
prefix alone and appends the forbidden theorem using the same self-reference.
For 138 it also renames the loop and changes its tag to partial. Both match
all parsed records. For Nat, only the unsafe prefix exports; the theorem with
`natVal: "0"` is added. For String, exporting `String bad` retains the unsafe
definition and `strVal: "x"` proof. Both frozen prelude cases use an opaque
hint instead of regular height 1, older metadata (Lean 4.36.0/exporter 3.1.0
with format 3.2.0), different record/name ordering and implicit recursor motive.
The script compares the relevant names, proposition, `False`, literal and both
declarations after the hint change, not byte equality of those prefixes.

Local paired public results: 172/258 valid accepts and 157/235 bad inputs rejected
(128 invalid, 29 malformed) on both, 164 unchanged declines, zero wrong decisions,
losses, errors or gains. The pinned base restores 108 accepts and 88 rejects
relative to `fbdbe505`. Of these, six accepts and thirteen rejects were still
expression declines on `60e43cf5` before the natural literal merge. None of
these decisions comes from safety enforcement. Fresh independent
integrated Arena and full Mathlib results, CI and review are still required.
