# Declaration safety

Can a proof use a declaration's type? Can the checker unfold its body?
Those are different questions. In the release checker, [the checked
prefix](../src/lib.rs) contains signatures of theorems, safe definitions
and supported inductive groups. Only checked definitions supply a body
for unfolding. The decoder declines [unsafe and partial definitions](definitions.md)
before publishing them. It never gets to check a proof that depends on them.

The [safety model](../src/kernel/safety.rs) explores how to enforce those
permissions at each use. It runs [only in tests and Kani](../src/kernel.rs).
It doesn't change what the release checker accepts.

## Contract and integration

`Entry` owns the declaration and one private trust result. `quarantine` is a
denied lookup target, **not** a successful stream check. `publish` requires
every resolved edge from the type and value to admit `safe_signature`, then
requires the supplied kernel check to succeed before returning an entry.
Failure returns no entry. This is the inductive step: assuming every eligible
prior entry was justified in its own earlier prefix, a successful declaration
cannot introduce an unsafe dependency. Checking only the final theorem misses
`theorem → apparently safe alias → unsafe identity`.

In the model, only a checked safe definition supplies both a signature and
its checked value. A checked theorem or an opaque interface with a checked
independent witness supplies a signature only. An unsafe dependency is
invalid, while a raw partial declaration is unsupported. Neither supplies
a body. These are decisions **inside the model**, not CLI verdicts.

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
- Supply `Signature.body` and any definition used by [conversion](conversion.md) from
  the **same** entry's `delta_body()` only. This gates `sort_identity_domain`,
  alias recognition and unfolding in `whnf`. Preserve name, ordinal, universe
  parameters and the decreasing prefix on every step, including alias reduction.
- The release checker doesn't verify an opaque export's independent witness
  and its correspondence to the public interface. Do not install one based
  on a raw loop, a name, a tag or the outcome of running Lean. Keep unresolved
  unsafe/partial, opaque, mutual and unauthenticated literal paths closed.
  Preserve the checked family requirement for [natural literals](naturals.md).

## Evidence and bounds

`bash scripts/check-proof.sh` uses Kani 0.69.0, unwind 4 for both library
harnesses. `safety_permissions` ranges over all five input classifications
and checks exact signature/body selection and denial categories.
`safe_prefix_publication` takes three independently classified earlier
entries. Each root has one distinct edge and one shared edge, which may be
unresolved. For arbitrary candidate rule and typing success, publication
succeeds iff typing succeeds and every dependency is resolved and eligible.
It checks the resulting permissions. Each harness has five cover goals.
IDs are distinct symbolic sites represented by fixed arena handles;
parameters are empty. This is one bounded transition, not a proof of parsing,
dependency extraction, typing, prefix storage, recursion or conversion.

`cargo test --locked safety` checks the [identity definition `keep`](../tests/fixtures/safety.ndjson)
with kernel typing, including a failing witness. The isolated publication tests
supply dependency edges at symbolic root handles and assume typing of
the references. They reuse a checked prefix, exercise denial in either root
and test that an alias cannot expose the opaque witness. This does not test
an integrated cache. [CLI tests](../tests/cli/safety.rs) check the real alias chain, retag either
definition as unsafe or partial, and cover malformed metadata, renaming and
index shifts under the cleared environment in `tests/cli.rs`.

## Reproduction

Put [Lean 4.38.0-rc1 and its bundled leanexport 3.2.0](../tests/fixtures/README.md)
on `PATH`. Run the [comparison script](../scripts/check-safety.py) from the
repository root with Python 3.10 or newer:

```sh
cargo build --release --locked
HEAD_BIN=$(realpath "${CARGO_TARGET_DIR:-target}/release/leanfish")
bash scripts/check-release.sh "$HEAD_BIN"
python3 scripts/check-safety.py "$HEAD_BIN"
```

The script runs `lean -R DIR -o DIR/M.olean DIR/M.lean` with `LEAN_PATH=DIR`
on temporary copies of `tests/fixtures/Safety.lean` and the modules in
`tests/fixtures/safety/`. Export command: `LEAN_PATH=DIR leanexport
--export-unsafe M -- ROOT...`. `Safety -- useKeep` reproduces
`tests/fixtures/safety.ndjson`. Only the export goes to checker stdin.

Lean and Leanfish both accept `keep`, the safe alias chain, the direct proof
and the typed binder. Lean rejects
the corresponding unsafe references at the alias, theorem value and binder
type respectively. Retagging the first definition unsafe in each positive
export stops Leanfish at `definition safety`, as does exporting `risky` alone.
Lean exports `spin` as opaque, accepts `spin 0 = spin 0` by reflexivity and
rejects `spin 0 = 0` by reflexivity (not definitionally equal). The negative
export changes the equality's right operand to the argument zero, leaving the
proof unchanged. Both exports stop at `unsupported: declaration` on the opaque
`spin`, before the checker can distinguish the two proofs.

## Frozen comparisons

For a local comparison, set `ARCHIVE` to the [frozen `cb9adefe` archive](performance.md#local-arena-replay)
and `BASE_BIN` to the absolute path of a locked release build of
`61faa1a5388083e8221919538f86070d2e0d1b76`. With `HEAD_BIN` built at
`663afe97ffb5`, run:

```sh
python3 scripts/check-safety.py "$HEAD_BIN" --archive "$ARCHIVE" --base "$BASE_BIN"
python3 scripts/check-arena.py "$ARCHIVE" "$BASE_BIN" "$HEAD_BIN"
```

The first command runs Lean on [source reconstructions](../tests/fixtures/safety/),
not on mutated NDJSON. It separately passes the original bytes of four
`bad/` members to both binaries. Both check the constructorless `False`
group and then decline all four with exit 2, `unsupported: definition safety`,
before checking the theorem. The Lean results differ:

- `tutorial/137_falseFromUnsafe.ndjson`: Lean rejects `UnsafeLoop` for
  using the unsafe declaration `unsafeLoop`.
- `tutorial/138_falseFromPartial.ndjson`: Lean rejects `PartialLoop`
  because `partialLoop` isn't a function.
- `bad-prelude/unsafe-nat-false.ndjson`: Lean rejects `ForgedNat` because
  it expects a proposition rather than a numeral.
- `bad-prelude/unsafe-string-false.ndjson`: Lean accepts `ForgedString`.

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

The second command compares all 493 downloadable cases. Both revisions
gave the [same local results](performance.md#local-arena-replay), including
164 declines. The release builds don't use the safety model. This isn't
an official score, and the archive doesn't include full Mathlib.
