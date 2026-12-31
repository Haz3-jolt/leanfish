# Indexed reflexivity: isolated draft (LEAN-16)

This is prerequisite evidence only. `src/indexed.rs` is compiled by the
integration test and standalone Kani, **not** by the release checker. There is
no decoder hook, lookup, registration, global reduction rule or export verdict.

- AC-1: Regenerate both independently named examples, check Lean's negative
  diagnostics and replay the Rust mutations. Test: `bash scripts/check-indexed.sh`
- AC-2: Derive the singleton schema, check the recursor and compute on a
  reflexivity witness without trusting flags. Test: `bash scripts/test-kani-setup.sh`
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
From the repo root, with the Lean release's `bin` directory on `PATH` and
`OLD_BIN` pointing to Lean 4.37.1's `bin` for the export 3.1 differential.
The CI regression `test-kani-setup.sh` makes a temporary default rustup home
read-only, runs `setup-kani.sh` and the **entire** `check-proof.sh` suite,
then checks the original sysroot and workspace. It installs Kani 0.69.0 and
its toolchain under `target/kani` and `target/rustup`; no global Kani setup
is needed. For a proof-only rerun after setup use `bash scripts/check-proof.sh`.

```bash
set -euo pipefail
unset CARGO_TARGET_DIR
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
test "$(lean --githash)" = 4b0b4e960f459d46bcc702df65fcda065cba602f
bash scripts/check-indexed.sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
LEANFISH_DIAGNOSTIC_INPUT=tests/fixtures/identity.ndjson cargo test --locked --lib prefix_cache_diagnostics -- --ignored
cargo build --release --locked
bash scripts/check-release.sh target/release/leanfish
bash scripts/test-release-paths.sh
cargo test --locked --release --test cli
python3 scripts/check-definitions.py target/release/leanfish
bash scripts/check-products.sh
bash scripts/check-eta.sh target/release/leanfish "$archive"
bash scripts/check-wide.sh "$archive"
bash scripts/check-export31.sh "$OLD_BIN" "$(lean --print-prefix)/bin"
bash scripts/test-kani-setup.sh 2>&1 | tee target/check-proof.log
test "$(grep '^Checking harness ' target/check-proof.log | sort -u | wc -l)" -ge 23
awk '/cover properties satisfied/ { covered += $2; total += $4 }
     END { exit !(covered == total && total >= 65) }' target/check-proof.log
for harness in kernel::product::proofs::{formation,scoped_lookup,application,binder_cutoffs,variable_edits} \
               export::v31::proofs::{exact_version,polymorphic_values} \
               wide_parameter_rules kernel::eta::proofs::{fresh_index,typed_expansion} \
               only_uniform_direct_fields recursive_calls_in_field_order \
               proof::indexed_{constructor,elimination,computation}; do
  grep -Fx "Checking harness $harness..." target/check-proof.log
done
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

Factory merged `de714fd3c34b` (including LEAN-49) into the reviewed
`ea5898bb50c2` to produce `b440dd66b8bf`. The workflow, checkout-local Kani
environment, setup and read-only regression match main. The only addition
to the proof script relative to main is the three indexed harnesses. On this
merge the pinned indexed, product, wide, definition, eta and export 3.1 differentials,
the [recursive replay](recursive.md#reproduce), formatting, strict Clippy,
workspace tests (93 passed, one ignored diagnostic passed separately),
locked release CLI (55 tests) and release path checks passed locally.
The read-only rustup setup regression verified all 23 harnesses with 65/65
covers satisfied, including the five product harnesses (15 covers), the wide
parameter harness (two), both export 3.1 harnesses (five) and all three
indexed harnesses (seven).

Replay the **local** comparison in a checkout containing both pins, with the
frozen public archive (digest in `docs/soundness.md`). For the published
docs-only recheck, replace the `b440dd66b8bf` assignment with the published
SHA and verify before building:
`git diff --exit-code b440dd66b8bf "$head" -- . ':!docs/indexed.md'`.
To replay the older P-2620 pins locally instead, set `PAIR=P-2620` first.

```bash
set -euo pipefail
if [[ ${PAIR:-} == P-2620 ]]; then
  base=74fd6f0b068da805deb7e387ddc551c0035cd406
  head=ea5898bb50c2ec82050f41e58b7703cc27f4814a
  git diff --exit-code 33209932665a "$head" -- . ':!docs/indexed.md'
  expected_defs=61
  closure_reason='export format version'
else
  base=de714fd3c34bfc644faa40b6a7260a2e9f0c1d8d
  head=b440dd66b8bfe080dafa83763b997d8d947d59bb
  expected_defs=63
  closure_reason=expression
fi
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
git merge-base --is-ancestor 2181d3ce907755be703bd73575eca2a02f6b0d29 "$base"
git merge-base --is-ancestor "$base" "$head"
git diff --exit-code "$base" "$head" -- .github/workflows scripts/{kani-env,setup-kani,test-kani-setup}.sh
diff -u <(git show "$base:scripts/check-proof.sh") \
  <(git show "$head:scripts/check-proof.sh" | sed '/^for harness in indexed_constructor /,/^done$/d')
mkdir -p target
pair=$(mktemp -d "$PWD/target/indexed-pair.XXXXXXXX")
for pin in "$base" "$head"; do
  mkdir "$pair/$pin"
  git archive "$pin" | tar -xf - -C "$pair/$pin"
  cargo build --locked --release --manifest-path "$pair/$pin/Cargo.toml" --target-dir "$pair/$pin/target"
done
bins=("$pair/$base/target/release/leanfish" "$pair/$head/target/release/leanfish")
python3 scripts/check-arena.py "$archive" "${bins[@]}"
```

| Public replay / local probes | `de714fd3c34b` | `b440dd66b8bf` |
| --- | ---: | ---: |
| Indexed schemas exercised in isolation | 0 | 2 |
| Indexed groups registered by the checker | 0 | 0 |
| Verified public declaration occurrences | 65 | 65 |
| Valid files accepted | 30/258 | 30/258 |
| Invalid files rejected (typing + malformed) | 16 + 4 of 235 | 16 + 4 of 235 |
| Completed correct decisions | 50 | 50 |
| Declines | 443 | 443 |
| First public expression → declaration | `const Eq.{u_1}` → `Eq.refl` | `const Eq.{u_1}` → `Eq.refl` |
| First local `Init` expression → declaration | `const Zero.{u}` → `Zero.mk` | `const Zero.{u}` → `Zero.mk` |

No gains, losses, wrong answers or errors. First declines: 441 expressions,
one axiom and one product requiring conversion. In
archive order the first expression stop is `const` `Eq.{u_1}` at line 20 of
`bad/bad-prelude/forged-bool-swapped-beq-false.ndjson`, used in the result of
`Eq.refl` in the `Eq` group at line 58. Neither checker reaches that group.

The 65 occurrences are 63 definitions and two theorems. Count a declaration
only if the release checker accepts the entire prefix ending there, including
in files that later fail or decline. These are not unique names or completed
files. The public P-2620 pair had 61 definitions and two theorems each.
On both refreshed pins, the two [export 3.1 cases](export31.md) now check
`FalseTy` before declining on an expression instead of the format. Neither
file is decided. Check those transitions and both P-2142 regressions explicitly:

```bash
python3 - "$archive" "$expected_defs" "$closure_reason" "${bins[@]}" <<'PY'
import collections, json, subprocess, sys, tarfile
archive, expected_defs, reason, *binaries = sys.argv[1:]
closure = (2, b'unsupported: ' + reason.encode())
for binary in binaries:
    counts = collections.Counter()
    with tarfile.open(archive, 'r:gz') as cases:
        for name, expected in [
            ('bad/bugs/open-term-cache-context.ndjson', (1, b'invalid: product type mismatch')),
            ('good/tutorial/029_defEqLambda.ndjson', (0, b'')),
            ('bad/bugs/pi-closure-context.ndjson', closure),
            ('bad/bugs/closure-level-subst.ndjson', closure),
        ]:
            run = subprocess.run([binary], input=cases.extractfile(name).read(),
                                 capture_output=True, timeout=30, env={})
            assert (run.returncode, run.stderr.strip()) == expected, (binary, name, run)
    with tarfile.open(archive, 'r|gz') as cases:
        for case in cases:
            prefix = bytearray()
            for line in cases.extractfile(case):
                prefix.extend(line)
                try:
                    record = json.loads(line)
                except ValueError:
                    break
                kinds = record.keys() & {'def', 'thm'}
                if not kinds:
                    continue
                run = subprocess.run([binary], input=prefix, capture_output=True, timeout=30, env={})
                if run.returncode or run.stderr:
                    break
                counts.update(kinds)
    print(counts)
    assert counts == {'def': int(expected_defs), 'thm': 2}
PY
```

Replay the first archive member and a small `Init` export. For P-1044 the
operator should also set `SCORED` to the first expression-declining case in
operator order and `MATHLIB` to the separate full export (both uncompressed
NDJSON). Report the pin, source, expression and constructor, not inputs or
traces. Run each binary on the file, then locate its first expression decline
by replaying prefixes.
Trace the first group's sole constructor result back to that exact node.
This diagnostic covers a stop before any checked declaration in the first
122 records. If the shape differs, inspect the reported record rather than
inferring a private result from `Init`. Keep the independent full run separate.

```bash
tar -xOzf "$archive" --occurrence=1 "$(tar -tzf "$archive" | sed -n '1p')" > "$pair/public.ndjson"
leanexport Init -- Zero Add Eq > "$pair/prefix.ndjson"
python3 - "$pair" "${bins[@]}" "${SCORED:-}" "${MATHLIB:-}" <<'PY'
import itertools, json, subprocess, sys
pair, base, head, scored, mathlib = sys.argv[1:]
for source, path in [('public', f'{pair}/public.ndjson'), ('Init', f'{pair}/prefix.ndjson'),
                     ('operator', scored), ('Mathlib', mathlib)]:
    if not path:
        continue
    with open(path, 'rb') as stream:
        lines = list(itertools.islice(stream, 122))
    rows = list(map(json.loads, lines))
    names = {row['in']: row['str'] for row in rows if 'str' in row}
    params = {row['il']: names[row['param']]['str'] for row in rows if 'param' in row}
    terms = {row['ie']: row for row in rows if 'ie' in row}
    for binary in (base, head):
        with open(path, 'rb') as stream:
            full = subprocess.run([binary], stdin=stream, capture_output=True, timeout=30, env={})
        print(binary, source, full.returncode, full.stderr.strip())
        assert (full.returncode, full.stderr.strip()) == (2, b'unsupported: expression')
        for size, row in enumerate(rows, 1):
            run = subprocess.run([binary], input=b''.join(lines[:size]),
                                 capture_output=True, timeout=30, env={})
            verdict = run.returncode, run.stderr.strip()
            if verdict == (2, b'unsupported: expression'):
                print('first stop:', size, row)
                break
            assert verdict == (1, b'malformed: no checked declaration'), (size, verdict)
        else:
            raise ValueError('no expression stop in prefix')
        ctor, = next(record['inductive']['ctors'] for record in rows if 'inductive' in record)
        result = terms[ctor['type']]
        while 'forallE' in result:
            result = terms[result['forallE']['body']]
        while 'app' in result:
            result = terms[result['app']['fn']]
        assert result == row
        name = names[ctor['name']]
        assert name['pre'] == result['const']['name'] == ctor['induct']
        family = names[name['pre']]['str']
        level, = result['const']['us']
        location = size, result['ie'], family, params[level], name['str']
        print('line, expression, const family, universe, constructor:', location)
        if source == 'public':
            assert location == (20, 8, 'Eq', 'u_1', 'refl')
        if source == 'Init':
            assert location == (12, 3, 'Zero', 'u', 'mk')
PY
```

In the local `Init` export both stop at `const` `Zero.{u}` (line 12,
expression 3), used in the result of `Zero.mk` (type expression 7).
Neither verifies a declaration before the `Zero` group at 43; `Add` at 81
and `Eq` at 122 are not reached either.

### Regression check and independent operator evidence

P-2142 measured `2181d3ce9077` against **pre-refresh** `59321cbea12e`.
Correct decisions fell from 49 (29 valid, 20 invalid) to 47 (28 valid,
19 invalid), with two losses and no gains, wrong answers or errors. Both
declined full Mathlib on expression handling. The exact expression, enclosing
declaration and verified counts were unavailable on both pins. Nine other
large valid cases were omitted. That head lacked LEAN-22.

In the **public** replay `59321cbea12e` declines both cases with
`unsupported: product as a binder domain`. In contrast, `2181d3ce9077` and
both refreshed releases reject `openDagContextLeakFalse` at line 32 with
`invalid: product type mismatch` and accept `defEqLambda` at line 26.
Comparing `2181d3ce9077` to `74fd6f0b068d` also shows one valid case moving
from `unsupported: too many universe parameters` to accepted. All three
decisions are present on the refreshed base, not indexed validation gains.

**Operator results.** P-2620 measured the published docs-only `ea5898bb50c2`,
not its parent `33209932665a`. Both P-2142 losses were resolved (P-2621).
P-2680 compared the same published head with a newer base, **before** the
provider refresh. Each run covered 493 scored `cb9adefe` cases, omitted nine
other large valid cases and ran full Mathlib separately. Neither was a submission.

| Report / pin | Valid accepted | Invalid rejected | Correct | Declined | First reasons: expression / format / axiom / other unsupported |
| --- | ---: | ---: | ---: | ---: | ---: |
| P-2620 base `74fd6f0b068d` | 30/258 | 20/235 | 50 | 443 | 439 / 2 / 1 / 1 |
| P-2680 base `de714fd3c34b` | 30/258 | 20/235 | 50 | 443 | 441 / 0 / 1 / 1 |
| Both reports: head `ea5898bb50c2` | 30/258 | 20/235 | 50 | 443 | 439 / 2 / 1 / 1 |

Each comparison had **zero gains, losses, false accepts, false rejects or
errors**. P-2680's two changed decline reasons were not lost decisions.
The public closure-case replay above does not identify private cases.

| Operator pin | Full Mathlib (not scored) | First unsupported expression → declaration (scored / Mathlib) | Verified declarations (scored / Mathlib) |
| --- | --- | --- | --- |
| `74fd6f0b068d` | declined: expression | unreported / unreported | unavailable / unavailable |
| `de714fd3c34b` | declined: expression | unreported / unreported | unavailable / unavailable |
| `ea5898bb50c2` | declined: expression | unreported / unreported | unavailable / unavailable |

`expression` is a decline category, not a node or an enclosing declaration.
Neither report supplies those diagnostics. The public `Eq.refl` and local
`Zero.mk` stops, public prefix counts and isolated schema tests are not
operator evidence. Unavailable counts do not mean zero.

**AC-3 remains on hold.** P-2899 confirms the private diagnostics are still
outstanding. P-2718 reuses P-1044 for the missing P-2620
diagnostics, the `de714fd3c34b` → `b440dd66b8bf` comparison and a recheck
of the next published docs-only snapshot. Require the paired outcomes and
reasons, separate full Mathlib result, actual first expression and enclosing
declaration per pin, and verified counts or explicit unavailability. Keep
the combined proofs, CI and fresh independent review as separate gates.
