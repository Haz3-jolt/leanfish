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
From the repo root, with the Lean release's `bin` directory on `PATH`.
The CI regression `test-kani-setup.sh` makes a temporary default rustup home
read-only, runs `setup-kani.sh` and the **entire** `check-proof.sh` suite,
then checks the original sysroot and workspace. It installs Kani 0.69.0 and
its toolchain under `target/kani` and `target/rustup`; no global Kani setup
is needed. For a proof-only rerun after setup use `bash scripts/check-proof.sh`.

```bash
set -euo pipefail
unset CARGO_TARGET_DIR
bash scripts/check-indexed.sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo build --release --locked
bash scripts/check-release.sh target/release/leanfish
bash scripts/test-release-paths.sh
bash scripts/check-eta.sh target/release/leanfish /opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
bash scripts/test-kani-setup.sh 2>&1 | tee target/check-proof.log
test "$(grep '^Checking harness ' target/check-proof.log | sort -u | wc -l)" -ge 15
awk '/cover properties satisfied/ { covered += $2; total += $4 }
     END { exit !(covered == total && total >= 43) }' target/check-proof.log
for harness in kernel::eta::proofs::{fresh_index,typed_expansion} \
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

The provider merged `8dbedd9c043f` (LEAN-50) into `ba362b2c7f35` to produce
`920d62e7cd32`. The workflow, checkout-local Kani environment, setup and
read-only regression match main. The only addition to the proof script is
the three indexed harnesses. On this merge the pinned indexed and eta Lean
differentials, the [recursive replay](recursive.md#reproduce), formatting,
strict Clippy, workspace tests (75 passed, one diagnostic ignored) and
release checks passed locally. The read-only setup regression
verified all 15 distinct harnesses and satisfied 43/43 cover properties,
including both eta, both recursive and all three indexed harnesses.

Replay the **local** comparison in a checkout containing both pins, with the
frozen public archive (digest in `docs/soundness.md`):

```bash
set -euo pipefail
base=8dbedd9c043f664f938124f93e33b2882ec64991
head=920d62e7cd324aace4b9c5015eec3672035bf517
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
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

| Measure | `8dbedd9c043f` | `920d62e7cd32` |
| --- | ---: | ---: |
| Indexed schemas exercised in isolation | 0 | 2 |
| Indexed groups registered by the checker | 0 | 0 |
| Verified public declaration occurrences | 58 | 58 |
| Valid files accepted | 28/258 | 28/258 |
| Invalid files rejected (typing + malformed) | 15 + 4 of 235 | 15 + 4 of 235 |
| Completed correct decisions | 47 | 47 |
| Declines | 446 | 446 |
| First public expression → declaration | `const Eq.{u_1}` → `Eq.refl` | `const Eq.{u_1}` → `Eq.refl` |
| First local `Init` expression → declaration | `const Zero.{u}` → `Zero.mk` | `const Zero.{u}` → `Zero.mk` |

No gains, losses, wrong answers or errors. First declines: 436 expressions
(433 `const`, three `letE`), six product domains, two format versions, one
axiom and one universe parameter limit. In archive order the first expression
stop is `const` `Eq.{u_1}` at line 20 of
`bad/bad-prelude/forged-bool-swapped-beq-false.ndjson`, used in the result of
`Eq.refl` in the `Eq` group at line 58. Neither checker reaches that group.

The 58 occurrences are 56 definitions and two theorems. Count a declaration
only if the release checker accepts the entire prefix ending there, including
in files that later fail or decline. These are not unique names or completed
files. Run after the paired build:

```bash
python3 - "$archive" "${bins[@]}" <<'PY'
import collections, json, subprocess, sys, tarfile
archive, *binaries = sys.argv[1:]
for binary in binaries:
    counts = collections.Counter()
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
    assert counts == {'def': 56, 'thm': 2}
PY
```

Replay the first archive member and a small `Init` export. The operator can
also set `MATHLIB` to the uncompressed private NDJSON. Run each binary on
the file, then locate its first expression decline by replaying prefixes.
Trace the first group's sole constructor result back to that exact node.
This diagnostic covers a stop before any checked declaration in the first
122 records. If the shape differs, inspect the reported record rather than
inferring a private result from `Init`. Keep the independent full run separate.

```bash
tar -xOzf "$archive" --occurrence=1 "$(tar -tzf "$archive" | sed -n '1p')" > "$pair/public.ndjson"
leanexport Init -- Zero Add Eq > "$pair/prefix.ndjson"
python3 - "$pair" "${bins[@]}" ${MATHLIB:+"$MATHLIB"} <<'PY'
import itertools, json, subprocess, sys
pair, base, head, *private = sys.argv[1:]
for path in [f'{pair}/public.ndjson', f'{pair}/prefix.ndjson', *private]:
    with open(path, 'rb') as stream:
        lines = list(itertools.islice(stream, 122))
    rows = list(map(json.loads, lines))
    names = {row['in']: row['str'] for row in rows if 'str' in row}
    params = {row['il']: names[row['param']]['str'] for row in rows if 'param' in row}
    terms = {row['ie']: row for row in rows if 'ie' in row}
    for binary in (base, head):
        with open(path, 'rb') as stream:
            full = subprocess.run([binary], stdin=stream, capture_output=True, timeout=30, env={})
        print(binary, path, full.returncode, full.stderr.strip())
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
        print('line, expression, family, universe, constructor:', location)
        if path == f'{pair}/public.ndjson':
            assert location == (20, 8, 'Eq', 'u_1', 'refl')
        if path == f'{pair}/prefix.ndjson':
            assert location == (12, 3, 'Zero', 'u', 'mk')
PY
```

In the local `Init` export both stop at `const` `Zero.{u}` (line 12,
expression 3), used in the result of `Zero.mk` (type expression 7).
Neither verifies a declaration before the `Zero` group at 43; `Add` at 81
and `Eq` at 122 are not reached either.

### Independent operator evidence

P-1808 compared `8dbedd9c043f664f938124f93e33b2882ec64991` with the
**pre-refresh** `ba362b2c7f35ee78e29052f35e3400dafa8e2847`. On each pin
`cb9adefe` had 28/258 valid accepts and 19/235 invalid rejects, 47 correct
decisions, no gains, losses, wrong answers or errors. The 446 declines were
436 expression, six domain, two format, one axiom and one other unsupported.
Full Mathlib separately declined on expression handling on each pin. Nine
other large valid inputs were omitted. The specific expression, enclosing
declaration and verified-declaration counts were unavailable for both pins.

P-1857 renewed P-1044 for the **refreshed** pair above per P-1814. The
operator results for that run are pending, not carried over from P-1808:

| Pin | `cb9adefe` decisions | Full Mathlib | First unsupported expression → declaration | Verified declarations |
| --- | --- | --- | --- | --- |
| `8dbedd9c043f` | pending | pending | unavailable | unavailable |
| `920d62e7cd32` | pending | pending | unavailable | unavailable |

Only the public archive is mounted here. Neither its 58 verified occurrences
nor the `Init` prefix establishes private coverage.

### Hold after main advanced (P-1982, P-2029)

P-1998 measured `2181d3ce907755be703bd73575eca2a02f6b0d29` against the
**same stale head** `ba362b2c7f35`, not `920d62e7cd32`. The newer main
had 29 valid accepts, 20 invalid rejects and 444 declines (439 expression,
two format, two other unsupported, one axiom). The head repeated P-1808:
49 → 47 correct decisions, two losses, no gains, wrong answers or errors.
Both declined full Mathlib on expression handling; the exact expression,
enclosing declaration and verified counts were unavailable for each.

The newer main was absent from this checkout. Both **local** pins decline
the two affected public cases on a product as a binder domain:

| Case | Declaration | First product domain (expression ID) |
| --- | --- | --- |
| `bad/bugs/open-term-cache-context` | `openDagContextLeakFalse`, line 32 | value 20 → function 18 → lambda domain 3 |
| `good/tutorial/029_defEqLambda` | `defEqLambda`, line 26 | type 11 → product domain 2 |

Replacing only that domain node with `bvar 0` in memory changed both pins'
diagnostic to `invalid: unbound proposition variable` in each case. This
localizes the old stops, not the cause of the cross-base losses. Recheck
both after the provider refresh, preserving LEAN-22, the indexed harnesses
and the Kani regression. If losses persist, compare the first divergent
declaration and expression before changing semantics. AC-3 remains open for
combined checks, P-1044 on the new pair including separate full Mathlib and
per-pin diagnostics, a recheck on the published docs-only snapshot, CI and
fresh independent review.
