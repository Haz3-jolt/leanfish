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
# With kani-verifier 0.69.0 installed and kani setup complete:
bash scripts/check-proof.sh 2>&1 | tee target/check-proof.log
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

The provider merged `ed0932c51d12` into `e588cbaab9c9` to produce
`bcceb57f0bd1`. The only change to main's proof script is the addition of
the three indexed harnesses. On this merge the pinned indexed and eta Lean
differentials, the [recursive replay](recursive.md#reproduce), formatting,
strict Clippy, workspace tests (75 passed, one diagnostic ignored) and
release checks passed locally. One run of `bash scripts/check-proof.sh`
verified all 15 distinct harnesses and satisfied 43/43 cover properties,
including both eta, both recursive and all three indexed harnesses.

Replay the **local** comparison in a checkout containing both pins, with the
frozen public archive (digest in `docs/soundness.md`):

```bash
set -euo pipefail
base=ed0932c51d12ff7f2cb5e70416674627fbdb268e
head=bcceb57f0bd179245fdd4f045c04dbc84862df5a
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
git merge-base --is-ancestor "$base" "$head"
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

| Measure | Main | Refreshed draft |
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

To check the two local stops, replay the public case and a small `Init`
export. For each binary check the prefix before and at the first constant,
then follow the constructor's result type back to that exact expression.
The operator can also set `MATHLIB` to the uncompressed private NDJSON to
test the prefix hypothesis. A mismatch needs investigation, not attribution
from the `Init` example. This probe does not replace the full run.

```bash
tar -xOzf "$archive" bad/bad-prelude/forged-bool-swapped-beq-false.ndjson > "$pair/public.ndjson"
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
    stop = next(index for index, row in enumerate(rows) if 'const' in row)
    ctor, = next(row['inductive']['ctors'] for row in rows if 'inductive' in row)
    result = terms[ctor['type']]
    while 'forallE' in result:
        result = terms[result['forallE']['body']]
    while 'app' in result:
        result = terms[result['app']['fn']]
    assert result == rows[stop]
    name = names[ctor['name']]
    assert name['pre'] == result['const']['name'] == ctor['induct']
    family = names[name['pre']]['str']
    level, = result['const']['us']
    location = stop + 1, result['ie'], family, params[level], name['str']
    expected = (20, 8, 'Eq', 'u_1', 'refl') if path == f'{pair}/public.ndjson' else (
        12, 3, 'Zero', 'u', 'mk')
    assert location == expected, location
    for binary in (base, head):
        for size in (stop, stop + 1, len(lines)):
            run = subprocess.run([binary], input=b''.join(lines[:size]),
                                 capture_output=True, timeout=30, env={})
            verdict = (1, b'malformed: no checked declaration') if size == stop else (
                2, b'unsupported: expression')
            assert (run.returncode, run.stderr.strip()) == verdict
        print(binary, path, location)
PY
```

In the local `Init` export both stop at `const` `Zero.{u}` (line 12,
expression 3), used in the result of `Zero.mk` (type expression 7).
Neither verifies a declaration before the `Zero` group at 43; `Add` at 81
and `Eq` at 122 are not reached either.

### Independent operator evidence

Both operator reports measured the **pre-refresh** head
`e588cbaab9c91e3be8c52efe9a8dffe9899759e1`, not `bcceb57f0bd1`:

| Report | Base | Correct decisions (base / head) | Full Mathlib (base / head) |
| --- | --- | --- | --- |
| P-1317 | `ed0932c51d12ff7f2cb5e70416674627fbdb268e` | 47 / 47 | expression decline / expression decline |
| P-1587 | `8dbedd9c043f664f938124f93e33b2882ec64991` | 47 / 47 | expression decline / expression decline |

On each pin `cb9adefe` had 28/258 valid accepts and 19/235 invalid rejects,
446 declines (436 on expressions), no gains, losses, wrong answers or errors.
Nine other large valid inputs were omitted. The operator-confirmed expression
and enclosing declaration and private verified-declaration counts are
**unavailable** for each pin. The 58 public occurrences and the `Init` prefix
are not private evidence.

P-1436 renewed P-1044 for the local pair. Main advanced again during replay:
`8dbedd9c043f` was not in the provider checkout. Per P-1595 and P-1604,
AC-3 remains open for provider refresh, combined checks, operator replay of
the published pair including separate full Mathlib and per-pin diagnostics,
CI and fresh independent review.
