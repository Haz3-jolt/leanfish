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

The provider refreshed `d6cacb653644` by merging main into the draft. On
`7fb7fac992e7`, the pinned Lean differential, formatting, strict Clippy,
workspace tests (70 passed, one ignored) and release checks passed locally.
`bash scripts/check-proof.sh` verified all 13 harnesses and satisfied 36/36
cover properties in one run, including the three indexed harnesses and
`only_uniform_direct_fields` and `recursive_calls_in_field_order`.

Replay the **local** comparison in a checkout containing both pins, with the
frozen public archive (digest in `docs/soundness.md`):

```bash
set -euo pipefail
base=e795b0b76a86e5c01349cb16c65ff8b1dc1d6fcd
head=7fb7fac992e7fe98da47a6eeef57be7a44d03aca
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

For a small independent reproduction of the Mathlib blocker, use the pinned
Lean exporter, not the private stream:

```bash
leanexport Init -- Zero Add Eq > "$pair/prefix.ndjson"
for binary in "${bins[@]}"; do
  for lines in 11 12 122; do
    status=0
    reason=$(head -n "$lines" "$pair/prefix.ndjson" | "$binary" 2>&1) || status=$?
    if [[ $lines == 11 ]]; then
      [[ $status == 1 && $reason == 'malformed: no checked declaration' ]]
    else
      [[ $status == 2 && $reason == 'unsupported: expression' ]]
    fi
  done
done
```

Both stop at `const` `Zero.{u}` (line 12, expression 3), used in the result
of `Zero.mk` (type expression 7). Zero declarations are verified before the
`Zero` group at 43; `Add` at 81 and `Eq` at 122 are not reached either.

P-752 independently measured the **previous** head `d6cacb653644` against
the same base: 47 unchanged correct decisions and a separate full Mathlib
expression decline. It excluded nine other large valid inputs. P-1044 requests
a fresh operator pair on the pins above, including full Mathlib. Neither
local replay substitutes for that evidence, CI on the published snapshot or
fresh independent review. AC-3 remains open.
