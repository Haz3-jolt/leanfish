# Identity fixture

`identity.ndjson` is unedited stdout from `leanexport` (lean4export 3.2.0)
bundled with Lean **v4.38.0-rc1**, revision
`4b0b4e960f459d46bcc702df65fcda065cba602f`, x86_64 Linux. From the repo root
with elan installed:

```sh
elan toolchain install leanprover/lean4:v4.38.0-rc1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.38.0-rc1
mkdir -p target
lean -R tests/fixtures -o target/Identity.olean tests/fixtures/Identity.lean
LEAN_PATH=target elan run "$ELAN_TOOLCHAIN" leanexport Identity -- propId > target/identity.ndjson
cmp tests/fixtures/identity.ndjson target/identity.ndjson
```

The source theorem has no global dependencies. The exporter numbers expressions
from zero, so both the inner lambda's annotation and its body refer to expression
1 (`bvar 0`) in **different** contexts. `tests/cli.rs` makes the other inputs
by changing or appending records to this stream; those variants are synthetic,
not attributed to the exporter. Lean is needed only to regenerate the fixture.
