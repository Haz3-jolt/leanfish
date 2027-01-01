set -euo pipefail
cd "$(dirname "$0")/.."
archive=${ARCHIVE:-/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz}
lean --version | grep -F '4.38.0-rc1, x86_64-unknown-linux-gnu, commit 4b0b4e960f459d46bcc702df65fcda065cba602f'
cargo build --release --locked
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
lean -R tests/fixtures -o "$work/PropElim.olean" tests/fixtures/PropElim.lean
status=0
lean tests/fixtures/BadPropElim.lean >"$work/error" 2>&1 || status=$?
[[ $status == 1 ]]
grep -F 'error: Type mismatch' "$work/error"
grep -A1 'is expected to have type' "$work/error" | grep -Fx '  Prop'
for decl in SealedProof Secret fromProof fromSecret; do
    leanexport PropElim -- "$decl" >"$work/$decl.ndjson"
done
leanexport PropElim -- NoProof Alternatives AtParam PromotedIndex DirectIndex SwappedIndex \
    LostIndex ProofIndex MaybeProp WrappedSort SelfProof >"$work/controls.ndjson"

python3 -B - "$work" "${CARGO_TARGET_DIR:-target}/release/leanfish" "$archive" <<'PY'
import json
from pathlib import Path
import subprocess
import sys
import tarfile

work, binary, archive = map(Path, sys.argv[1:])


def records(name):
    return list(map(json.loads, (work / (name + '.ndjson')).read_bytes().splitlines()))


def save(name, stream):
    (work / (name + '.ndjson')).write_text(''.join(json.dumps(row, separators=(',', ':')) + '\n' for row in stream))


def replay(label, data, expected, blocker):
    lean = subprocess.run(['leanchecker', '--from-export', '/dev/stdin'], input=data,
                          capture_output=True, timeout=30)
    fish = subprocess.run([binary], input=data, capture_output=True, timeout=30, env={})
    reason = fish.stderr.decode().strip()
    diagnostic = (lean.stdout + lean.stderr).decode().strip()
    print(f'{label}: Lean {lean.returncode} {diagnostic}; release {fish.returncode} {reason}')
    if lean.returncode != expected or (expected and 'incorrectly marked as having large elimination' not in diagnostic):
        raise SystemExit('unexpected Lean replay')
    if blocker is not None and fish.returncode == 2 and reason == 'unsupported: ' + blocker:
        return
    if fish.returncode != expected or (not expected and reason) or (expected and not reason.startswith('invalid:')):
        raise SystemExit('unexpected release decision')


formation = 'structure formation or field'
shape = 'structure shape'
for name, blocker in [('SealedProof', formation), ('Secret', shape), ('fromProof', formation),
                      ('fromSecret', shape), ('controls', 'inductive semantics')]:
    replay(name, (work / (name + '.ndjson')).read_bytes(), 0, blocker)

expected = {
    'NoProof': True, 'Alternatives': False, 'AtParam': True, 'PromotedIndex': True,
    'DirectIndex': False, 'SwappedIndex': False, 'LostIndex': False, 'ProofIndex': False,
    'MaybeProp': False, 'WrappedSort': True, 'SelfProof': False,
}
controls = records('controls')
names = {row['in']: row['str']['str'] for row in controls if 'str' in row}
for row in controls:
    if 'inductive' not in row:
        continue
    group = row['inductive']
    owner, rec = group['types'][0], group['recs'][0]
    name = names[owner['name']]
    large = expected.pop(name)
    prefix = len(rec['levelParams']) - len(owner['levelParams'])
    if owner['hasLargeElim'] != large or prefix != int(large) or rec['levelParams'][prefix:] != owner['levelParams']:
        raise SystemExit(f'unexpected scope: {name}')
    if name == 'DirectIndex' and (owner['numIndices'], group['ctors'][0]['numFields']) != (1, 1):
        raise SystemExit('index was promoted')
if expected:
    raise SystemExit(f'missing controls: {expected}')

small = records('SealedProof')
group = small[-1]['inductive']
group['types'][0]['hasLargeElim'] = False
group['recs'][0].update(levelParams=[], rules=[])
for row in small:
    if row.get('ie') == 10:
        row['forallE']['body'] = 0
save('smaller', small)

forged = records('Secret')
group = forged.pop()['inductive']
group['types'][0]['hasLargeElim'] = True
group['recs'][0].update(levelParams=[9], type=26, rules=[dict(ctor=3, nfields=1, rhs=31)])
forged.extend([{'in': 9, 'str': {'pre': 0, 'str': 'u'}}, {'il': 2, 'param': 9}, {'ie': 23, 'sort': 2}])
for index, (domain, body) in enumerate([(9, 23), (24, 20), (0, 25)], 24):
    forged.append({'ie': index, 'forallE': dict(name=0, binderInfo='default', type=domain, body=body)})
forged.append({'ie': 27, 'app': {'fn': 5, 'arg': 3}})
for index, domain in enumerate([12, 16, 24, 0], 28):
    forged.append({'ie': index, 'lam': dict(name=0, binderInfo='default', type=domain, body=index-1)})
forged.append({'inductive': group})
save('forged', forged)
for name, status, blocker in [('smaller', 0, shape), ('forged', 1, 'structure elimination mode')]:
    replay('synthetic ' + name, (work / (name + '.ndjson')).read_bytes(), status, blocker)

with tarfile.open(archive) as frozen:
    for case, blocker in [('good/tutorial/072_boolPropRec', None),
                          ('good/tutorial/074_existsRec', shape),
                          ('good/tutorial/076_sortElimPropRec', shape),
                          ('bad/bugs/large-elim-index-occurs', 'application in a type'),
                          ('bad/bugs/large-elim-param', 'not a closed empty type or enumeration')]:
        data = frozen.extractfile(case + '.ndjson').read()
        replay(case, data, int(case.startswith('bad/')), blocker)
        (work / (Path(case).name + '.ndjson')).write_bytes(data)
PY
PROP_ELIM_DIR="$work" cargo test --locked --lib export::inductive::elim::tests -- --include-ignored
