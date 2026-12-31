import json
import os
import subprocess
import sys
import tarfile


def compare(name, data, expected, binary):
    lean = subprocess.run(["leanchecker", "--from-export", "/dev/stdin"],
                          input=data, capture_output=True, timeout=30)
    fish = subprocess.run([binary], input=data, capture_output=True, timeout=30, env={})
    print(name, "Lean:", lean.returncode, "leanfish:", fish.returncode, fish.stderr.decode().strip())
    if lean.returncode != expected or (expected and b"declaration type mismatch" not in lean.stdout):
        raise SystemExit(f"{name}: unexpected Lean verdict: {lean.stdout!r} {lean.stderr!r}")
    if fish.returncode != 2 or not fish.stderr.startswith(b"unsupported:") or fish.stdout:
        raise SystemExit(f"{name}: expected a deliberate decline before conversion integration")


def data_variant(data):
    rows = [json.loads(line) for line in data.splitlines()]
    theorem = rows.pop()["thm"]
    expressions = [row for row in rows if "ie" in row]
    universe = len(expressions)
    rows.extend([{"il": 1, "succ": 0}, {"ie": universe, "sort": 1}])
    for field, kind in [("type", "forallE"), ("value", "lam")]:
        binder = expressions[theorem[field]][kind]
        theorem[field] = rows[-1]["ie"] + 1
        rows.append({"ie": theorem[field], kind: dict(binder, type=universe)})
    rows.append({"thm": theorem})
    return b"".join(json.dumps(row).encode() + b"\n" for row in rows)


def replay(binary, archive):
    subprocess.run(["lean", "-R", "tests/fixtures", "-o", "target/ProofIrrelevance.olean",
                    "tests/fixtures/ProofIrrelevance.lean"], check=True)
    bad = subprocess.run(["lean", "tests/fixtures/BadProofIrrelevance.lean"], capture_output=True)
    if bad.returncode != 1 or bad.stdout.count(b"error: Type mismatch") != 3:
        raise SystemExit(f"expected three Lean type mismatches: {bad.stdout!r} {bad.stderr!r}")
    for name in ["transportProof", "reducedProof", "proofUnderBinder", "proofWithReducedSort"]:
        data = subprocess.check_output(["leanexport", "ProofIrrelevance", "--", name],
                                       env=dict(os.environ, LEAN_PATH="target"))
        compare(name, data, 0, binary)
        if name == "transportProof":
            compare("transportData", data_variant(data), 1, binary)
    with tarfile.open(archive) as cases:
        for name in ["good/tutorial/103_proofIrrelevance", "bad/tutorial/104_proofIrrelevanceBad",
                     "good/tutorial/105_proofIrrelevanceWhnf", "good/tutorial/106_proofIrrelevanceUnderBinder"]:
            compare(name, cases.extractfile(name + ".ndjson").read(), int(name.startswith("bad/")), binary)


if __name__ == "__main__":
    os.makedirs("target", exist_ok=True)
    replay(*sys.argv[1:])
