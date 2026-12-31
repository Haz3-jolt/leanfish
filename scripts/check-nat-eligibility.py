import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile


def record_name(names, record):
    if "str" in record:
        part = record["str"]
        names[record["in"]] = (names[part["pre"]] + "." + part["str"]).lstrip(".")
    elif "num" in record:
        names[record["in"]] = "_"


def control_terms(data):
    names = {0: ""}
    levels = {0: "0"}
    terms = {}
    controls = {}
    for line in data.splitlines():
        record = json.loads(line)
        record_name(names, record)
        if "il" in record:
            level = "1" if record.get("succ") == 0 else names[record["param"]]
            levels[record["il"]] = level
        elif "ie" in record:
            if "const" in record:
                const = record["const"]
                text = names[const["name"]] + "".join("." + levels[arg] for arg in const["us"])
            elif "sort" in record:
                text = {"1": "Type", "u": "SortU"}[levels[record["sort"]]]
            elif "bvar" in record:
                text = str(record["bvar"])
            elif "app" in record:
                app = record["app"]
                text = f'App {terms[app["fn"]]} {terms[app["arg"]]}'
            else:
                tag, binder = ("Lam", record["lam"]) if "lam" in record else ("Pi", record["forallE"])
                text = f'{tag} {terms[binder["type"]]} {terms[binder["body"]]}'
            terms[record["ie"]] = text
        elif "inductive" in record:
            group = record["inductive"]
            family, = group["types"]
            order = {"Nat": ["Nat.zero", "Nat.succ"], "Bool": ["Bool.false", "Bool.true"]}
            if [names[index] for index in family["ctors"]] != order[names[family["name"]]]:
                raise SystemExit("control constructor order changed")
            for decl in group["types"] + group["ctors"]:
                controls[names[decl["name"]]] = terms[decl["type"]]
            for rec in group["recs"]:
                if names[rec["name"]] == "Nat.rec":
                    controls["Nat.rec"] = terms[rec["type"]]
                    for rule in rec["rules"]:
                        key = names[rule["ctor"]].replace("Nat.", "Nat.rec.")
                        controls[key] = terms[rule["rhs"]]
        elif "def" in record:
            definition = record["def"]
            name = names[definition["name"]]
            if definition["safety"] != "safe" or definition["levelParams"]:
                raise SystemExit(f"unexpected control declaration: {name}")
            controls[name] = terms[definition["type"]]
            controls[name + ".value"] = terms[definition["value"]]
    return controls


def differential():
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "4b0b4e960f459d46bcc702df65fcda065cba602f" not in version:
        raise SystemExit(f"expected pinned Lean 4.38.0-rc1, got {version}")
    source = Path("tests/fixtures/NatEligibility.lean")
    expected = dict(line.split(" ", 1) for line in source.with_suffix(".txt").read_text().splitlines())
    with tempfile.TemporaryDirectory() as directory:
        module = Path(directory) / "NatEligibility.olean"
        subprocess.run(["lean", "-R", source.parent, "-o", module, source], check=True)
        roots = [key for key in expected if key.startswith("Control.") and not key.endswith(".value")]
        data = subprocess.check_output(
            ["leanexport", module.stem, "--", *roots],
            env={**os.environ, "LEAN_PATH": directory},
        )
        subprocess.run(["leanchecker", "--from-export", "/dev/stdin"], input=data, check=True)
        actual = control_terms(data)
        for key in expected.keys() | actual.keys():
            if actual.get(key) != expected.get(key):
                raise SystemExit(f"control mismatch {key}: {actual.get(key)}")
        print(f"{version.strip()}: {len(actual)} control terms match")
        return data


def replay(archive, binary):
    if binary == "target/release/leanfish" and not os.path.lexists(binary):
        binary = Path(os.environ.get("CARGO_TARGET_DIR", "target")) / "release/leanfish"

    def check(data):
        return subprocess.run([binary], input=data, capture_output=True, timeout=30, env={})

    def frontier(case, data, family, reason, definition=None):
        lines = data.splitlines(keepends=True)
        first = next(index for index, line in enumerate(lines) if "inductive" in json.loads(line))
        owner = json.loads(lines[first])["inductive"]["types"][0]["name"]
        stop = first
        if definition:
            stop = next(index for index, line in enumerate(lines) if "def" in json.loads(line))
        names = {0: ""}
        for row in map(json.loads, lines[:stop]):
            record_name(names, row)
        if names.get(owner) != family:
            raise SystemExit(f"{case}: expected {family} as first inductive")
        before = check(b"".join(lines[:first]))
        if before.returncode != 1 or before.stdout or before.stderr.strip() != b"malformed: no checked declaration":
            raise SystemExit(f"{case}: unexpected outcome before {family}: {before}")
        if definition:
            if names.get(json.loads(lines[stop])["def"]["name"]) != definition:
                raise SystemExit(f"{case}: expected {definition} as first definition")
            for end in (first + 1, stop):
                run = check(b"".join(lines[:end]))
                if run.returncode or run.stdout or run.stderr:
                    raise SystemExit(f"{case}: expected checked {family} prefix: {run}")
        for run in (check(b"".join(lines[:stop + 1])), check(data)):
            if run.returncode != 2 or run.stderr.strip() != f"unsupported: {reason}".encode() or run.stdout:
                raise SystemExit(f"{case}: unexpected release outcome {run}")
        print(f"{case}: leanfish unsupported: {reason}; {definition or family} line {stop + 1}")

    frontier("controls", differential(), "Nat", "constant in a type", "Control.add")
    cases = [
        ("nat-add-native", "False", "group size"),
        ("forged-nat-mul-false", "Eq", "structure shape"),
        ("nat-lor-sampled", "False", "group size"),
        ("forged-bool-swapped-beq-false", "Eq", "structure shape"),
    ]
    with tarfile.open(archive) as inputs:
        for case, family, reason in cases:
            data = inputs.extractfile(f"bad/bad-prelude/{case}.ndjson").read()
            frontier(case, data, family, reason)
            lean = subprocess.run(
                ["leanchecker", "--from-export", "/dev/stdin"], input=data, capture_output=True, timeout=30
            )
            verdict = (lean.stdout + lean.stderr).decode().strip().splitlines()[0]
            if (lean.returncode, verdict) != (0, "Lean default kernel accepts the solution") and not (
                lean.returncode == 1 and verdict.startswith("Lean default kernel rejects the solution")
            ):
                raise SystemExit(f"{case}: unexpected Lean outcome {lean}")
            print(f"{case}: {verdict}")


if __name__ == "__main__":
    replay(*sys.argv[1:])
