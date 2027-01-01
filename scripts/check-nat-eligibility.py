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

    def frontier(case, data, declarations, literal=None):
        lines = data.splitlines(keepends=True)
        names = {0: ""}
        positions = []
        stop = len(lines)
        for index, row in enumerate(map(json.loads, lines)):
            record_name(names, row)
            if "natVal" in row:
                if row["natVal"] != literal:
                    raise SystemExit(f"{case}: unexpected literal at line {index + 1}")
                stop = index
                break
            if "inductive" in row:
                entry = "inductive", names[row["inductive"]["types"][0]["name"]]
            elif "def" in row:
                entry = "def", names[row["def"]["name"]]
            elif "thm" in row:
                entry = "thm", names[row["thm"]["name"]]
            else:
                continue
            if len(positions) == len(declarations) or entry != declarations[len(positions)]:
                raise SystemExit(f"{case}: unexpected declaration {entry} at line {index + 1}")
            positions.append(index)
        if len(positions) != len(declarations) or (literal is not None and stop == len(lines)):
            raise SystemExit(f"{case}: missing declaration or literal")
        before = check(b"".join(lines[:positions[0]]))
        if before.returncode != 1 or before.stdout or before.stderr.strip() != b"malformed: no checked declaration":
            raise SystemExit(f"{case}: unexpected outcome before first declaration: {before}")
        for end in [index + 1 for index in positions] + [stop]:
            run = check(b"".join(lines[:end]))
            if run.returncode or run.stdout or run.stderr:
                raise SystemExit(f"{case}: expected checked prefix through line {end}: {run}")
        if literal is None:
            print(f"{case}: leanfish checked all {len(positions)} declaration records")
            return
        for run in (check(b"".join(lines[:stop + 1])), check(data)):
            if run.returncode != 2 or run.stderr.strip() != b"unsupported: expression" or run.stdout:
                raise SystemExit(f"{case}: unexpected release outcome {run}")
        print(f"{case}: leanfish unsupported: expression; natVal {literal} line {stop + 1}")

    frontier("controls", differential(), [
        ("inductive", "Nat"), ("def", "Control.add"), ("def", "Control.forged"), ("def", "Control.mul"),
        ("inductive", "Bool"), ("def", "Control.beq"), ("def", "Control.sampled"),
    ])
    through_is_zero = [("inductive", name) for name in ("False", "Eq", "Nat", "True")] + [("def", "isZero")]
    through_intro = (
        [("inductive", name) for name in ("Eq", "Bool", "Nat")]
        + [("def", name) for name in ("False", "True", "True.intro")]
    )
    cases = [
        ("nat-add-native", through_is_zero + [("def", "Nat.add"), ("thm", "addZero")], "2"),
        ("forged-nat-mul-false", through_intro, "0"),
        ("nat-lor-sampled", through_is_zero, "7"),
        ("forged-bool-swapped-beq-false", through_intro + [("def", "Nat.beq")], "0"),
    ]
    with tarfile.open(archive) as inputs:
        for case, declarations, literal in cases:
            data = inputs.extractfile(f"bad/bad-prelude/{case}.ndjson").read()
            frontier(case, data, declarations, literal)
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
