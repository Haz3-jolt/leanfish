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

    def frontier(case, data, expected, outcome=None):
        lines = data.splitlines(keepends=True)
        names = {0: ""}
        positions = []
        ends = set()
        for index, row in enumerate(map(json.loads, lines)):
            record_name(names, row)
            if "natVal" in row:
                entry = "natVal", row["natVal"]
                ends.add(index)
            elif "inductive" in row:
                entry = "inductive", names[row["inductive"]["types"][0]["name"]]
            elif "def" in row:
                entry = "def", names[row["def"]["name"]]
            elif "thm" in row:
                entry = "thm", names[row["thm"]["name"]]
            else:
                continue
            if len(positions) == len(expected) or entry != expected[len(positions)]:
                raise SystemExit(f"{case}: unexpected record {entry} at line {index + 1}")
            positions.append(index)
            if outcome and len(positions) == len(expected):
                break
        if len(positions) != len(expected):
            raise SystemExit(f"{case}: missing declaration or literal")
        before = check(b"".join(lines[:positions[0]]))
        if before.returncode != 1 or before.stdout or before.stderr.strip() != b"malformed: no checked declaration":
            raise SystemExit(f"{case}: unexpected outcome before first declaration: {before}")
        stop = positions.pop() if outcome else len(lines)
        ends.add(stop)
        ends.update(index + 1 for index in positions)
        for end in sorted(ends):
            run = check(b"".join(lines[:end]))
            if run.returncode or run.stdout or run.stderr:
                raise SystemExit(f"{case}: expected checked prefix through line {end}: {run}")
        if outcome is None:
            print(f"{case}: leanfish checked all {len(positions)} declaration records")
            return
        for run in (check(b"".join(lines[:stop + 1])), check(data)):
            if (run.returncode, run.stderr.strip()) != outcome or run.stdout:
                raise SystemExit(f"{case}: unexpected release outcome {run}")
        print(f"{case}: leanfish {outcome[1].decode()}; {expected[-1][1]} line {stop + 1}")

    frontier("controls", differential(), [
        ("inductive", "Nat"), ("def", "Control.add"), ("def", "Control.forged"), ("def", "Control.mul"),
        ("inductive", "Bool"), ("def", "Control.beq"), ("def", "Control.sampled"),
    ])
    through_is_zero = [("inductive", name) for name in ("False", "Eq", "Nat", "True")] + [("def", "isZero")]
    through_intro = (
        [("inductive", name) for name in ("Eq", "Bool", "Nat")]
        + [("def", name) for name in ("False", "True", "True.intro")]
    )
    mismatch = 1, b"invalid: product type mismatch"
    recursor = 2, b"unsupported: positive natural recursor"
    cases = [
        ("nat-add-native", through_is_zero + [
            ("def", "Nat.add"), ("thm", "addZero"), ("natVal", "2"), ("thm", "bad"),
        ], mismatch),
        ("forged-nat-mul-false", through_intro + [
            ("natVal", "0"), ("natVal", "1"), ("def", "Nat.mul"), ("thm", "lem"), ("thm", "bad_eq"),
        ], mismatch),
        ("nat-lor-sampled", through_is_zero + [
            ("natVal", "7"), ("def", "Nat.lor"), ("natVal", "1"), ("thm", "lorZero"),
        ], recursor),
        ("forged-bool-swapped-beq-false", through_intro + [
            ("def", "Nat.beq"), ("natVal", "0"), ("thm", "bad_bool_eq"),
        ], mismatch),
    ]
    with tarfile.open(archive) as inputs:
        for case, records, outcome in cases:
            data = inputs.extractfile(f"bad/bad-prelude/{case}.ndjson").read()
            frontier(case, data, records, outcome)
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
