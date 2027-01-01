import json
from pathlib import Path
import subprocess
import sys


directory = Path(sys.argv[1])
binary = sys.argv[2]


def check(path, valid=True, conversion=False):
    reference = subprocess.run(["leanchecker", "--from-export", path], capture_output=True)
    with path.open("rb") as stream:
        actual = subprocess.run([binary], stdin=stream, capture_output=True, env={}, timeout=30)
    status = int(not valid)
    if reference.returncode != status or (
        not valid and b"Invalid recursor" not in reference.stdout + reference.stderr
    ):
        raise SystemExit(f"{path}: unexpected Lean result {reference}")
    diagnostic = b"" if valid else b"invalid: inductive eliminator or rule\n"
    if conversion:
        status = 2
        diagnostic = b"unsupported: parameter requires conversion\n"
    if (actual.returncode, actual.stdout, actual.stderr) != (status, b"", diagnostic):
        raise SystemExit(f"{path}: unexpected release result {actual}")


def duplicate(family, target, valid=True):
    records = list(map(json.loads, (directory / f"{family}.ndjson").read_text().splitlines()))
    group = records.pop()
    expressions = [record for record in records if "ie" in record]

    def append(**node):
        index = len(expressions)
        record = dict(ie=index, **node)
        expressions.append(record)
        records.append(record)
        return index

    if family == "Parcel":
        records.extend([{"il": 4, "param": 2 if valid else 7}, {"il": 5, "succ": 4}])
        rule = group["inductive"]["recs"][0]["rules"][0]
        rule["rhs"] = append(lam=dict(expressions[rule["rhs"]]["lam"], type=append(sort=5)))
    else:
        application = expressions[8]["app"].copy()
        if target == "constant":
            records.append({"il": 11, "succ": 6 if valid else 5})
            application["fn"] = append(const={"name": 1, "us": [11]})
        elif target == "conversion":
            application["arg"] = 8
        domain = append(app=application)
        if target != "constant":
            constructor = group["inductive"]["ctors"][0]
            body = append(forallE=dict(expressions[23]["forallE"], type=domain))
            for index in (24, 25):
                body = append(forallE=dict(expressions[index]["forallE"], body=body))
            constructor["type"] = body
        else:
            rule = group["inductive"]["recs"][0]["rules"][0]
            body = append(lam=dict(expressions[57]["lam"], type=domain))
            for index in (58, 59):
                body = append(lam=dict(expressions[index]["lam"], body=body))
            rule["rhs"] = body
    path = directory / f"{target}-{valid}.ndjson"
    path.write_text("".join(json.dumps(row) + "\n" for row in [*records, group]))
    check(path, valid, target == "conversion")


duplicate("Mixer", "app")
duplicate("Mixer", "conversion")
for valid in (True, False):
    duplicate("Parcel", "sort", valid)
    duplicate("Mixer", "constant", valid)

source = directory / "Boundaries.lean"
families = []
with source.open("w") as output:
    print("set_option maxHeartbeats 4000000", file=output)
    for count in (127, 128, 256):
        names = " ".join(f"a{index}" for index in range(count))
        print(f"structure Wide{count} ({names} : Type) where\n  value : a0", file=output)
        print(f"structure Dependent{count} ({names} : Type) (z : a0) where\n  value : a{count - 1}", file=output)
        print(f"structure Deep{count} (a : Type) where\n  value : {'a → ' * count}a", file=output)
        families.extend([f"Wide{count}", f"Deep{count}", f"Dependent{count}"])
    print("inductive Many where", file=output)
    for index in range(800):
        print(f"  | tag{index}", file=output)
subprocess.run(["lean", "-R", directory, "-o", source.with_suffix(".olean"), source], check=True)
for name in [*families, "Many"]:
    path = directory / f"{name}.ndjson"
    with path.open("wb") as output:
        subprocess.run(["leanexport", "Boundaries", "--", name], stdout=output, check=True)
    check(path)

forged = directory / "forged-last.ndjson"
with (directory / "Many.ndjson").open("rb") as stream, forged.open("wb") as output:
    for line in stream:
        if line.startswith(b'{"inductive"'):
            group = json.loads(line)
            rules = group["inductive"]["recs"][0]["rules"]
            assert len(rules) == 800
            rules[-1]["rhs"] = rules[-2]["rhs"]
            line = json.dumps(group).encode() + b"\n"
        output.write(line)
check(forged, False)
