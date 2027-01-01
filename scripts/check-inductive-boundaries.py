import json
from pathlib import Path
import subprocess
import sys


directory = Path(sys.argv[1])
binary = sys.argv[2]


def check(path, valid=True):
    reference = subprocess.run(["leanchecker", "--from-export", path], capture_output=True)
    with path.open("rb") as stream:
        actual = subprocess.run([binary], stdin=stream, capture_output=True, env={}, timeout=30)
    status = int(not valid)
    if reference.returncode != status or (
        not valid and b"Invalid recursor" not in reference.stdout + reference.stderr
    ):
        raise SystemExit(f"{path}: unexpected Lean result {reference}")
    diagnostic = b"" if valid else b"invalid: inductive eliminator or rule\n"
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
    elif family == "Stem":
        records.append({"il": 4, "max": [2, 2]})
        second = group["inductive"]["types"][1]
        binder = expressions[second["type"]]["forallE"]
        second["type"] = append(forallE=dict(binder, type=append(sort=4)))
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
    check(path, valid)


with (directory / "Stem.ndjson").open("wb") as output:
    subprocess.run(["leanexport", "Combined", "--", "Stem", "Twigs"], stdout=output, check=True)
duplicate("Stem", "mutual")
duplicate("Mixer", "app")
duplicate("Mixer", "conversion")
for valid in (True, False):
    duplicate("Parcel", "sort", valid)
    duplicate("Mixer", "constant", valid)

source = directory / "Boundaries.lean"
families = []
many_count = 800
with source.open("w") as output:
    print("set_option maxHeartbeats 4000000", file=output)
    for count in (127, 128, 256):
        names = " ".join(f"a{index}" for index in range(count))
        print(f"structure Wide{count} ({names} : Type) where\n  value : a0", file=output)
        print(f"structure Dependent{count} ({names} : Type) (z : a0) where\n  value : a{count - 1}", file=output)
        print(f"structure Deep{count} (a : Type) where\n  value : {'a → ' * count}a", file=output)
        families.extend([f"Wide{count}", f"Deep{count}", f"Dependent{count}"])
    print("inductive Many where", file=output)
    for index in range(many_count):
        print(f"  | tag{index}", file=output)
subprocess.run(["lean", "-R", directory, "-o", source.with_suffix(".olean"), source], check=True)
for name in [*families, "Many"]:
    path = directory / f"{name}.ndjson"
    with path.open("wb") as output:
        subprocess.run(["leanexport", "Boundaries", "--", name], stdout=output, check=True)
    check(path)

separate = directory / "separate-minors.ndjson"
with (directory / "Many.ndjson").open("rb") as stream, separate.open("wb") as output:
    prefix = []
    variables = {}
    leaves = {}
    template = []
    for line in stream:
        if line.startswith(b'{"inductive"'):
            record = json.loads(line)
            break
        if line.startswith((b'{"app"', b'{"forallE"')):
            prefix.append(json.loads(line))
        elif line.startswith((b'{"bvar"', b'{"const"')):
            node = json.loads(line)
            expression = node.pop("ie")
            leaves[expression] = node
            if "bvar" in node:
                variables[node["bvar"]] = expression
        elif len(template) < many_count + 1 and b'"lam":' in line:
            template.append(json.loads(line)["lam"])
        output.write(line)
    rec = record["inductive"]["recs"][0]
    apps = {node["ie"]: node["app"] for node in prefix if "app" in node}
    assert len(apps) == len(template) == rec["numMinors"] + 1
    next_id = rec["rules"][-1]["rhs"] + 1
    copies = {}
    for node in prefix:
        if "forallE" in node:
            binder = node["forallE"]
            for key in ("type", "body"):
                binder[key] = copies.get(binder[key], binder[key])
        copies[node["ie"]] = next_id
        node["ie"] = next_id
        next_id += 1
        output.write(json.dumps(node).encode() + b"\n")
    rec["type"] = copies[rec["type"]]
    output.write(json.dumps(record).encode() + b"\n")
check(separate)


def check_minors(fresh, fault):
    if fresh:
        name = f"fresh-{fault or 'minors'}"
    else:
        name = f"forged-{fault}" if fault else "alternating-minors"
    path = directory / f"{name}.ndjson"
    with separate.open("rb") as stream, path.open("wb") as output:
        for line in stream:
            if line.startswith(b'{"inductive"'):
                group = json.loads(line)
                break
            output.write(line)
        current = next_id

        def append(**node):
            nonlocal current
            output.write(json.dumps(dict(ie=current, **node)).encode() + b"\n")
            current += 1
            return current - 1

        alternate = {}
        if not fresh:
            alternate = {original: append(app=app) for original, app in apps.items()}
        rules = group["inductive"]["recs"][0]["rules"]
        assert len(rules) == many_count
        indices = range(many_count) if fresh else range(1, many_count, 2)
        for index in indices:
            body = variables[many_count - 1 - index]
            if fresh and fault == "last" and index == many_count - 1:
                body = variables[1]
            for offset, binder in enumerate(template):
                domain = alternate.get(binder["type"], binder["type"])
                forged = fault == "slot" and index == many_count - 1 and offset == 0
                if fresh and domain in apps:
                    app = apps[domain]
                    argument = apps[template[1]["type"]]["arg"] if forged else app["arg"]
                    function = append(**leaves[app["fn"]])
                    domain = append(app=dict(fn=function, arg=append(**leaves[argument])))
                elif forged:
                    domain = alternate[template[1]["type"]]
                body = append(lam=dict(binder, body=body, type=domain))
            rules[index]["rhs"] = body
        if not fresh and fault == "last":
            rules[-1]["rhs"] = rules[-2]["rhs"]
        output.write(json.dumps(group).encode() + b"\n")
    check(path, fault is None)


for fresh in (False, True):
    for fault in (None, "last", "slot"):
        check_minors(fresh, fault)
