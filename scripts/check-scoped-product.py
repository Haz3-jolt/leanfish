from collections import Counter
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tarfile

check = runpy.run_path(str(Path(__file__).with_name("check-arena.py")))["check"]


def first_stop(binary, data, verdict):
    lines = data.splitlines(keepends=True)
    low, high = 0, len(lines)
    while high - low > 1:
        middle = (high + low) // 2
        if check(binary, b"".join(lines[:middle])) == verdict:
            high = middle
        else:
            low = middle
    return high


def scoped_product_cohort_diagnosis(base, data, trace):
    verdict = check(base, data)
    if verdict != "unsupported: scoped product limit":
        raise SystemExit(f"wrong baseline: {verdict}")
    stop = first_stop(base, data, verdict)
    names = {0: ""}
    for line in data.splitlines()[:stop]:
        record = json.loads(line)
        if "in" in record:
            part = record.get("str") or record["num"]
            root = names[part["pre"]]
            names[record["in"]] = (root + "." if root else "") + str(part.get("str", part.get("i")))
    decl = record.get("def") or record["thm"]
    path = re.findall(r"product::(?:Checker|Store)>::(\w+)", trace)
    if trace and not path:
        raise SystemExit(f"missing product stack for {names[decl['name']]}")
    return stop, names[decl["name"]], "/".join(path[:6])


def scoped_product_cohort_transitions(archive, base, head, cohort, traces=None):
    members = {}
    for line in Path(cohort).read_text().splitlines():
        case, resource, *_ = line.split("\t")
        members[case] = resource
    if Counter(members.values()) != {"depth": 41, "visits": 2}:
        raise SystemExit("expected the original 43-case cohort")
    counts = Counter()
    with tarfile.open(archive, "r|gz") as inputs:
        for case in inputs:
            if case.name not in members:
                continue
            resource = members.pop(case.name)
            data = inputs.extractfile(case).read()
            trace = ""
            if traces:
                trace = (Path(traces) / (case.name + ".trace")).read_text()
                if trace.splitlines()[0] != resource:
                    raise SystemExit(f"resource mismatch: {case.name}")
            stop, decl, path = scoped_product_cohort_diagnosis(base, data, trace)
            after = check(head, data)
            if after.startswith("unsupported:"):
                current = first_stop(head, data, after)
                if current < stop:
                    raise SystemExit(f"earlier stop: {case.name}")
                status = "later" if current > stop else "same"
                counts[status, after] += 1
            else:
                if (after == "accepted") != case.name.startswith("good/"):
                    raise SystemExit(f"wrong verdict: {case.name}")
                status, current = "correct", "-"
                counts[status, after] += 1
            print(case.name, stop, decl, resource, path, status, current, after, sep="\t", flush=True)
    if members:
        raise SystemExit(f"missing cases: {members}")
    print(counts)


def full_mathlib_first_stop(binary, mathlib):
    with open(mathlib, "rb") as source:
        run = subprocess.run([binary], stdin=source, capture_output=True, env={}, timeout=300)
    if run.returncode != 2 or not run.stderr.startswith(b"unsupported:"):
        raise SystemExit(f"{binary}: unexpected Mathlib result {run.returncode} {run.stderr!r}")
    print(binary, "Mathlib", run.returncode, run.stderr.decode().strip())


def write(path, records):
    with path.open("w") as output:
        for record in records:
            print(json.dumps(record, separators=(",", ":")), file=output)


def examples(work, lines, frozen):
    if frozen:
        prefix, name, power, exponent = 10192, 1763, 803, 866
    else:
        prefix, name, power, exponent = 5087, 843, 792, 822
    records = [json.loads(line) for line in lines[:prefix]]
    terms = {record["ie"]: record for record in records if "ie" in record}
    declaration = records[-1]["def"]
    outer = terms[declaration["type"]]["forallE"]
    inner = terms[outer["body"]]["forallE"]
    bound = terms[inner["body"]]["app"]
    start = max(terms) + 1
    if frozen:
        assert (start, bound, declaration["value"]) == (8130, {"arg": 8075, "fn": 3737}, 8129)
    for label in ("size", "power", "unequal", "wrong-proof"):
        result = records.copy()
        if label == "unequal":
            result.append({"ie": start, "natVal": "31"})
        index = start + int(label == "unequal")
        argument = start if label == "unequal" else exponent
        result.append({"ie": index, "app": {"fn": power, "arg": argument}})
        limit = bound["arg"] if label == "size" else index
        result.append({"ie": index + 1, "app": dict(bound, arg=limit)})
        result.append({"ie": index + 2, "forallE": dict(inner, body=index + 1)})
        result.append({"ie": index + 3, "forallE": dict(outer, body=index + 2)})
        value = exponent if label == "wrong-proof" else declaration["value"]
        result.append({"def": dict(declaration, name=name, all=[name], type=index + 3, value=value)})
        write(work / f"{label}.ndjson", result)
    (work / "char.ndjson").write_bytes(b"".join(lines[:prefix + 15]))


def fixtures(work, archive, mode):
    if archive:
        with tarfile.open(archive) as cases:
            lines = cases.extractfile("good/bugs/str-lit-utf8.ndjson").readlines()
    else:
        lines = (work / "char.ndjson").read_bytes().splitlines(keepends=True)
    examples(work, lines, bool(archive))
    records = [json.loads(line) for line in (work / "small.ndjson").read_bytes().splitlines()]
    declarations = {record["def"]["name"]: record["def"] for record in records if "def" in record}
    names = {record["str"]["str"]: record["in"] for record in records if "str" in record
             and record["in"] in declarations}
    for operation, replacement in (("pow", "mul"), ("mul", "add")):
        decl = declarations[names[operation]]
        old = decl["value"]
        decl["value"] = declarations[names[replacement]]["value"]
        write(work / f"altered-{operation}.ndjson", records)
        decl["value"] = old
    add = declarations[names["add"]]
    axiom = {key: add[key] for key in ("name", "levelParams", "type")}
    write(work / "unverified.ndjson", (
        {"axiom": dict(axiom, isUnsafe=False)} if record.get("def") is add else record
        for record in records
    ))
    nat = next(record["in"] for record in records if record.get("str") == {"pre": 0, "str": "Nat"})
    swap = {"zero": "succ", "succ": "zero"}
    for record in records:
        part = record.get("str")
        if part and part["pre"] == nat and part["str"] in swap:
            part["str"] = swap[part["str"]]
    write(work / "forged.ndjson", records)
    groups = {
        "--positive": [("size", 0, 0), ("power", 0, 0), ("char", 0, 0)],
        "--negative": [("unequal", 1, 1), ("wrong-proof", 1, 1)],
        "--powers": [("powers", 0, 0)],
        "--adversarial": [("altered-pow", 1, 0), ("altered-mul", 1, 0),
                          ("unverified", 2, 0), ("forged", 2, 1), ("overflow", 2, 0)],
    }
    with (work / "cases").open("w") as output:
        for group in groups if mode == "--all" else [mode]:
            for case in groups[group]:
                print(*case, file=output)


if __name__ == "__main__":
    if sys.argv[1] == "fixtures":
        fixtures(Path(sys.argv[2]), *sys.argv[3:])
    else:
        archive, base, head, cohort, mathlib, *traces = sys.argv[1:]
        scoped_product_cohort_transitions(archive, base, head, cohort, *traces)
        for binary in base, head:
            full_mathlib_first_stop(binary, mathlib)
