import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


FIXTURES = Path("tests/fixtures")
PIN = "4b0b4e960f459d46bcc702df65fcda065cba602f"
OK = ""
BAD_PARAMS = "malformed: inconsistent recursor parameters"
BAD_TYPE = "invalid: incorrect enumeration motive or minor"
BAD_BRANCH = "invalid: incorrect enumeration branch"
CASES = {
    "MissingBranch": ("Switch.rec", BAD_PARAMS),
    "SwappedTags": ("Switch.rec", BAD_TYPE),
    "WrongMotive": ("Switch.rec", BAD_TYPE),
    "LargeChoice": ("ChoiceProof.rec", BAD_TYPE),
    "selectedOn": ("= Switch.off", BAD_BRANCH),
}


def check(binary, label, records, expected):
    data = "".join(json.dumps(record) + "\n" for record in records).encode()
    release = subprocess.run([binary], input=data, capture_output=True, timeout=30)
    status = 0 if expected == OK else 1
    stderr = b"" if expected == OK else f"{expected}\n".encode()
    if (release.returncode, release.stdout, release.stderr) != (status, b"", stderr):
        raise SystemExit(f"{label}: unexpected release outcome {release}")
    print(f"{label}: release {expected or 'accepted'}")


def check_selection(binary, records):
    check(binary, "Switch.on selects on", records, OK)
    group = records[-1]["inductive"]
    off, on = group["types"][0]["ctors"]
    rules = {rule["ctor"]: rule for rule in group["recs"][0]["rules"]}
    rules[on]["rhs"] = rules[off]["rhs"]
    check(binary, "selectedOn", records, CASES["selectedOn"][1])


def matches_mismatch(message, name, term):
    message = " ".join(message.split())
    actual, separator, expected = message.partition("but is expected to have type")
    if not separator or not actual.lower().startswith("type mismatch") or "has type" not in actual:
        return False
    if name == "selectedOn":
        return name in actual and "= Switch.on" in actual and term in expected
    return term in actual and name in expected


def diagnostics():
    result = subprocess.run(
        ["lean", "--json", FIXTURES / "BadEnumerations.lean"], capture_output=True, text=True,
    )
    if result.returncode != 1 or result.stderr:
        raise SystemExit(f"expected Lean type errors, got {result}")
    messages = [json.loads(line) for line in result.stdout.splitlines()]
    errors = [message["data"] for message in messages if message["severity"] == "error"]
    for name, (term, _) in CASES.items():
        matches = [error for error in errors if matches_mismatch(error, name, term)]
        if len(matches) != 1:
            raise SystemExit(f"expected one {name} / {term} type mismatch, got {result.stdout}")
        errors.remove(matches[0])
        print(f"{name}: Lean rejected ({term} type mismatch)")
    if errors:
        raise SystemExit(f"unexpected Lean errors: {errors}")


def export(name, module="Enumerations"):
    data = subprocess.check_output(["leanexport", module, "--", name])
    records = [json.loads(line) for line in data.splitlines()]
    meta = records[0]["meta"]
    if meta["lean"]["githash"] != PIN or meta["exporter"] != {"name": "lean4export", "version": "3.2.0"}:
        raise SystemExit(f"unexpected Lean export toolchain: {meta}")
    return records


def signature(records, candidate):
    group, = (record for record in records if "inductive" in record)
    records.remove(group)
    recursor, = group["inductive"]["recs"]
    if candidate["levelParams"] != recursor["levelParams"]:
        raise SystemExit("candidate and recursor universes differ")
    recursor["type"] = candidate["value"]
    products = {record["ie"]: record["forallE"] for record in records if "forallE" in record}
    body = candidate["value"]
    arity = 0
    while body in products:
        arity += 1
        body = products[body]["body"]
    recursor["numMinors"] = arity - 2
    return [*records, group]


def compare(binary):
    if not shutil.which("lean") or not shutil.which("leanexport"):
        raise SystemExit("pinned differential requires Lean 4.38.0-rc1 and leanexport on PATH")
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "4.38.0-rc1" not in version or PIN not in version:
        raise SystemExit(f"unexpected Lean: {version}")
    print(version.strip())
    for module in ["Enumerations", "SmallEnumerations"]:
        subprocess.run(["lean", "-R", FIXTURES, "-o", Path(os.environ["LEAN_PATH"]) / f"{module}.olean",
                        FIXTURES / f"{module}.lean"], check=True)
    diagnostics()
    for name in ["SmallToken", "SmallSwitch"]:
        check(binary, name, export(name, "SmallEnumerations"), OK)
    for name in ["VoidToken", "Signal", "ChoiceProof", "pickOn", "pickOff", "pickMiddle", "pickValue",
                 "forwardVoid", "forwardSwitch"]:
        check(binary, name, export(name), OK)
    switch = export("Switch")
    check_selection(binary, deepcopy(switch))
    for renamed in [False, True]:
        records = deepcopy(switch)
        if renamed:
            level, = records[-1]["inductive"]["recs"][0]["levelParams"]
            param, = (row for row in records if row.get("in") == level)
            param["str"]["str"] = "v"
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Switch.ndjson"
            path.write_text("".join(json.dumps(row) + "\n" for row in records))
            result = subprocess.run(["leanchecker", "--from-export", path], capture_output=True, text=True)
        if result.returncode != int(renamed) or (
            renamed and "Invalid recursor Switch.rec" not in result.stdout + result.stderr
        ):
            raise SystemExit(f"unexpected pinned recursor outcome: {result}")
        check(binary, "Switch.rec universe", records,
              "invalid: incorrect enumeration recursor universe" if renamed else OK)
    for name in ["EmptySignature", "SwitchSignature", *CASES]:
        if name == "selectedOn":
            continue
        records = export(name)
        candidate = records.pop()["def"]
        expected = CASES[name][1] if name in CASES else OK
        check(binary, name, signature(records, candidate), expected)
    print("Pinned Lean differential passed for the locked release")


def replay(binary):
    print("Fixture replay only; pinned Lean differential NOT run")
    inductives = list(map(json.loads, (FIXTURES / "inductives.ndjson").read_text().splitlines()))
    empty, _, prop = [record for record in inductives if "inductive" in record]
    check(binary, "Hollow", inductives[:inductives.index(empty) + 1], OK)
    small = [record for record in inductives if "inductive" not in record] + [prop]
    check(binary, "Truce", small, OK)
    switch = list(map(json.loads, (FIXTURES / "enumeration.ndjson").read_text().splitlines()))
    suffix = (FIXTURES / "enumeration-application.ndjson").read_text().splitlines()
    check(binary, "pickOn", switch + list(map(json.loads, suffix)), OK)
    for name, (_, expected) in CASES.items():
        if name == "selectedOn":
            check_selection(binary, deepcopy(switch))
            continue
        records = deepcopy(small if name == "LargeChoice" else switch)
        expr = {record["ie"]: record for record in records if "ie" in record}
        if name == "LargeChoice":
            expr[62]["forallE"]["body"] = 0
        elif name == "MissingBranch":
            expr[14]["forallE"]["body"] = 12
            expr[7]["bvar"] = 2
        elif name == "SwappedTags":
            expr[8]["app"]["arg"], expr[9]["app"]["arg"] = 3, 2
        elif name == "WrongMotive":
            records.insert(records.index(expr[4]), {"il": 3, "succ": 2})
            expr[4]["sort"] = 3
        recursor, = records[-1]["inductive"]["recs"]
        candidate = {"value": recursor["type"], "levelParams": recursor["levelParams"]}
        check(binary, name, signature(records, candidate), expected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("binary")
    parser.add_argument("--fixtures", action="store_true")
    args = parser.parse_args()
    if args.fixtures:
        replay(args.binary)
    else:
        with tempfile.TemporaryDirectory() as directory:
            os.environ["LEAN_PATH"] = directory
            compare(args.binary)
