import argparse
from contextlib import nullcontext
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile


FIXTURES = Path("tests/fixtures")
REVISION = "4b0b4e960f459d46bcc702df65fcda065cba602f"
STRUCTURE_SHAPE = "unsupported: structure shape"
GROUP_SIZE = "unsupported: group size"
SAFETY = "unsupported: definition safety"


def lean(directory, module, source, diagnostic=None):
    path = directory / f"{module}.lean"
    path.write_text(source)
    result = subprocess.run(
        ["lean", "-R", directory, "-o", path.with_suffix(".olean"), path],
        env={**os.environ, "LEAN_PATH": str(directory)}, capture_output=True, text=True, timeout=30,
    )
    report = result.stdout + result.stderr
    if result.returncode != int(diagnostic is not None) or (diagnostic and diagnostic not in report):
        raise SystemExit(f"{module}: unexpected Lean result {result.returncode}: {report}")
    return f"Lean {result.returncode} {diagnostic or 'accepted'}"


def export(directory, module, *names):
    data = subprocess.check_output(
        ["leanexport", "--export-unsafe", module, "--", *names],
        env={**os.environ, "LEAN_PATH": str(directory)}, timeout=30,
    )
    rows = [json.loads(line) for line in data.splitlines()]
    meta = rows[0]["meta"]
    if meta["lean"]["githash"] != REVISION or meta["exporter"]["version"] != "3.2.0" or len(rows) < 2:
        raise SystemExit(f"{module}: missing or unpinned export")
    return rows


def replay(binary, data, blocker):
    result = subprocess.run([binary], input=data, env={}, capture_output=True, timeout=30)
    reason = result.stderr.decode().strip()
    if result.returncode != (2 if blocker else 0) or reason != blocker:
        raise SystemExit(f"{binary}: expected {blocker or 'acceptance'}, got {result}")
    return f"{result.returncode} {reason + ' (masked)' if reason else 'accepted'}"


def controls(directory, binary):
    def compare(label, source_result, rows, blocker):
        data = "\n".join(map(json.dumps, rows)).encode()
        print(f"{label}: {source_result}; checker {replay(binary, data, blocker)}")

    valid = lean(directory, "Safety", (FIXTURES / "Safety.lean").read_text())
    chain = export(directory, "Safety", "useKeep")
    if chain != [json.loads(line) for line in (FIXTURES / "safety.ndjson").read_text().splitlines()]:
        raise SystemExit("useKeep fixture drift")
    compare("keep", valid, export(directory, "Safety", "keep"), "")
    compare("useKeep", valid, chain, "")
    compare("risky", valid, export(directory, "Safety", "risky"), SAFETY)
    for root, dependency, probe in [
        ("useKeep", "risky", "def probe : ∀ P : Prop, P → P := risky"),
        ("direct", "risky", "theorem probe : ∀ P : Prop, P → P := risky"),
        ("typed", "riskyType", "theorem probe (h : riskyType) : riskyType := h"),
    ]:
        rows = export(directory, "Safety", root)
        if root != "useKeep":
            compare(root, valid, rows, "unsupported: constant in a type" if root == "typed" else "")
        diagnostic = f"uses unsafe declaration '{dependency}'"
        outcome = lean(directory, "Probe", f"import Safety\n{probe}\n", diagnostic)
        next(row["def"] for row in rows if "def" in row)["safety"] = "unsafe"
        compare(f"{root} (unsafe mutation)", outcome, rows, SAFETY)

    spin = export(directory, "Safety", "useSpin")
    names = {row["in"]: row["str"]["str"] for row in spin if "str" in row}
    if not any(names.get(row["opaque"]["name"]) == "spin" for row in spin if "opaque" in row):
        raise SystemExit("missing opaque spin interface")
    compare("useSpin", valid, spin, STRUCTURE_SHAPE)
    source = "import Safety\ntheorem unfoldSpin : spin 0 = 0 := rfl\n"
    outcome = lean(directory, "Unfold", source, "Not a definitional equality")
    expr = {row["ie"]: row for row in spin if "ie" in row}
    equality = expr[spin[-1]["thm"]["type"]]["app"]
    equality["arg"] = expr[equality["arg"]]["app"]["arg"]
    compare("unfoldSpin (mutation)", outcome, spin, STRUCTURE_SHAPE)


def references(directory):
    def source(module):
        return (FIXTURES / "safety" / f"{module}.lean").read_text()

    lean(directory, "Loop", source("UnsafeLoop").split("theorem")[0])
    loop = export(directory, "Loop", "unsafeLoop")
    for tag, number, diagnostic in [
        ("unsafe", 137, "uses unsafe declaration 'unsafeLoop'"),
        ("partial", 138, "`partialLoop` is not a function"),
    ]:
        module = tag.capitalize() + "Loop"
        outcome = lean(directory, module, source(module), diagnostic)
        name = "falseFrom" + tag.capitalize()
        rows = deepcopy(loop)
        if tag == "partial":
            rows[-3]["str"]["str"] = "partialLoop"
            rows[-1]["def"]["safety"] = "partial"
        rows += [{"in": 7, "str": {"pre": 0, "str": name}},
                 {"thm": {"all": [7], "levelParams": [], "name": 7, "type": 1, "value": 9}}]
        yield f"bad/tutorial/{number}_{name}.ndjson", outcome, rows

    for kind in ["Nat", "String"]:
        module = "Forged" + kind
        text = source(module)
        if kind == "Nat":
            outcome = lean(directory, module, text, "numerals are data in Lean")
            lean(directory, "Prefix", text.split("theorem")[0])
            rows = export(directory, "Prefix", kind)
            rows += [{"in": 7, "str": {"pre": 0, "str": "bad"}}, {"ie": 9, "natVal": "0"},
                     {"thm": {"all": [7], "levelParams": [], "name": 7, "type": 1, "value": 9}}]
        else:
            outcome = lean(directory, module, text)
            rows = export(directory, module, kind, "bad")
        rows[-4]["def"]["hints"] = "opaque"
        yield f"bad/bad-prelude/unsafe-{kind.lower()}-false.ndjson", outcome, rows


def literal_claim(rows):
    names = {row["in"]: row["str"] for row in rows if row.get("in") in (1, 6, 7)}
    expressions = {row["ie"]: row for row in rows if row.get("ie") in (0, 1, 9)}
    declarations = [row for row in rows if "def" in row or "thm" in row]
    return names, expressions, declarations


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("head", type=Path)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--base", type=Path)
    args = parser.parse_args()
    if bool(args.archive) != bool(args.base):
        parser.error("provide --archive and --base together")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if REVISION not in version or "4.38.0-rc1" not in version:
        raise SystemExit(f"wrong Lean: {version}")
    print(version)
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        controls(directory, args.head.resolve())
        with tarfile.open(args.archive) if args.archive else nullcontext() as archive:
            for path, outcome, rows in references(directory):
                if archive is None:
                    data = "\n".join(map(json.dumps, rows)).encode()
                    after = replay(args.head.resolve(), data, GROUP_SIZE)
                    print(f"{path} (reconstructed mutation): {outcome}; checker {after}")
                    continue
                data = archive.extractfile(path).read()
                frozen = [json.loads(line) for line in data.splitlines()]
                if "bad-prelude" in path:
                    rows, frozen = literal_claim(rows), literal_claim(frozen)
                if rows != frozen:
                    raise SystemExit(f"{path}: reconstruction mismatch")
                before = replay(args.base.resolve(), data, GROUP_SIZE)
                after = replay(args.head.resolve(), data, GROUP_SIZE)
                print(f"{path}: {outcome}; base {before}; head {after}")


if __name__ == "__main__":
    main()
