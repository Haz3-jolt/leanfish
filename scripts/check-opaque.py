import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def compare(binary, path, data, diagnostic=None):
    path.write_bytes(data)
    lean = subprocess.run(["leanchecker-paranoid", "--from-export", path], capture_output=True)
    fish = subprocess.run([binary], input=data, env={}, capture_output=True)
    expected = int(diagnostic is not None)
    if lean.returncode != expected or (diagnostic and diagnostic not in lean.stdout + lean.stderr):
        raise SystemExit(f"{path.stem}: unexpected Lean result: {lean}")
    correct_error = fish.stderr.startswith(b"invalid:") if expected else not fish.stderr
    if fish.returncode != expected or fish.stdout or not correct_error:
        raise SystemExit(f"{path.stem}: unexpected leanfish result: {fish}")
    print(f"{path.stem}: both {'rejected' if expected else 'accepted'}")


def run(binary, directory):
    source = Path("tests/fixtures/Opaque.lean")
    revision = "4b0b4e960f459d46bcc702df65fcda065cba602f"
    if revision not in subprocess.check_output(["lean", "--version"], text=True):
        raise SystemExit("expected Lean 4.38.0-rc1")
    subprocess.run(["lean", "-R", source.parent, "-o", directory / "Opaque.olean", source], check=True)
    for name in ["Hidden", "useLeft", "same", "wrappedSame", "atProp"]:
        data = subprocess.check_output(
            ["leanexport", "Opaque", "--", name], env={**os.environ, "LEAN_PATH": str(directory)}
        )
        compare(binary, directory / f"{name}.ndjson", data)
        records = [json.loads(line) for line in data.splitlines()]
        expressions = [record for record in records if "ie" in record]
        (prop,) = (expr["ie"] for expr in expressions if expr.get("sort") == 0)
        if name == "Hidden":
            decl = records[-1]["opaque"]
            decl["value"] = len(expressions)
            records.insert(-1, {"ie": decl["value"], "const": {"name": decl["name"], "us": []}})
            diagnostic = b"(kernel) unknown constant 'Hidden'"
        elif name == "useLeft":
            body = expressions[records[-1]["opaque"]["value"]]["lam"]["body"]
            expressions[body]["app"]["arg"] = prop
            diagnostic = b"(kernel) application type mismatch"
        elif name == "same":
            expressions[records[-1]["def"]["type"]]["forallE"]["body"] = prop
            diagnostic = b"(kernel) declaration type mismatch"
        elif name == "wrappedSame":
            result = records[-1]["thm"]["type"]
            for _ in range(3):
                result = expressions[result]["forallE"]["body"]
            expressions[result]["app"]["arg"] = next(
                expr["ie"] for expr in expressions if expr.get("bvar") == 1
            )
            diagnostic = b"(kernel) declaration type mismatch"
        else:
            expressions[records[-1]["thm"]["value"]]["const"]["us"] = []
            diagnostic = b"(kernel) incorrect number of universe levels"
        mutated = "\n".join(map(json.dumps, records)).encode() + b"\n"
        compare(binary, directory / f"bad-{name}.ndjson", mutated, diagnostic)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        run(sys.argv[1], Path(directory))
