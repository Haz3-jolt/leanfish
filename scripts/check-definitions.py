import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def compare(binary):
    source = Path("tests/fixtures/Definitions.lean")
    with tempfile.TemporaryDirectory() as directory:
        module = Path(directory) / "Definitions.olean"
        subprocess.run(["lean", "-R", source.parent, "-o", module, source], check=True)
        for name in ["propAtType", "sortAtSucc", "keepElement", "arrowAtType", "impredicative"]:
            data = subprocess.check_output(
                ["leanexport", "Definitions", "--", name],
                env={**os.environ, "LEAN_PATH": directory},
            )
            subprocess.run([binary], input=data, check=True)
            print(f"{name}: accepted")
            if name not in ("propAtType", "sortAtSucc"):
                continue
            (line,) = (
                line for line in source.read_text().splitlines() if line.startswith(f"def {name}")
            )
            head, rest = line.split(" : ")
            domain, value = rest.split(" := ")
            negative = Path(directory) / "Negative.lean"
            negative.write_text(f"{head} : {value} := {domain}\n")
            lean = subprocess.run(["lean", "-R", directory, negative], capture_output=True)
            if lean.returncode != 1 or b"type mismatch" not in (lean.stdout + lean.stderr).lower():
                raise SystemExit(f"{name}: expected Lean type mismatch, got {lean}")
            records = [json.loads(line) for line in data.splitlines()]
            (decl,) = (record["def"] for record in records if "def" in record)
            decl["type"], decl["value"] = decl["value"], decl["type"]
            mutated = "\n".join(map(json.dumps, records)).encode()
            result = subprocess.run([binary], input=mutated, capture_output=True)
            if result.returncode != 1 or not result.stderr.startswith(b"invalid:"):
                raise SystemExit(f"{name}: expected typing rejection, got {result}")
            print(f"{name}: reversed type/value rejected by both")


if __name__ == "__main__":
    compare(sys.argv[1])
