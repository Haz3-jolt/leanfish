import json
from pathlib import Path
import subprocess
import sys


def frontier(export, binary):
    prefix = bytearray()
    report = f"binary={binary} parsed=unavailable verified=unavailable"
    accepted = False
    for position, line in enumerate(export, 1):
        prefix.extend(line)
        run = subprocess.run(
            [binary], input=prefix, capture_output=True, env={"PATH": ""}, timeout=30
        )
        reason = run.stderr.decode().strip()
        accepted = run.returncode == 0 and not run.stdout and not run.stderr
        if accepted:
            if "inductive" in json.loads(line):
                print(f"binary={binary} accepted_inductive_prefix={position}")
            continue
        if not run.stdout and run.returncode == 1 and reason == "malformed: no checked declaration":
            continue
        if not run.stdout and run.returncode == 2 and reason.startswith("unsupported: "):
            variant, = json.loads(line).keys() - {"in", "ie", "il"}
            print(f"{report} first_unsupported={position} variant={variant} "
                  f"reason={reason.removeprefix('unsupported: ')}")
            return
        raise SystemExit(f"{binary}: record {position}: exit {run.returncode}: {reason}")
    if not accepted:
        raise SystemExit(f"{binary}: no checked declaration at EOF")
    print(f"{report} first_unsupported=none verdict=accepted")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: bash scripts/check-structures.sh --frontier EXPORT BINARY")
    with open(sys.argv[1], "rb") as export:
        frontier(export, Path(sys.argv[2]).absolute())
