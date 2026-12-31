from collections import Counter
import subprocess
import sys
import tarfile


def check(binary, data):
    run = subprocess.run([binary], input=data, capture_output=True, timeout=30, env={})
    reason = run.stderr.decode().strip()
    if run.returncode == 0 and not reason:
        return "accepted"
    if run.returncode == 1 and reason.startswith(("malformed:", "invalid:")):
        return reason.split(":")[0]
    if run.returncode == 2 and reason.startswith("unsupported:"):
        return reason
    raise SystemExit(f"{binary}: unexpected exit {run.returncode}: {reason[:200]}")


def compare(archive, base, head):
    inputs = Counter()
    transitions = Counter()
    with tarfile.open(archive, "r|gz") as cases:
        for case in cases:
            group = case.name.split("/")[0]
            inputs[group] += 1
            data = cases.extractfile(case).read()
            before = check(base, data)
            after = check(head, data)
            transitions[group, before, after] += 1
            if after.startswith("unsupported:"):
                if not before.startswith("unsupported:"):
                    raise SystemExit(f"{case.name}: lost {before}")
            elif (after == "accepted") != (group == "good"):
                raise SystemExit(f"{case.name}: wrong verdict {after}")
            elif before == "malformed" and after != before:
                raise SystemExit(f"{case.name}: changed malformed to {after}")
    if inputs != {"good": 258, "bad": 235}:
        raise SystemExit(f"expected frozen 493-case public suite, got {inputs}")
    for (group, before, after), count in transitions.most_common():
        print(f"{count:3} {group}: {before} -> {after}")


if __name__ == "__main__":
    compare(*sys.argv[1:])
