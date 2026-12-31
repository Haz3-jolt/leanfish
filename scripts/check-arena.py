import argparse
from collections import Counter
import io
import json
import subprocess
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


def checked_declarations(binary, lines):
    prefix = bytearray()
    checked = 0
    for line in lines:
        prefix.extend(line)
        try:
            record = json.loads(line)
        except ValueError:
            record = None
        if not isinstance(record, dict):
            if check(binary, prefix) == "accepted":
                raise SystemExit(f"{binary}: cannot identify accepted declaration records")
            break
        if "def" in record or "thm" in record or "inductive" in record:
            if check(binary, prefix) != "accepted":
                break
            if "inductive" in record:
                checked += sum(len(record["inductive"][key]) for key in ("types", "ctors", "recs"))
            else:
                checked += 1
    return checked


def compare(archive, base, head, counts=False):
    inputs = Counter()
    transitions = Counter()
    totals = {"base": Counter(), "head": Counter()}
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
            if counts:
                for side, binary, verdict in (("base", base, before), ("head", head, after)):
                    checked = checked_declarations(binary, io.BytesIO(data))
                    if verdict == "accepted":
                        totals[side]["completed"] += 1
                        totals[side]["declarations"] += checked
                    elif verdict.startswith("unsupported:"):
                        totals[side]["declined_prefixes"] += checked
                    else:
                        totals[side]["rejected_prefixes"] += checked
                    print(f"{case.name}\t{side}\t{verdict}\t{checked}")
    if inputs != {"good": 258, "bad": 235}:
        raise SystemExit(f"expected frozen 493-case public suite, got {inputs}")
    for (group, before, after), count in transitions.most_common():
        print(f"{count:3} {group}: {before} -> {after}")
    if counts:
        for side, total in totals.items():
            print(
                f"{side}: completed={total['completed']} declarations={total['declarations']} "
                f"declined_prefixes={total['declined_prefixes']} "
                f"rejected_prefixes={total['rejected_prefixes']}"
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("archive")
    parser.add_argument("base")
    parser.add_argument("head")
    parser.add_argument(
        "--counts", action="store_true",
        help="replay declaration prefixes separately from whole-input verdicts",
    )
    compare(**vars(parser.parse_args()))
