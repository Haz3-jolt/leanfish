import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile
from time import perf_counter_ns

import generate


def execute(command, source, expected=0):
    with source.open("rb") as stream:
        start = perf_counter_ns()
        with subprocess.Popen(
            command, stdin=stream, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
            start_new_session=True, env={**os.environ, "LC_ALL": "C"},
        ) as child:
            try:
                _, diagnostic = child.communicate(timeout=60)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                raise ValueError(f"{source.name}: timeout") from None
            elapsed = perf_counter_ns() - start
            if child.returncode != expected:
                raise ValueError(
                    f"{command[-1]} on {source.name}: expected {expected}, got {child.returncode}: "
                    + diagnostic[-500:].decode(errors="replace")
                )
            return child.returncode, elapsed


def instructions(output):
    rows = [row.split(";") for row in output.splitlines() if row and not row.startswith("#")]
    if len(rows) != 1 or len(rows[0]) < 5:
        raise ValueError("missing or ambiguous instruction sample")
    count, _, event, runtime, coverage = rows[0][:5]
    if event != "instructions:u" or float(coverage) != 100 or int(runtime) <= 0 or int(count) <= 0:
        raise ValueError("invalid or partial instruction sample")
    return int(count)


def count(checker, source):
    with tempfile.NamedTemporaryFile(mode="r") as output:
        command = [
            "perf", "stat", "-x", ";", "--no-big-num", "--no-scale",
            "-e", "instructions:u", "-o", output.name, "--", checker,
        ]
        execute(command, source)
        return instructions(output.read())


def available():
    if shutil.which("perf"):
        try:
            count("/usr/bin/true", Path(os.devnull))
            return True
        except (OSError, ValueError):
            pass
    return False


def measure(checker, source, counter):
    total = count(checker, source) if counter else None
    with tempfile.NamedTemporaryFile(mode="r") as output:
        _, elapsed = execute(["/usr/bin/time", "-f", "%M", "-o", output.name, "--", checker], source)
        rss = int(output.read())
        if elapsed <= 0 or rss <= 0:
            raise ValueError("missing elapsed time or peak RSS")
    return {"instructions_u": total, "elapsed_ns": elapsed, "peak_rss_kib": rss}


def benchmark(directory, binaries, repeats):
    if repeats < 1:
        raise ValueError("need at least one sample")
    manifest = generate.generate(directory)
    digest = sha256(manifest).hexdigest()
    if digest != generate.DIGEST:
        raise ValueError("corpus digest changed")
    corpus = json.loads(manifest)
    cases = {case["name"]: case["exit"] for case in corpus["cases"]}
    paths = {name: directory / f"{name}.ndjson" for name in cases}
    identities = {}
    for side, checker in binaries.items():
        identities[side] = {
            "path": str(checker), "sha256": sha256(checker.read_bytes()).hexdigest(), "verdicts": {},
        }
        for name, expected in cases.items():
            status, _ = execute([checker], paths[name], expected)
            identities[side]["verdicts"][name] = status

    counter = available()
    samples = []
    for pair in range(repeats):
        for side in (reversed(binaries) if pair % 2 else binaries):
            raw = {
                name: measure(binaries[side], paths[name], counter)
                for name in cases if cases[name] == 0
            }
            samples.append({
                "pair": pair, "side": side, "raw": raw,
                "elapsed_ns": sum(part["elapsed_ns"] for part in raw.values()),
                "peak_rss_kib": max(part["peak_rss_kib"] for part in raw.values()),
                "instructions_u": sum(part["instructions_u"] for part in raw.values()) if counter else None,
            })
    return {
        "corpus": corpus, "corpus_sha256": digest, "checkers": identities,
        "counter": "instructions:u" if counter else "unavailable", "samples": samples,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Gate every verdict before sampling valid exports")
    parser.add_argument("checker", type=Path)
    parser.add_argument("--head", type=Path, help="second executable for alternating paired runs")
    parser.add_argument("--samples", type=int, default=10, help="complete rounds per executable")
    args = parser.parse_args()
    binaries = {"base": args.checker.absolute()}
    if args.head:
        binaries["head"] = args.head.absolute()
    try:
        with tempfile.TemporaryDirectory() as directory:
            report = benchmark(Path(directory), binaries, args.samples)
        print(json.dumps(report))
    except (OSError, ValueError) as error:
        parser.exit(1, f"benchmark failed: {error}\n")
