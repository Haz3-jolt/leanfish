import argparse
from pathlib import Path
import subprocess
import tarfile
import tempfile


def exports(archive):
    valid = Path("tests/fixtures/delta.ndjson").read_bytes()
    invalid = valid.replace(b'"us":[2]', b'"us":[1]')
    if invalid == valid:
        raise SystemExit("missing universe argument")
    yield "deltaSort", valid, 0
    yield "deltaSort-bad", invalid, 1
    remaining = {
        "good/perf/args-before-unfold.ndjson": 0,
        "good/perf/loop-unfolded-once.ndjson": 0,
        "bad/perf/loop-unfolded-once-bad.ndjson": 1,
        "good/perf/unfold-before-literal.ndjson": 0,
        "bad/perf/unfold-before-literal-bad.ndjson": 1,
    }
    with tarfile.open(archive, "r|gz") as cases:
        for case in cases:
            if case.name in remaining:
                yield case.name, cases.extractfile(case).read(), remaining.pop(case.name)
    if remaining:
        raise SystemExit(f"missing frozen exports: {remaining}")


def checker(binary, data, expected):
    result = subprocess.run([binary], input=data, capture_output=True, env={}, timeout=30)
    prefixes = {0: b"", 1: b"invalid:", 2: b"unsupported:"}
    if (result.returncode not in expected or result.stdout
            or not result.stderr.startswith(prefixes[result.returncode])
            or (result.returncode == 0 and result.stderr)):
        raise SystemExit(f"expected {expected}, got {result}")
    return result.returncode


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--blocked", action="store_true", help="require declines before integration")
    parser.add_argument("binary")
    parser.add_argument("archive")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.ndjson"
        for name, data, expected in exports(args.archive):
            allowed = [expected, 2] if "/perf/" in name else [expected]
            actual = checker(args.binary, data, [2] if args.blocked else allowed)
            path.write_bytes(data)
            lean = subprocess.run(
                ["leanchecker-paranoid", "--from-export", path], capture_output=True, timeout=120
            )
            if lean.returncode != expected:
                raise SystemExit(f"{name}: expected Lean {expected}, got {lean}")
            print(f"{name}: Lean {lean.returncode}, leanfish {actual}")
            if expected:
                print((lean.stdout + lean.stderr).decode(errors="replace")[:500])


if __name__ == "__main__":
    main()
