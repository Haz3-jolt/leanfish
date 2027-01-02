import argparse
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile


def exports(archive):
    valid = Path("tests/fixtures/delta.ndjson").read_bytes()
    invalid = valid.replace(b'"us":[2]', b'"us":[1]')
    if invalid == valid:
        raise SystemExit("missing universe argument")
    yield "deltaSort", valid, None
    yield "deltaSort-bad", invalid, "deltaUse"
    remaining = {
        "good/perf/args-before-unfold.ndjson": None,
        "good/perf/loop-unfolded-once.ndjson": None,
        "bad/perf/loop-unfolded-once-bad.ndjson": "loop_unfolded_once_bad",
        "good/perf/unfold-before-literal.ndjson": None,
        "bad/perf/unfold-before-literal-bad.ndjson": "unfold_before_literal_bad",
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
    executable = shutil.which("leanchecker-paranoid")
    if not executable:
        parser.error("put Lean v4.38.0-rc1's leanchecker-paranoid on PATH (see docs/delta.md)")
    paranoid = Path(executable).resolve()
    compiler = paranoid.with_name("lean")
    if not compiler.is_file():
        parser.error(f"missing Lean v4.38.0-rc1 compiler beside {paranoid}")
    revision = subprocess.check_output([compiler, "--githash"], text=True, timeout=10).strip()
    if revision != "4b0b4e960f459d46bcc702df65fcda065cba602f":
        parser.error(f"expected Lean v4.38.0-rc1 beside {paranoid}, got revision {revision}")
    print(f"Lean revision: {revision}")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.ndjson"
        for name, data, mismatch in exports(args.archive):
            expected = int(mismatch is not None)
            allowed = [expected, 2] if "/perf/" in name else [expected]
            actual = checker(args.binary, data, [2] if args.blocked else allowed)
            path.write_bytes(data)
            lean = subprocess.run(
                [paranoid, "--from-export", path], capture_output=True, timeout=120
            )
            if lean.returncode != expected:
                raise SystemExit(f"{name}: expected Lean {expected}, got {lean}")
            if mismatch is not None:
                diagnostic = f"(kernel) declaration type mismatch, '{mismatch}'"
                if diagnostic.encode() not in lean.stdout + lean.stderr:
                    raise SystemExit(f"{name}: expected {diagnostic}, got {lean}")
                print(diagnostic)
            print(f"{name}: Lean {lean.returncode}, leanfish {actual}")


if __name__ == "__main__":
    main()
