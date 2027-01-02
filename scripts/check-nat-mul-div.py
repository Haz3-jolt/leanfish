import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile


def run_test(target, name, **env):
    output = subprocess.check_output(
        ["cargo", "test", "--locked", "--release", *target, name, "--", "--exact"],
        env={**os.environ, **env}, text=True,
    )
    if "test result: ok. 1 passed;" not in output:
        raise SystemExit(f"missing Rust test: {name}")


def differential():
    source = Path("tests/fixtures/NatMulDiv.lean")
    subprocess.run(["lean", source], check=True)
    wrong = []
    for line in source.read_text().splitlines():
        expression, answer = line.removeprefix("example : ").removesuffix(" := rfl").split(" = ")
        wrong.append(f"{expression} = {'7' if answer == '0' else '0'}")
    negative = "".join(f"example : {claim} := rfl\n" for claim in wrong)
    lean = subprocess.run(["lean", "--stdin"], input=negative, capture_output=True, text=True)
    failures = re.findall(r"^<stdin>:(\d+):\d+: error: Type mismatch$", lean.stdout, re.M)
    if (not wrong or lean.returncode != 1 or lean.stderr
            or sorted(map(int, failures)) != list(range(1, len(wrong) + 1))
            or any(f"\n  {claim}\n" not in lean.stdout for claim in wrong)):
        raise SystemExit(f"expected one Lean type mismatch per false claim: {lean}")
    run_test(["--lib"], "kernel::nat_mul_div::tests::lean_claims")
    print(f"Isolated Rust and Lean: {len(wrong)} equalities and {len(wrong)} mismatches")


def check_release(binary, data, status, diagnostic=None):
    result = subprocess.run([binary], input=data, capture_output=True, env={}, timeout=30)
    expected = f"{diagnostic}\n".encode() if diagnostic else b""
    if result.returncode != status or result.stdout or result.stderr != expected:
        raise SystemExit(f"expected release exit {status} ({diagnostic}), got {result}")


def frozen(binary, archive):
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    checker = Path(prefix) / "bin/leanchecker"
    division = "bad/bugs/nat-div-zero.ndjson"
    forged = [f"bad/bad-prelude/forged-nat-{op}-false.ndjson" for op in ("mul", "mod", "gcd")]
    with tarfile.open(archive, "r:gz") as cases:
        for name in [division, *forged]:
            data = cases.extractfile(name).read()
            lean = subprocess.run([checker, "--from-export", "/dev/stdin"], input=data,
                                  capture_output=True, timeout=30)
            if name == division:
                if (lean.returncode != 1 or b"type mismatch, 'div_seven_zero'" not in lean.stdout
                        or b"Eq (Nat.div 7 0) 7" not in lean.stdout):
                    raise SystemExit(f"unexpected Lean division outcome: {lean}")
                declarations = [(17, "inductive"), (27, "def"), (1345, "def")]
                literal, stop, tag, head = 1340, 1534, "def", 291
                status, diagnostic = 2, "unsupported: positive natural recursor"
            else:
                if lean.returncode != 0 or b"default kernel accepts" not in lean.stdout:
                    raise SystemExit(f"changed Lean forgery outcome: {lean}")
                offset = 1 if name == "bad/bad-prelude/forged-nat-mod-false.ndjson" else 0
                declarations = [(58, "inductive"), (84, "inductive"), (122, "inductive"),
                                (126, "def"), (131, "def"), (136, "def"),
                                (147 + offset, "def"), (159 + offset, "thm")]
                literal, stop, tag, head = 139, 164 + offset, "thm", 35
                status, diagnostic = 1, "invalid: product type mismatch"
            lines = data.splitlines(keepends=True)
            if len(lines) < stop or json.loads(lines[stop - 1]).get(tag, {}).get("name") != head:
                raise SystemExit(f"{name}: expected {tag} {head} at line {stop}")
            if json.loads(lines[literal - 1]).get("natVal") != "0":
                raise SystemExit(f"{name}: expected natural zero at line {literal}")
            check_release(binary, b"".join(lines[:declarations[0][0] - 1]), 1,
                          "malformed: no checked declaration")
            for line, kind in declarations:
                if kind not in json.loads(lines[line - 1]):
                    raise SystemExit(f"{name}: expected {kind} at line {line}")
                check_release(binary, b"".join(lines[:line]), 0)
            check_release(binary, b"".join(lines[:literal - 1]), 0)
            check_release(binary, b"".join(lines[:literal]), 0)
            check_release(binary, b"".join(lines[:stop - 1]), 0)
            check_release(binary, b"".join(lines[:stop]), status, diagnostic)
            check_release(binary, data, status, diagnostic)
            print(f"{name}: Lean exit {lean.returncode}; release {diagnostic} at {tag} line {stop}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--frozen", type=Path)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.38.0-rc1," not in version or "4b0b4e960f459d46bcc702df65fcda065cba602f" not in version:
        raise SystemExit(f"wrong Lean: {version}")
    binary = args.binary
    if binary == Path("target/release/leanfish") and not os.path.lexists(binary):
        binary = Path(os.environ.get("CARGO_TARGET_DIR", "target")) / "release/leanfish"
    binary = binary.resolve(strict=True)
    differential()
    run_test(["--test", "cli"], "nat_mul_div::nat_mul_div_acceptance_boundary",
             LEANFISH_TEST_BIN=str(binary))
    if args.frozen:
        frozen(binary, args.frozen)
