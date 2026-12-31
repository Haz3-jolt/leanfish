import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import generate
import run


HERE = Path(__file__).resolve().parent
VERDICTS = {"projections": 0, "shared": 0, "wrong": 1, "scope": 1, "axiom": 2}


class Corpus(unittest.TestCase):
    def test_reproducible(self):
        with tempfile.TemporaryDirectory() as directory:
            manifest = subprocess.check_output([sys.executable, HERE / "generate.py", directory])
            self.assertEqual(hashlib.sha256(manifest).hexdigest(), generate.DIGEST)
            self.assertIn(generate.DIGEST, (HERE / "README.md").read_text())
            cases = json.loads(manifest)["cases"]
            self.assertEqual({case["name"]: case["exit"] for case in cases}, VERDICTS)
            expected = generate.corpus()
            for case in cases:
                name = case["name"]
                data = (Path(directory) / f"{name}.ndjson").read_bytes()
                self.assertEqual(data, expected[name][1])
                self.assertEqual(hashlib.sha256(data).hexdigest(), case["sha256"])

    def test_scopes_and_controls(self):
        for name, (status, data) in generate.corpus().items():
            with self.subTest(name=name):
                lines = iter(data.splitlines())
                self.assertEqual(json.loads(next(lines))["meta"]["format"]["version"], "3.2.0")
                names, terms, declarations = [None], [], set()
                depths, proofs, leaves, errors = set(), set(), set(), []
                for line in lines:
                    record = json.loads(line)
                    if "in" in record:
                        self.assertEqual(record["in"], len(names))
                        self.assertEqual(record["str"]["pre"], 0)
                        names.append(record["str"]["str"])
                    elif "ie" in record:
                        index = record["ie"]
                        self.assertEqual(index, len(terms))
                        for kind in ("forallE", "lam"):
                            if kind in record:
                                binder = record[kind]
                                self.assertEqual(binder["binderInfo"], "default")
                                self.assertLess(binder["name"], len(names))
                                self.assertLess(binder["type"], index)
                                self.assertLess(binder["body"], index)
                        terms.append(record)
                    else:
                        decl = record.get("thm") or record["axiom"]
                        label = names[decl["name"]]
                        self.assertNotIn(label, declarations)
                        declarations.add(label)
                        self.assertEqual(decl["levelParams"], [])
                        if "axiom" in record:
                            self.assertEqual(terms[decl["type"]]["sort"], 0)
                            self.assertFalse(decl["isUnsafe"])
                            errors.append("axiom")
                            continue
                        self.assertEqual(decl["all"], [decl["name"]])
                        context = []
                        result, proof = terms[decl["type"]], terms[decl["value"]]
                        proofs.add(decl["value"])
                        while "forallE" in result:
                            product, abstraction = result["forallE"], proof["lam"]
                            self.assertEqual(product["type"], abstraction["type"])
                            domain = terms[product["type"]]
                            if "sort" in domain:
                                self.assertEqual(domain["sort"], 0)
                                context.append(None)
                            else:
                                target = len(context) - 1 - domain["bvar"]
                                self.assertGreaterEqual(target, 0)
                                self.assertIsNone(context[target])
                                context.append(target)
                            result, proof = terms[product["body"]], terms[abstraction["body"]]
                        depth = len(context)
                        depths.add(depth)
                        goal = depth - 1 - result["bvar"]
                        self.assertGreaterEqual(goal, 0)
                        self.assertIsNone(context[goal])
                        if proof["bvar"] >= depth:
                            self.assertIn(proof["ie"], leaves)
                            errors.append("scope")
                        elif context[-1 - proof["bvar"]] != goal:
                            errors.append("wrong")
                        leaves.add(proof["ie"])
                self.assertEqual(errors, [name] if status else [])
                self.assertGreater(len(declarations), 1)
                if not status:
                    self.assertIn(2, depths)
                    self.assertGreaterEqual(max(depths), 32)
                    self.assertGreater(len(proofs), 100)
                    self.assertLess(len(proofs), len(declarations))


class Runner(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temporary.cleanup)
        cls.root = Path(temporary.name)
        cls.base, cls.head = cls.root / "base", cls.root / "head"
        subprocess.run(
            ["cargo", "build", "--locked", "--offline", "--manifest-path", HERE / "Cargo.toml",
             "--bin", "checker_double", "--target-dir", cls.root],
            check=True,
        )
        cls.base.hardlink_to(cls.root / "debug" / "checker_double")
        cls.head.hardlink_to(cls.base)
        for name, (_, data) in generate.corpus().items():
            (cls.root / name).write_bytes(data)

    def invoke(self, steps, *options):
        script = self.root / "steps"
        script.write_text("".join(f"{binary} {name} {code}\n" for binary, name, code in steps))
        result = subprocess.run(
            [sys.executable, HERE / "run.py", self.base, "--samples", "2", *options],
            env={**os.environ, "BENCH_TEST_STEPS": str(script), "PATH": ""},
            cwd=self.root, capture_output=True, text=True,
        )
        self.assertEqual(script.read_text(), "", result.stderr)
        return result

    def test_paired_release_guard(self):
        gates = [
            (binary, name, code) for binary in ("base", "head") for name, code in VERDICTS.items()
        ]
        timed = [
            (binary, name, 0) for binary in ("base", "head", "head", "base")
            for name in ("projections", "shared")
        ]
        result = self.invoke(gates + timed, "--head", self.head)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["corpus_sha256"], generate.DIGEST)
        self.assertEqual(set(report["checkers"]), {"base", "head"})
        for side, binary in (("base", self.base), ("head", self.head)):
            identity = report["checkers"][side]
            self.assertEqual(identity["path"], str(binary))
            self.assertEqual(identity["sha256"], hashlib.sha256(binary.read_bytes()).hexdigest())
            self.assertEqual(identity["verdicts"], VERDICTS)
        self.assertEqual(report["counter"], "unavailable")
        self.assertEqual(
            [(row["pair"], row["side"]) for row in report["samples"]],
            [(0, "base"), (0, "head"), (1, "head"), (1, "base")],
        )
        for row in report["samples"]:
            self.assertIsNone(row["instructions_u"])
            self.assertEqual(set(row["raw"]), {"projections", "shared"})
            self.assertGreater(row["elapsed_ns"], 0)
            self.assertGreater(row["peak_rss_kib"], 0)
            parts = row["raw"].values()
            self.assertEqual(row["elapsed_ns"], sum(part["elapsed_ns"] for part in parts))
            self.assertEqual(row["peak_rss_kib"], max(part["peak_rss_kib"] for part in parts))
        gates[-1] = ("head", "axiom", 0)
        failed = self.invoke(gates, "--head", self.head)
        self.assertNotEqual(failed.returncode, 0)
        self.assertIn("axiom", failed.stderr)
        self.assertEqual(failed.stdout, "")

    def test_reject_wrong_crash_or_partial_sample(self):
        gates = [("base", name, code) for name, code in VERDICTS.items()]
        for steps in (
            [("base", "projections", 2)],
            gates[:2] + [("base", "wrong", "crash")],
            gates + [("base", "projections", 0), ("base", "shared", 1)],
        ):
            result = self.invoke(steps)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
        self.assertNotEqual(self.invoke([], "--samples", "0").returncode, 0)

    def test_counters(self):
        line = "1823;;instructions:u;123;100.00;;\n"
        self.assertEqual(run.instructions(line), 1823)
        for raw in (
            "", "<not counted>;;instructions:u", line * 2, line.replace("1823", "0"),
            line.replace(":u", ":k"), line.replace("100.00", "82.00"),
        ):
            with self.assertRaises(ValueError):
                run.instructions(raw)
        with patch("run.execute", return_value=(0, 1)):
            for enabled in (True, False):
                with self.assertRaises(ValueError):
                    run.measure(self.base, self.root / "shared", enabled)
        with patch("run.shutil.which", return_value="perf"), patch("run.count", side_effect=PermissionError):
            self.assertFalse(run.available())

    def test_counts_entire_valid_workload(self):
        def simulate(command, source, expected=0):
            if command[0] == "perf":
                self.assertEqual(command[command.index("-e") + 1], "instructions:u")
                value = {"projections": 41, "shared": 63, "null": 10}[source.stem]
                output = f"{value};;instructions:u;123;100.00;;\n"
            elif command[0] == "/usr/bin/time":
                output = "123\n"
            else:
                return expected, 1
            Path(command[command.index("-o") + 1]).write_text(output)
            return 0, 1

        with patch("run.shutil.which", return_value="perf"), patch("run.execute", simulate):
            report = run.benchmark(self.root, {"base": self.base}, 2)
        self.assertEqual(report["counter"], "instructions:u")
        self.assertEqual([row["instructions_u"] for row in report["samples"]], [104, 104])


if __name__ == "__main__":
    unittest.main()
