import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys


VERSION = "1.0.0"
DIGEST = "25aca31c52fc9a024b2717d5062696139eb1c5744e2d469d35be7c77be45a1f8"


def line(record):
    return (json.dumps(record, separators=(",", ":"), sort_keys=True) + "\n").encode()


class Export:
    def __init__(self):
        self.data = bytearray(line({"meta": {
            "format": {"version": "3.2.0"},
            "exporter": {"name": "leanfish-bench", "version": VERSION},
            "lean": {"version": "synthetic", "githash": "synthetic"},
        }}))
        self.terms = {}
        self.names = 0
        self.prop = self.term("sort", 0)
        self.proposition = self.name("P")
        self.hypothesis = self.name("h")

    def name(self, label):
        self.names += 1
        self.data.extend(line({"in": self.names, "str": {"pre": 0, "str": label}}))
        return self.names

    def term(self, kind, value):
        key = (kind, value)
        if key not in self.terms:
            self.terms[key] = len(self.terms)
            if kind in ("forallE", "lam"):
                domain, body = value
                name = self.proposition if domain == self.prop else self.hypothesis
                value = {"name": name, "type": domain, "body": body, "binderInfo": "default"}
            self.data.extend(line({"ie": self.terms[key], kind: value}))
        return self.terms[key]

    def proof(self, domains, goal, witness):
        result = self.term("bvar", goal)
        value = self.term("bvar", witness)
        for domain in reversed(domains):
            result = self.term("forallE", (domain, result))
            value = self.term("lam", (domain, value))
        return result, value

    def declare(self, result, value):
        name = self.name(f"theorem{self.names}")
        self.data.extend(line({"thm": {
            "name": name, "all": [name], "levelParams": [], "type": result, "value": value,
        }}))


def valid(shared):
    export = Export()
    proofs = []
    for count in range(1, 33):
        if shared:
            domains = [export.prop] + [export.term("bvar", index) for index in range(count)]
            for choice in range(count):
                proofs.append(export.proof(domains, count, choice))
        else:
            domains = [export.prop, export.term("bvar", 0)] * count
            for choice in range(count):
                proofs.append(export.proof(domains, 2 * choice + 1, 2 * choice))
    for result, value in proofs * 32:
        export.declare(result, value)
    return bytes(export.data)


def control(kind):
    export = Export()
    pair = [export.prop, export.term("bvar", 0)]
    export.declare(*export.proof(pair * 3, 5, 4))
    if kind == "axiom":
        export.data.extend(line({"axiom": {
            "name": export.name("assumption"), "levelParams": [],
            "type": export.prop, "isUnsafe": False,
        }}))
    else:
        export.declare(*export.proof(pair * 2, 1, {"wrong": 2, "scope": 4}[kind]))
    return bytes(export.data)


def corpus():
    return {
        "projections": (0, valid(shared=False)),
        "shared": (0, valid(shared=True)),
        "wrong": (1, control("wrong")),
        "scope": (1, control("scope")),
        "axiom": (2, control("axiom")),
    }


def generate(directory):
    directory.mkdir(parents=True, exist_ok=True)
    cases = []
    for name, (status, data) in corpus().items():
        (directory / f"{name}.ndjson").write_bytes(data)
        cases.append({"name": name, "exit": status, "sha256": sha256(data).hexdigest()})
    return line({"version": VERSION, "cases": cases})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Write the synthetic exports and print the manifest")
    parser.add_argument("directory", type=Path)
    sys.stdout.buffer.write(generate(parser.parse_args().directory))
