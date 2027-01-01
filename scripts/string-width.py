import json
from pathlib import Path
import subprocess


def replay(label, data, missing=False):
    path = Path(f"target/uint8-{label}.ndjson")
    path.write_bytes(data)
    result = subprocess.run(
        ["leanchecker-paranoid", "--from-export", path],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    print(f"{label}: {result.stdout.strip()}")
    if missing:
        if result.returncode != 1 or "unknown constant 'instNatPowNat'" not in result.stdout:
            raise SystemExit("expected unresolved power instance")
    else:
        result.check_returncode()


def export(records):
    return b"".join(
        json.dumps(record, ensure_ascii=False, separators=(",", ":")).encode() + b"\n"
        for record in records
    )


def mutate(label, record, field, replacement):
    original = record[field]
    if original == replacement:
        raise SystemExit(f"{label}: ineffective mutation")
    record[field] = replacement
    replay(label, export(records))
    record[field] = original


def arguments(index, head):
    args = []
    while "app" in expressions[index]:
        app = expressions[index]["app"]
        args.append(app["arg"])
        index = app["fn"]
    if names[expressions[index]["const"]["name"]] != head:
        raise SystemExit(f"expected application of {head}")
    return args[::-1]


Path("target").mkdir(exist_ok=True)
data = subprocess.check_output(["leanexport", "Init", "--", "UInt8"])
records = [json.loads(line) for line in data.splitlines()]
names = {0: ""}
expressions = {}
constants = {}
definitions = {}
constructors = {}
for record in records:
    if "str" in record:
        part = record["str"]
        names[record["in"]] = (names[part["pre"]] + "." + part["str"]).lstrip(".")
    elif "num" in record:
        names[record["in"]] = names[record["num"]["pre"]] + "." + str(record["num"]["i"])
    elif "ie" in record:
        expressions[record["ie"]] = record
        if "const" in record:
            constants[names[record["const"]["name"]]] = record["ie"]
    elif "def" in record:
        definitions[names[record["def"]["name"]]] = record
    elif "inductive" in record:
        for ctor in record["inductive"]["ctors"]:
            constructors[names[ctor["name"]]] = expressions[ctor["type"]]

field = expressions[constructors["BitVec.ofFin"]["forallE"]["body"]]["forallE"]
bound, = arguments(field["type"], "Fin")
*_, base, exponent = arguments(bound, "HPow.hPow")
width, = arguments(constructors["UInt8.ofBitVec"]["forallE"]["type"], "BitVec")
if expressions[exponent]["bvar"] != 0:
    raise SystemExit("expected the BitVec parameter as exponent")
replay("original", data)
for label, term, before, after in [("wide", width, "8", "16"), ("base", base, "2", "3")]:
    _, numeral, instance = arguments(term, "OfNat.ofNat")
    if arguments(instance, "instOfNatNat") != [numeral] or expressions[numeral]["natVal"] != before:
        raise SystemExit(f"{label}: unexpected exported numeral")
    mutate(label, expressions[numeral], "natVal", after)

of_nat = expressions[definitions["instOfNatNat"]["def"]["value"]]
payload = expressions[of_nat["lam"]["body"]]["app"]
mutate("zero", payload, "arg", constants["Nat.zero"])
instance = definitions["instNatPowNat"]
power = expressions[instance["def"]["value"]]["app"]
if power["arg"] != constants["Nat.pow"]:
    raise SystemExit("unexpected NatPow implementation")
mutate("mul", power, "arg", constants["Nat.mul"])
replay("missing", export(record for record in records if record is not instance), missing=True)
