import json
from pathlib import Path
import subprocess
import sys


binary = Path(sys.argv[1]).resolve()
tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
revision = "4b0b4e960f459d46bcc702df65fcda065cba602f"
if subprocess.check_output([tools / "lean", "--githash"], text=True).strip() != revision:
    raise SystemExit("wrong Lean revision")
prefix = subprocess.check_output([tools / "leanexport", "Init", "--", "String.toByteArray"])
records = [json.loads(line) for line in prefix.splitlines()]
names = [""]
for record in records:
    if "in" in record:
        part = record.get("str", record.get("num"))
        parent = names[part["pre"]]
        names.append((parent + "." if parent else "") + str(part.get("str", part.get("i"))))
first = sum("ie" in record for record in records)
one = next(record["il"] for record in records if record.get("succ") == 0)


def check(data, expected, reason=b"", lean=True):
    run = subprocess.run([binary], input=data, capture_output=True, env={}, timeout=30)
    if (run.returncode != expected or run.stdout or not run.stderr.startswith(reason)
            or (expected == 0 and run.stderr)):
        raise SystemExit(f"expected {expected}/{reason}, got {run}")
    if lean:
        replay = subprocess.run([tools / "leanchecker-paranoid", "--from-export", "/dev/stdin"],
                                input=data, capture_output=True, timeout=30)
        if replay.returncode != expected:
            raise SystemExit(f"Lean disagrees: {replay}")


def equality(left, right, project, mixed=False):
    lines = []

    def expr(payload):
        number = first + len(lines)
        lines.append('{"ie":%d,%s}' % (number, payload))
        return number

    def constant(name, levels=()):
        return expr('"const":' + json.dumps({"name": names.index(name), "us": levels}))

    def app(function, *arguments):
        for arg in arguments:
            function = expr('"app":{"fn":%d,"arg":%d}' % (function, arg))
        return function

    def literal(text, to_bytes):
        value = expr('"strVal":' + text)
        return app(constant("String.toByteArray"), value) if to_bytes else value

    family = constant("ByteArray" if project else "String")
    lhs, rhs = literal(left, project), literal(right, project != mixed)
    ty = app(constant("Eq", [one]), family, lhs, rhs)
    proof = app(constant("Eq.refl", [one]), family, lhs)
    name = len(names)
    lines.append(json.dumps({"in": name, "str": {"pre": 0, "str": "literalEquality"}}))
    lines.append(json.dumps({"thm": {"name": name, "type": ty, "value": proof,
                                     "all": [name], "levelParams": []}}))
    return prefix + ("\n".join(lines) + "\n").encode()


check(prefix, 0)
for left, right, equal in [
    ('""', '""', True),
    (r'"\u00e9\u20AC\ud83d\ude00"', '"é€😀"', True),
    (r'"\n\t\/\\\""', r'"\u000a\u0009/\u005c\u0022"', True),
    (r'"a\u0000b"', r'"\u0061\u0000b"', True),
    (r'"a\u0000b"', '"a"', False),
    ('"é"', r'"e\u0301"', False),
    ('"é"', '"Ã©"', False),
    ('""', r'"\u0000"', False),
]:
    for projected in [False, True]:
        check(equality(left, right, projected), 0 if equal else 1, b"" if equal else b"invalid:")
    print(f"literal and projection: {left} = {right}: {equal}")

for project in [False, True]:
    check(equality('"a"', '"a"', project, mixed=True), 1, b"invalid:")

for payload in [br'"\ud800"', br'"\udfff"', br'"\ud800\u0061"', b'"\xc0\x80"', b'"\xff"']:
    check(prefix + b'{"ie":%d,"strVal":%s}\n' % (first, payload), 1, b"malformed:")


def decline_forgery(forged, lean=False):
    data = ("\n".join(map(json.dumps, forged)) + "\n").encode()
    check(data, 0, lean=lean)
    for text in (b"", b"x"):
        check(data + b'{"ie":%d,"strVal":"%s"}\n' % (first, text), 2,
              b"unsupported: unchecked string prelude", lean=False)


for name in ["String.ofByteArray", "ByteArray.mk", "Array.mk", "UInt8.ofBitVec",
             "ByteArray.IsValidUTF8.intro", "List.utf8Encode", "String.utf8EncodeChar"]:
    index = names.index(name)
    forged = [json.loads(line) for line in prefix.splitlines()]
    next(record for record in forged if record.get("in") == index)["str"]["str"] = "renamed"
    decline_forgery(forged)

expressions = [record for record in records if "ie" in record]
encoder = next(record["def"] for record in records
               if record.get("def", {}).get("name") == names.index("List.utf8Encode"))
body = expressions[encoder["value"]]["lam"]["body"]
array = expressions[body]["app"]["arg"]
contents = expressions[array]["app"]["arg"]
byte = expressions[expressions[array]["app"]["fn"]]["app"]["arg"]
nil = next(expr["ie"] for expr in expressions if expr.get("const") ==
           {"name": names.index("List.nil"), "us": [0]})
char_encoder = next(record["def"] for record in records
                    if record.get("def", {}).get("name") == names.index("String.utf8EncodeChar"))
char_body = expressions[expressions[char_encoder["value"]]["lam"]["body"]]
original = char_body.pop("letE")
char_body["app"] = {"fn": nil, "arg": byte}
decline_forgery(records, lean=True)
del char_body["app"]
char_body["letE"] = original

lead, = (expr for expr in expressions if expr.get("natVal") == "240")
lead["natVal"] = "241"
decline_forgery(records, lean=True)
lead["natVal"] = "240"

expressions[contents]["app"] = {"fn": nil, "arg": byte}
decline_forgery(records)

check(prefix + b'{"ie":%d,"byteArrayVal":"61"}\n' % first, 2,
      b"unsupported: byte array literal", lean=False)
