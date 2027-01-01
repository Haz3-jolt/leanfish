import json
from pathlib import Path
import subprocess
import sys


directory = Path(sys.argv[1])
binary = sys.argv[2]


def check_release(path, valid=True, lean_error=None, rust_error=b"inductive eliminator or rule"):
    with path.open("rb") as stream:
        actual = subprocess.run([binary], stdin=stream, capture_output=True, env={}, timeout=30)
    diagnostic = b"" if valid else b"invalid: " + rust_error + b"\n"
    if (actual.returncode, actual.stdout, actual.stderr) != (int(not valid), b"", diagnostic):
        raise SystemExit(f"{path}: unexpected release result {actual}")


def check(path, valid=True, lean_error=b"Invalid recursor", rust_error=b"inductive eliminator or rule"):
    reference = subprocess.run(["leanchecker", "--from-export", path], capture_output=True)
    if reference.returncode != int(not valid) or (
        not valid and lean_error not in reference.stdout + reference.stderr
    ):
        raise SystemExit(f"{path}: unexpected Lean result {reference}")
    check_release(path, valid, rust_error=rust_error)


def large_structure(name, parameters, fields, fresh=False, distinct=False, annotated=False,
                    unused=0, maximum=0, separate_prefixes=False, verify=check, vary_maximum=False,
                    live_joins=0, successor=False, function_field=False, disjoint=False, successors=1,
                    vary_relevant=False, join=None, width=128, maximum_slots=1, applied=False,
                    shared_depth=0, successive=False):
    records = list(map(json.loads, (directory / "NBox.ndjson").read_text().splitlines()))
    group = records.pop()["inductive"]
    records[1]["str"]["str"] = name
    expressions = [row for row in records if "ie" in row]

    def add(**node):
        index = len(expressions)
        node["ie"] = index
        expressions.append(node)
        records.append(node)
        return index

    def apply(head, count, shift=0):
        for index in reversed(range(shift, shift + count)):
            head = add(app=dict(fn=head, arg=variables[index]))
        return head

    def bind(domains, body, kind="forallE"):
        for domain in reversed(domains):
            body = add(**{kind: dict(binderInfo="default", name=4, type=domain, body=body)})
        return body

    type_sort, type_arrow, family_head, motive_sort, constructor_head = 0, 1, 3, 9, 11
    family, constructor, recursor = [group[key][0] for key in ("types", "ctors", "recs")]
    if maximum:
        names = list(range(10, 10 + maximum))
        levels = list(range(3, 3 + maximum))
        for param, level in zip(names, levels):
            records.append({"in": param, "str": dict(pre=0, str=f"level{param}")})
            records.append(dict(il=level, param=param))
        root = levels[0]
        for index, level in enumerate(levels[1:], levels[-1] + 1):
            records.append(dict(il=index, max=[root, level]))
            root = index
        records.append(dict(il=root + 1, succ=root))
        if disjoint:
            middle = maximum // 2
            left = root - middle
            right = levels[middle]
            for index, level in enumerate(levels[middle + 1:], root + 2):
                records.append(dict(il=index, max=[right, level]))
                right = index
        if parameters:
            type_sort = add(sort=root + 1)
        family["levelParams"] = constructor["levelParams"] = names
        recursor["levelParams"].extend(names)
        family_head = add(const=dict(name=family["name"], us=levels))
        constructor_head = add(const=dict(name=constructor["name"], us=levels))
    variables = [add(bvar=index) for index in range(parameters + fields + 2)]
    rec_params = [add(sort=1) if fresh else type_sort for _ in range(parameters)]
    if maximum and distinct:
        bound = 1
        for index in range(1, parameters):
            level = root + 2 * index
            records.append(dict(il=level, succ=bound))
            bound = level
            records.append(dict(il=level + 1, max=[bound, root + 1]))
            rec_params[index] = add(sort=level + 1)
    elif parameters and (distinct or annotated):
        records.append(dict(il=3, succ=1))
        if distinct and unused <= 1:
            for index in range(1, parameters):
                level = index + 3
                records.append(dict(il=level, succ=level - 1))
                if not unused:
                    rec_params[index] = add(sort=level - 1)
    if annotated:
        records.append({"in": 10, "str": dict(pre=0, str="outParam")})
        names = list(range(11, 11 + unused + maximum_slots - 1))
        for param in names:
            records.append({"in": param, "str": dict(pre=0, str=f"formal{param}")})
        identity_sort = motive_sort
        if maximum_slots > 1:
            highest = parameters + 3
            records.append(dict(il=highest, succ=highest - 1))
            domain = 2
            for index, param in enumerate(names[unused:]):
                other = highest + 1 + 2 * index
                records.extend([dict(il=other, param=param), dict(il=other + 1, max=[other, domain])])
                domain = other + 1
            identity_sort = add(sort=domain)
        records.append({"def": dict(all=[10], levelParams=names + [6], name=10, safety="safe",
                                    type=bind([identity_sort], identity_sort), hints=dict(regular=1),
                                    value=bind([identity_sort], variables[0], "lam"))})
        params = []
        for index, argument in enumerate(rec_params if fresh or distinct else [type_sort]):
            level = 3 + index
            if fresh:
                level = 4 + index
                records.append(dict(il=level, max=[3, 3]))
            if unused > 1:
                arguments = [(index >> bit) & 1 for bit in range(unused)] + [3]
            else:
                arguments = [level, 3] if unused else [level] * maximum_slots
            identity = add(const=dict(name=10, us=arguments))
            params.append(add(app=dict(fn=identity, arg=argument)))
        if not fresh and not distinct:
            params *= parameters
        ctor_params = params.copy()
        ctor_params[-1] = add(app=expressions[params[-1]]["app"].copy())
    else:
        params = rec_params
        ctor_params = [add(sort=1) for _ in params] if fresh else params
        if parameters and distinct:
            ctor_params = params.copy()
            ctor_params[-1] = add(sort=expressions[params[-1]]["sort"])
    if not parameters:
        alias = 10 + maximum
        levels = list(range(alias + 1, alias + 1 + width))
        for index in [alias, *levels]:
            records.append({"in": index, "str": dict(pre=0, str=f"Alias{index}")})
        param = right + 1 if disjoint else root + 2 if maximum else 3
        records.extend([dict(il=param, param=levels[-1]), dict(il=param + 1, succ=param)])
        value = param
        declared = param + 1
        if shared_depth:
            for level in range(declared + 1, declared + 1 + shared_depth):
                records.append(dict(il=level, max=[param, value]))
                value = level
        elif successors > 1:
            if maximum_slots > 1:
                for index, name_id in enumerate(levels[-maximum_slots:-1]):
                    other = declared + 1 + 2 * index
                    records.extend([dict(il=other, param=name_id), dict(il=other + 1, max=[other, value])])
                    value = other + 1
                declared = value + 1
                records.append(dict(il=declared, succ=value))
            if join:
                other = declared + 1
                declared = other + 2
                records.extend([dict(il=other, param=levels[63]),
                                {"il": other + 1, join: [other, param]},
                                dict(il=declared, succ=other + 1)])
            numerals = [0, 1]
            for _ in range(1, successors):
                value = declared
                declared += 2
                records.extend([dict(il=declared - 1, succ=numerals[-1]), dict(il=declared, succ=value)])
                numerals.append(declared - 1)
            if vary_relevant:
                for level in range(declared + 1, declared + fields):
                    records.append(dict(il=level, succ=numerals[-1]))
                    numerals.append(level)
            type_sort = add(sort=numerals[-1])
        elif disjoint:
            other = param + 2
            records.extend([dict(il=other, param=levels[-2]),
                            dict(il=other + 1, max=[other, param]),
                            dict(il=other + 2, succ=other + 1),
                            dict(il=other + 3, imax=[other, param]),
                            dict(il=other + 4, max=[other + 1, other + 3])])
            declared = other + 2
            value = other + 4
            type_sort = add(sort=root + 1)
        elif live_joins:
            result_level = root + 1
            if successor:
                value = param + 1
                declared = param + 2
                result_level = param + 3
                records.extend([dict(il=declared, succ=value), dict(il=result_level, succ=root + 1)])
            type_sort = add(sort=result_level)
            first_join = max(declared, result_level) + 1
            for index in range(first_join, first_join + live_joins):
                records.append(dict(il=index, imax=[param, value]))
                value = index
        elif maximum:
            wide = param + 2
            records.extend([dict(il=wide, param=levels[-2]),
                            dict(il=wide + 1, imax=[wide, wide]),
                            dict(il=wide + 2, imax=[wide + 1, 0]),
                            dict(il=wide + 3, max=[wide + 2, param])])
            value = wide + 3
        signature, definition = add(sort=declared), add(sort=value)
        if applied:
            domain = add(sort=1)
            signature = bind([domain], signature)
            definition = bind([domain], definition, "lam")
            operand = add(sort=0)
        aliases = []
        for index in range(fields if fresh or distinct or successors > 1 or shared_depth else 2):
            if shared_depth and index:
                alias = levels[-1] + index
                records.append({"in": alias, "str": dict(pre=0, str=f"Alias{alias}")})
            if not index or shared_depth:
                if successive:
                    definition = add(sort=declared + 1 + index)
                records.append({"def": dict(all=[alias], levelParams=levels, name=alias, type=signature,
                                            value=definition, safety="safe", hints="opaque")})
            arguments = [0] * len(levels)
            if fresh:
                level = 5 + index
                records.append(dict(il=level, max=[0, 0]))
                arguments = [level] * len(levels)
            if distinct:
                for bit in range(index.bit_length()):
                    arguments[bit] = (index >> bit) & 1
            if vary_relevant:
                arguments[-maximum_slots:] = [numerals[index]] * maximum_slots
                if join:
                    arguments[63] = numerals[fields - 1 - index]
            elif disjoint:
                arguments[-2:] = [left, right]
            elif live_joins:
                arguments[-1] = root
            elif maximum:
                arguments[-2] = root - index if vary_maximum else root
            aliases.append(add(const=dict(name=alias, us=arguments)))
        field_types = [bind([term], add(sort=0)) for term in aliases] if function_field else aliases
        if applied:
            field_types = [add(app=dict(fn=term, arg=operand)) for term in aliases]

    def domains(shift):
        if parameters:
            return [variables[parameters + shift - 1]]
        return [field_types[index % len(field_types)] for index in range(fields)]

    family.update(numParams=parameters, type=bind(params, type_sort))
    result = apply(family_head, parameters, fields)
    constructor.update(numParams=parameters, numFields=fields, type=bind(ctor_params + domains(0), result))
    motive = bind([apply(family_head, parameters)], motive_sort)
    constructed = apply(apply(constructor_head, parameters, fields + 1), fields)
    minor = bind(domains(1), add(app=dict(fn=variables[fields], arg=constructed)))
    if separate_prefixes:
        rec_params = [add(sort=1)] * parameters
        rule_params = [add(sort=1)] * parameters
    else:
        rule_params = rec_params
    prefix = rec_params + [motive, minor]
    major = apply(family_head, parameters, 2)
    recursor.update(numParams=parameters, type=bind(prefix + [major], apply(variables[2], 1)))
    rule = recursor["rules"][0]
    body = apply(variables[fields], fields)
    rule.update(nfields=fields, rhs=bind(rule_params + [motive, minor] + domains(2), body, "lam"))

    def write(case):
        path = directory / f"{name}-{case}.ndjson"
        with path.open("w") as output:
            for row in records:
                print(json.dumps(row), file=output)
            print(json.dumps({"inductive": group}), file=output)
        return path

    verify(write("valid"))
    expressions[body]["app"]["arg"] = variables[1]
    verify(write("forged"), False)
    expressions[body]["app"]["arg"] = variables[0]
    if separate_prefixes:
        for label, head, kind in [("rec", recursor["type"], "forallE"), ("rule", rule["rhs"], "lam")]:
            for _ in range(parameters - 1):
                head = expressions[head][kind]["body"]
            binder = expressions[head][kind]
            original = binder["type"]
            binder["type"] = motive_sort
            verify(write(f"{label}-domain"), False)
            binder["type"] = original
    if annotated:
        last = expressions[ctor_params[-1]]["app"]
        if distinct and not unused:
            last.update(expressions[params[-2]]["app"])
        else:
            last["arg"] = type_arrow
        verify(write("domain"), False, b"application type mismatch", b"product type mismatch")
        if unused or maximum_slots > 1:
            last.update(expressions[params[-1]]["app"])
            arguments = expressions[last["fn"]]["const"]["us"]
            original = arguments[-1]
            arguments[-1] = highest if maximum_slots > 1 else 1
            verify(write("level"), False, b"application type mismatch", b"product type mismatch")
            arguments[-1] = original
            arguments[0] = 2
            verify(write("scope"), False, b"undefined universe level parameter", b"unbound universe parameter")
            arguments.pop(0)
            verify(write("arity"), False, b"incorrect number of universe levels", b"universe arity mismatch")
    elif parameters and (fresh or distinct):
        expressions[ctor_params[-1]]["sort"] = 0
        verify(write("domain"), False, b"application type mismatch", b"product type mismatch")
    if not parameters:
        arguments = expressions[aliases[-1]]["const"]["us"]
        slot = 63 if join and vary_relevant else -maximum_slots
        original = arguments[slot]
        if vary_relevant:
            arguments[slot] = numerals[fields]
        else:
            arguments[slot] = root + 1 if live_joins or disjoint else 1
        error = f"universe level of type_of(arg #{len(aliases)})".encode()
        check(write("level"), False, error, b"constructor field universe")
        if distinct or successors > 1 or shared_depth:
            arguments[slot] = original
            arguments[-2 if vary_maximum else 0] = param
            check(write("scope"), False, b"undefined universe level parameter", b"unbound universe parameter")
            arguments.pop(0)
            check(write("arity"), False, b"incorrect number of universe levels", b"universe arity mismatch")


annotation_pairs = sys.argv[3:] == ["--annotation-pairs"]
for slots, count in [(96, 5600), (96, 6200), (22, 26000)]:
    family = f"AnnotatedMax{slots}x{count}"
    large_structure(family, count, 1, annotated=True, distinct=True, maximum_slots=slots, verify=check_release)
    if annotation_pairs:
        check(directory / f"{family}-valid.ndjson")
        check(directory / f"{family}-forged.ndjson", False)
if annotation_pairs:
    sys.exit(0)

large_structure("WideAnnotated31250", 31250, 1, annotated=True, distinct=True, unused=127, verify=check_release)
large_structure("Wide225000", 225000, 1, verify=check_release)
large_structure("WideSeparate225000", 225000, 1, separate_prefixes=True, verify=check_release)
large_structure("Wide250000", 250000, 1, verify=check_release)
if sys.argv[3:] == ["--extreme"]:
    sys.exit(0)

large_structure("Wide15000", 15000, 1)
large_structure("Annotated25000", 25000, 1, annotated=True, verify=check_release)
large_structure("FreshAnnotated25000", 25000, 1, annotated=True, fresh=True, verify=check_release)
large_structure("UnusedAnnotated14286", 14286, 1, annotated=True, distinct=True, unused=1)
large_structure("WideAnnotated4096", 4096, 1, annotated=True, distinct=True, unused=127)
large_structure("Maximum96", 5, 1, maximum=96)
large_structure("DistinctMaximum96", 800, 1, maximum=96, distinct=True)
large_structure("Separate4096", 4096, 1, separate_prefixes=True)
large_structure("DistinctAnnotated14286", 14286, 1, annotated=True, distinct=True)
for slots in (22, 96):
    large_structure(f"AnnotatedMax{slots}x128", 128, 1, annotated=True, distinct=True,
                    maximum_slots=slots)
large_structure("DistinctAnnotated100000", 100000, 1, annotated=True, distinct=True, verify=check_release)
large_structure("Distinct100000", 100000, 1, distinct=True, verify=check_release)
large_structure("Wide50000", 50000, 1, verify=check_release)
large_structure("Fresh50000", 50000, 1, fresh=True, verify=check_release)
large_structure("Wide100000", 100000, 1, verify=check_release)
large_structure("Repeated", 0, 800)
large_structure("FreshLevels", 0, 800, fresh=True)
large_structure("DistinctLevels", 0, 800, distinct=True)
for depth in (950, 1000):
    large_structure(f"SharedBody{depth}", 0, 4000, width=1, shared_depth=depth)
for count in (2800, 2900):
    large_structure(f"SharedBodyPrefixes{count}", 0, count, width=1, shared_depth=count, successive=True)
large_structure("Successors160", 0, 4000, distinct=True, successors=160)
for slots in (20, 22):
    large_structure(f"SuccessorsMax{slots}Slots", 0, 4000, successors=170,
                    vary_relevant=True, maximum_slots=slots)
for width, depth in [(1, 380), (64, 380), (128, 360), (128, 380)]:
    large_structure(f"SuccessorsApplied{width}x{depth}", 0, 2000, successors=depth,
                    vary_relevant=True, width=width, applied=True)
for prefix in ("", "Pi"):
    for join in ("", "max", "imax"):
        for suffix, unused, relevant in [("Shared", False, False), ("180", True, False),
                                         ("Relevant", False, True), ("Both", True, True)]:
            large_structure(f"Successors{prefix}{join.title()}{suffix}", 0, 4000, successors=180,
                            distinct=unused, vary_relevant=relevant, join=join, function_field=bool(prefix))
for fields in (5, 800):
    large_structure(f"AliasMaximum{fields}", 0, fields, distinct=True, maximum=96)
for fields in (4, 5):
    large_structure(f"DistinctAliasMaximum{fields}", 0, fields, distinct=True, maximum=96, vary_maximum=True)
for prefix in ("", "Pi"):
    for variant, joins in [("Equal", 5), ("Successor", 5), ("Repeated", 425)]:
        large_structure(f"{prefix}{variant}AliasMaximum", 0, 1, distinct=True, maximum=96,
                        live_joins=joins, successor=variant == "Successor", function_field=bool(prefix))
    for width in (48, 54):
        large_structure(f"{prefix}DisjointAliasMaximum{width}", 0, 1, distinct=True,
                        maximum=2 * width, disjoint=True, function_field=bool(prefix))


def duplicate(family, target, valid=True):
    records = list(map(json.loads, (directory / f"{family}.ndjson").read_text().splitlines()))
    group = records.pop()
    expressions = [record for record in records if "ie" in record]

    def append(**node):
        index = len(expressions)
        record = dict(ie=index, **node)
        expressions.append(record)
        records.append(record)
        return index

    if family == "Parcel":
        records.extend([{"il": 4, "param": 2 if valid else 7}, {"il": 5, "succ": 4}])
        rule = group["inductive"]["recs"][0]["rules"][0]
        rule["rhs"] = append(lam=dict(expressions[rule["rhs"]]["lam"], type=append(sort=5)))
    elif family == "Stem":
        records.append({"il": 4, "max": [2, 2]})
        second = group["inductive"]["types"][1]
        binder = expressions[second["type"]]["forallE"]
        second["type"] = append(forallE=dict(binder, type=append(sort=4)))
    else:
        application = expressions[8]["app"].copy()
        if target == "constant":
            records.append({"il": 11, "succ": 6 if valid else 5})
            application["fn"] = append(const={"name": 1, "us": [11]})
        elif target == "conversion":
            application["arg"] = 8
        domain = append(app=application)
        if target != "constant":
            constructor = group["inductive"]["ctors"][0]
            body = append(forallE=dict(expressions[23]["forallE"], type=domain))
            for index in (24, 25):
                body = append(forallE=dict(expressions[index]["forallE"], body=body))
            constructor["type"] = body
        else:
            rule = group["inductive"]["recs"][0]["rules"][0]
            body = append(lam=dict(expressions[57]["lam"], type=domain))
            for index in (58, 59):
                body = append(lam=dict(expressions[index]["lam"], body=body))
            rule["rhs"] = body
    path = directory / f"{target}-{valid}.ndjson"
    path.write_text("".join(json.dumps(row) + "\n" for row in [*records, group]))
    check(path, valid)


with (directory / "Stem.ndjson").open("wb") as output:
    subprocess.run(["leanexport", "Combined", "--", "Stem", "Twigs"], stdout=output, check=True)
duplicate("Stem", "mutual")
duplicate("Mixer", "app")
duplicate("Mixer", "conversion")
for valid in (True, False):
    duplicate("Parcel", "sort", valid)
    duplicate("Mixer", "constant", valid)

source = directory / "Boundaries.lean"
families = ["DepIndex"]
many_count = 800
with source.open("w") as output:
    print("set_option maxHeartbeats 4000000", file=output)
    print("inductive DepIndex (α : Type) : α → (β : Type) → β → Type 1 where", file=output)
    print("  | mk (x : α) : DepIndex α x α x", file=output)
    for count in (127, 128, 256):
        names = " ".join(f"a{index}" for index in range(count))
        print(f"structure Wide{count} ({names} : Type) where\n  value : a0", file=output)
        print(f"structure Dependent{count} ({names} : Type) (z : a0) where\n  value : a{count - 1}", file=output)
        print(f"structure Deep{count} (a : Type) where\n  value : {'a → ' * count}a", file=output)
        families.extend([f"Wide{count}", f"Deep{count}", f"Dependent{count}"])
    print("inductive Many where", file=output)
    for index in range(many_count):
        print(f"  | tag{index}", file=output)
subprocess.run(["lean", "-R", directory, "-o", source.with_suffix(".olean"), source], check=True)
for name in [*families, "Many"]:
    path = directory / f"{name}.ndjson"
    with path.open("wb") as output:
        subprocess.run(["leanexport", "Boundaries", "--", name], stdout=output, check=True)
    check(path)

separate = directory / "separate-minors.ndjson"
with (directory / "Many.ndjson").open("rb") as stream, separate.open("wb") as output:
    prefix = []
    variables = {}
    leaves = {}
    template = []
    for line in stream:
        if line.startswith(b'{"inductive"'):
            record = json.loads(line)
            break
        if line.startswith((b'{"app"', b'{"forallE"')):
            prefix.append(json.loads(line))
        elif line.startswith((b'{"bvar"', b'{"const"')):
            node = json.loads(line)
            expression = node.pop("ie")
            leaves[expression] = node
            if "bvar" in node:
                variables[node["bvar"]] = expression
        elif len(template) < many_count + 1 and b'"lam":' in line:
            template.append(json.loads(line)["lam"])
        output.write(line)
    rec = record["inductive"]["recs"][0]
    apps = {node["ie"]: node["app"] for node in prefix if "app" in node}
    assert len(apps) == len(template) == rec["numMinors"] + 1
    next_id = rec["rules"][-1]["rhs"] + 1
    copies = {}
    for node in prefix:
        if "forallE" in node:
            binder = node["forallE"]
            for key in ("type", "body"):
                binder[key] = copies.get(binder[key], binder[key])
        copies[node["ie"]] = next_id
        node["ie"] = next_id
        next_id += 1
        output.write(json.dumps(node).encode() + b"\n")
    rec["type"] = copies[rec["type"]]
    output.write(json.dumps(record).encode() + b"\n")
check(separate)


def check_minors(fresh, fault):
    if fresh:
        name = f"fresh-{fault or 'minors'}"
    else:
        name = f"forged-{fault}" if fault else "alternating-minors"
    path = directory / f"{name}.ndjson"
    with separate.open("rb") as stream, path.open("wb") as output:
        for line in stream:
            if line.startswith(b'{"inductive"'):
                group = json.loads(line)
                break
            output.write(line)
        current = next_id

        def append(**node):
            nonlocal current
            output.write(json.dumps(dict(ie=current, **node)).encode() + b"\n")
            current += 1
            return current - 1

        alternate = {}
        if not fresh:
            alternate = {original: append(app=app) for original, app in apps.items()}
        rules = group["inductive"]["recs"][0]["rules"]
        assert len(rules) == many_count
        indices = range(many_count) if fresh else range(1, many_count, 2)
        for index in indices:
            body = variables[many_count - 1 - index]
            if fresh and fault == "last" and index == many_count - 1:
                body = variables[1]
            for offset, binder in enumerate(template):
                domain = alternate.get(binder["type"], binder["type"])
                forged = fault == "slot" and index == many_count - 1 and offset == 0
                if fresh and domain in apps:
                    app = apps[domain]
                    argument = apps[template[1]["type"]]["arg"] if forged else app["arg"]
                    function = append(**leaves[app["fn"]])
                    domain = append(app=dict(fn=function, arg=append(**leaves[argument])))
                elif forged:
                    domain = alternate[template[1]["type"]]
                body = append(lam=dict(binder, body=body, type=domain))
            rules[index]["rhs"] = body
        if not fresh and fault == "last":
            rules[-1]["rhs"] = rules[-2]["rhs"]
        output.write(json.dumps(group).encode() + b"\n")
    check(path, fault is None)


for fresh in (False, True):
    for fault in (None, "last", "slot"):
        check_minors(fresh, fault)
