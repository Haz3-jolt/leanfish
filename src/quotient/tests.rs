use super::Symbol::*;
use super::*;
use serde_json::Value;

const EXAMPLE: &str = include_str!("../../tests/fixtures/quotient.ndjson");

fn number(value: &Value) -> u32 {
    value.as_u64().unwrap().try_into().unwrap()
}

fn indices(value: &Value) -> Vec<u32> {
    value.as_array().unwrap().iter().map(number).collect()
}

#[derive(Default)]
struct Fixture {
    names: Vec<Option<Symbol>>,
    levels: Vec<Value>,
    terms: Vec<Value>,
    declarations: Vec<(Symbol, Declaration)>,
    theorem: Option<u32>,
}

impl Fixture {
    fn read(input: &str) -> Self {
        let mut fixture = Fixture::default();
        fixture.names.push(None);
        fixture.levels.push(Value::Null);
        for line in input.lines() {
            let row: Value = serde_json::from_str(line).unwrap();
            if row.get("in").is_some() {
                let name = &row["str"];
                let symbol = match name["str"].as_str() {
                    Some("Eq") if name["pre"] == 0 => Some(Equality),
                    Some("Quot") if name["pre"] == 0 => Some(Quot),
                    Some(part) => match (fixture.names[number(&name["pre"]) as usize], part) {
                        (Some(Equality), "refl") => Some(Refl),
                        (Some(Quot), "mk") => Some(Mk),
                        (Some(Quot), "ind") => Some(Ind),
                        (Some(Quot), "lift") => Some(Lift),
                        _ => None,
                    },
                    None => None,
                };
                fixture.names.push(symbol);
            } else if row.get("ie").is_some() {
                fixture.terms.push(row);
            } else if row.get("il").is_some() {
                fixture.levels.push(row);
            } else if let Some(group) = row.get("inductive") {
                fixture.add(&group["types"][0], Source::Unchecked);
                fixture.add(&group["ctors"][0], Source::Unchecked);
            } else if let Some(decl) = row.get("quot") {
                let kind = match decl["kind"].as_str().unwrap() {
                    "type" => Quot,
                    "ctor" => Mk,
                    "ind" => Ind,
                    "lift" => Lift,
                    other => panic!("unexpected kind {other}"),
                };
                fixture.add(decl, Source::Primitive(kind));
            } else if let Some(decl) = row.get("axiom").or(row.get("def")) {
                fixture.add(decl, Source::Ordinary);
            } else if let Some(decl) = row.get("thm") {
                fixture.theorem = Some(number(&decl["type"]));
            }
        }
        fixture
    }

    fn add(&mut self, decl: &Value, source: Source) {
        if let Some(name) = self.names[number(&decl["name"]) as usize] {
            let params = indices(&decl["levelParams"]);
            let ty = self.term(number(&decl["type"]));
            self.declarations
                .push((name, Declaration { source, params, ty }));
        }
    }

    fn level(&self, index: u32) -> Level {
        let level = &self.levels[index as usize];
        if index == 0 {
            Level::Zero
        } else if let Some(param) = level.get("param") {
            Level::Param(number(param))
        } else {
            let [one, param]: [u32; 2] = indices(&level["max"]).try_into().unwrap();
            assert_eq!(self.levels[one as usize]["succ"], 0);
            Level::MaxOne(number(&self.levels[param as usize]["param"]))
        }
    }

    fn term(&self, index: u32) -> Term {
        let expr = &self.terms[index as usize];
        let child = |value: &Value| self.term(number(value));
        if let Some(sort) = expr.get("sort") {
            Term::Sort(self.level(number(sort)))
        } else if let Some(var) = expr.get("bvar") {
            Term::Var(number(var))
        } else if let Some(constant) = expr.get("const") {
            let name = self.names[number(&constant["name"]) as usize].unwrap();
            let [level]: [u32; 1] = indices(&constant["us"]).try_into().unwrap();
            Term::Const(name, self.level(level))
        } else if let Some(binder) = expr.get("forallE") {
            pi(child(&binder["type"]), child(&binder["body"]))
        } else {
            let app = &expr["app"];
            apply(child(&app["fn"]), [child(&app["arg"])])
        }
    }

    fn supply_mock_equality(&mut self) {
        for (name, source) in [(Equality, Source::CheckedEq), (Refl, Source::CheckedRefl)] {
            self.declarations.push((
                name,
                Declaration {
                    source,
                    params: vec![1],
                    ty: signature(name, &[1]),
                },
            ));
        }
    }

    fn rule(&self, target: Symbol) -> Result<Rule, Failure> {
        check(target, |name| {
            self.declarations
                .iter()
                .find(|item| item.0 == name)
                .map(|item| &item.1)
        })
    }

    fn spine(&self, mut index: u32) -> (Symbol, Vec<u32>, Vec<u32>) {
        let mut args = Vec::new();
        while let Some(app) = self.terms[index as usize].get("app") {
            args.push(number(&app["arg"]));
            index = number(&app["fn"]);
        }
        args.reverse();
        let constant = &self.terms[index as usize]["const"];
        let head = self.names[number(&constant["name"]) as usize].unwrap();
        (head, indices(&constant["us"]), args)
    }

    fn check_equation(&self) {
        let mut index = self.theorem.unwrap();
        while let Some(binder) = self.terms[index as usize].get("forallE") {
            index = number(&binder["body"]);
        }
        let (equality, _, equation) = self.spine(index);
        assert_eq!(equality, Equality);
        let (head, levels, args) = self.spine(equation[1]);
        let major = *args.last().unwrap();
        let (ctor, inst, fields) = self.spine(major);
        let rhs = &self.terms[equation[2] as usize]["app"];
        let reduced = self.rule(head).unwrap().reduce(
            Spine {
                head,
                levels: &levels,
                args: &args,
            },
            |id| {
                assert_eq!(id, major);
                Some(Spine {
                    head: ctor,
                    levels: &inst,
                    args: &fields,
                })
            },
        );
        assert_eq!(
            reduced,
            Some((number(&rhs["fn"]), number(&rhs["arg"]), &[][..]))
        );
    }
}

#[test]
fn constructor_requires_primitive_provenance() {
    let forged = EXAMPLE.replace(r#""quot":{"kind":"ctor""#, r#""axiom":{"isUnsafe":false"#);
    for (input, authentic) in [(EXAMPLE, true), (forged.as_str(), false)] {
        let mut fixture = Fixture::read(input);
        assert_eq!(fixture.rule(Mk), Err(Failure::Unsupported));
        fixture.supply_mock_equality();
        assert_eq!(fixture.rule(Quot), Ok(Rule(Quot)));
        for target in [Mk, Ind, Lift] {
            assert_eq!(
                fixture.rule(target),
                if authentic {
                    Ok(Rule(target))
                } else {
                    Err(Failure::Forged)
                }
            );
        }
    }
}

#[test]
fn prerequisite_and_dependent_type_mutations() {
    for target in [Equality, Refl, Quot, Mk, Ind, Lift] {
        let mut fixture = Fixture::read(EXAMPLE);
        fixture.supply_mock_equality();
        let request = if target == Ind { Ind } else { Lift };
        let index = fixture
            .declarations
            .iter()
            .position(|item| item.0 == target)
            .unwrap();
        let source = fixture.declarations[index].1.source;
        for (wrong, reason) in [
            (Source::Unchecked, Failure::Unsupported),
            (Source::Ordinary, Failure::Forged),
        ] {
            fixture.declarations[index].1.source = wrong;
            assert_eq!(fixture.rule(request), Err(reason));
        }
        let decl = &mut fixture.declarations[index].1;
        decl.source = source;
        let mut result = &mut decl.ty;
        while let Term::Pi(_, body) = result {
            result = body;
        }
        *result = Term::Var(99);
        assert_eq!(fixture.rule(request), Err(Failure::WrongSignature));
        fixture.declarations.remove(index);
        assert_eq!(fixture.rule(request), Err(Failure::Unsupported));
    }
}

#[test]
fn universe_and_binder_positions_matter() {
    for (target, before, after) in [
        (Quot, r#""ie":2,"sort":3"#, r#""ie":2,"sort":1"#),
        (Mk, r#""name":2,"us":[1]"#, r#""name":2,"us":[0]"#),
        (
            Mk,
            r#""kind":"ctor","name":3,"levelParams":[1]"#,
            r#""kind":"ctor","name":3,"levelParams":[2]"#,
        ),
        (Mk, r#""fn":11,"arg":4"#, r#""fn":11,"arg":3"#),
        (Ind, r#""type":19,"body":0"#, r#""type":19,"body":1"#),
        (Ind, r#""fn":23,"arg":3"#, r#""fn":23,"arg":4"#),
        (Lift, r#""name":6,"us":[4]"#, r#""name":6,"us":[1]"#),
        (Lift, r#""fn":43,"arg":42"#, r#""fn":43,"arg":41"#),
        (Lift, r#""levelParams":[1,7]"#, r#""levelParams":[7,1]"#),
        (Lift, r#""levelParams":[1,7]"#, r#""levelParams":[1,1]"#),
    ] {
        let mut fixture = Fixture::read(&EXAMPLE.replace(before, after));
        fixture.supply_mock_equality();
        assert_eq!(fixture.rule(target), Err(Failure::WrongSignature));
    }
}

#[test]
fn only_reduce_matching_saturated_spines() {
    let mut fixture = Fixture::read(EXAMPLE);
    fixture.supply_mock_equality();
    for (head, levels, args) in [
        (Lift, &[0, 0][..], &[1, 2, 3, 4, 5, 6, 7][..]),
        (Ind, &[0][..], &[1, 2, 3, 4, 6, 7][..]),
    ] {
        let rule = fixture.rule(head).unwrap();
        let reduce = |args, ctor, inst, fields| {
            rule.reduce(Spine { head, levels, args }, |id| {
                assert_eq!(id, 6);
                Some(Spine {
                    head: ctor,
                    levels: inst,
                    args: fields,
                })
            })
        };
        assert_eq!(reduce(args, Mk, &[0], &[1, 2, 8]), Some((4, 8, &[7][..])));
        assert_eq!(reduce(&args[..args.len() - 2], Mk, &[0], &[1, 2, 8]), None);
        assert_eq!(reduce(args, Quot, &[0], &[1, 2, 8]), None);
        assert_eq!(reduce(args, Mk, &[1], &[1, 2, 8]), None);
        assert_eq!(reduce(args, Mk, &[0], &[1, 3, 8]), None);
        assert_eq!(reduce(args, Mk, &[0], &[1, 2, 8, 9]), None);
    }
}

#[test]
#[ignore = "requires the extracted cb9adefe archive in target/arena"]
fn frozen_quotient_signatures_and_equations() {
    let mut equations = 0;
    for (path, target) in [
        ("good/tutorial/123_quotMkType", Mk),
        ("good/tutorial/124_quotIndType", Ind),
        ("good/tutorial/125_quotLiftType", Lift),
        ("good/tutorial/126_quotSoundType", Quot),
        ("good/tutorial/127_quotLiftReduction", Lift),
        ("good/tutorial/128_quotIndReduction", Ind),
        ("bad/bad-prelude/forged-quot-mk-axiom-prereq", Ind),
        ("bad/bad-prelude/forged-quot-def-prereq", Mk),
    ] {
        let input = std::fs::read_to_string(format!("target/arena/{path}.ndjson")).unwrap();
        let mut fixture = Fixture::read(&input);
        assert_eq!(fixture.rule(target), Err(Failure::Unsupported));
        for (name, source) in [(Equality, Source::CheckedEq), (Refl, Source::CheckedRefl)] {
            let (_, decl) = fixture
                .declarations
                .iter_mut()
                .find(|item| item.0 == name)
                .unwrap();
            assert_eq!(decl.source, Source::Unchecked);
            decl.source = source;
        }
        if path.starts_with("bad/") {
            assert_eq!(fixture.rule(target), Err(Failure::Forged));
        } else {
            for primitive in [Quot, Mk, Lift, Ind] {
                assert_eq!(fixture.rule(primitive), Ok(Rule(primitive)));
            }
            if fixture.theorem.is_some() {
                fixture.check_equation();
                equations += 1;
            }
        }
    }
    assert_eq!(equations, 2);
}
