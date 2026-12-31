use super::structure::{CheckedGroup, Group, Node, Signature};
use super::*;
use crate::context::{BinderType::Sort, apply};
use crate::level::Scope;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct FamilyFlags {
    is_unsafe: bool,
    is_rec: bool,
    is_impredicative: bool,
    is_k: bool,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct CtorFlags {
    is_unsafe: bool,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct RecFlags {
    is_unsafe: bool,
    k: bool,
}

#[derive(Deserialize)]
struct Flags {
    types: [FamilyFlags; 1],
    ctors: [CtorFlags; 1],
    recs: [RecFlags; 1],
}

#[derive(Deserialize)]
struct MetadataFlags {
    inductive: Flags,
}

fn project(arena: &Arena, id: ExprId) -> Option<Node<NameId, ExprId>> {
    let param = |level| match arena.levels.get(level)? {
        Level::Param(name) => Some(name),
        _ => None,
    };
    Some(match *arena.get(id) {
        Expr::Sort(level) => match arena.levels.get(level)? {
            Level::Param(name) => Node::Sort(name),
            Level::Succ(LevelId::ZERO) => Node::Type(None),
            Level::Succ(base) => Node::Type(Some(param(base)?)),
            _ => return None,
        },
        Expr::Const { name, ref levels } => Node::Const(
            name,
            match &**levels {
                [] => None,
                [level] => Some(param(*level)?),
                _ => return None,
            },
        ),
        Expr::BVar(index) => Node::Var(index),
        Expr::Pi { domain, body } => Node::Pi(domain, body),
        Expr::Lam { domain, body } => Node::Lam(domain, body),
        Expr::App { function, argument } => Node::App(function, argument),
    })
}

fn checked(
    decoder: &Decoder<impl BufRead>,
    arena: &Arena,
) -> Result<CheckedGroup<NameId, ExprId>, CheckError> {
    let Line::Inductive {
        inductive: Object(group),
    } = serde_json::from_str(&decoder.line).unwrap()
    else {
        unreachable!()
    };
    group.check_structure(decoder, arena)?;
    let ([Object(owner)], [Object(ctor)], [Object(rec)]) =
        (&*group.types, &*group.ctors, &*group.recs)
    else {
        return Err(Unsupported("group size"));
    };
    let [Object(rule)] = &*rec.rules else {
        return Err(Unsupported("rule count"));
    };
    let signature = |decl: &DeclRefs| -> Result<_, CheckError> {
        Ok(Signature {
            name: decoder.name(decl.name)?,
            params: decl
                .level_params
                .iter()
                .map(|&id| decoder.name(id))
                .collect::<Result<_, _>>()?,
            ty: arena.resolve(decl.r#type)?,
        })
    };
    let flags = serde_json::from_str::<MetadataFlags>(&decoder.line)
        .map_err(|_| Malformed("invalid structure flags"))?
        .inductive;
    let mode = &flags.types[0];
    Group {
        family: signature(&owner.decl)?,
        constructor: signature(&ctor.decl)?,
        recursor: signature(&rec.decl)?,
        rhs: arena.resolve(rule.rhs)?,
        num_params: owner.num_params,
        num_indices: owner.num_indices,
        num_fields: ctor.num_fields,
        safe: !mode.is_unsafe && !flags.ctors[0].is_unsafe && !flags.recs[0].is_unsafe,
        recursive: mode.is_rec,
        ordinary: !mode.is_impredicative && !mode.is_k && !flags.recs[0].k,
        large_elim: owner.has_large_elim,
    }
    .check(|id| project(arena, id))
}

fn probe(input: &str, arena: &mut Arena) -> Result<CheckedGroup<NameId, ExprId>, CheckError> {
    let mut decoder = Decoder::new(input.as_bytes());
    loop {
        match decoder.next_record(arena) {
            Err(Unsupported("inductive semantics")) if decoder.input.is_empty() => {
                return checked(&decoder, arena);
            }
            Err(Unsupported("inductive semantics")) => {
                assert!(matches!(checked(&decoder, arena), Err(Unsupported(_))))
            }
            Err(error) => return Err(error),
            Ok(None) => return Err(Malformed("missing structure")),
            Ok(Some(_)) => (),
        }
    }
}

const BOX: &str = include_str!("../../tests/fixtures/nbox.ndjson");

fn prefix(reader: impl BufRead) -> (usize, usize, Option<CheckError>) {
    let mut decoder = Decoder::new(reader);
    let mut arena = Arena::default();
    let mut declarations = HashMap::<_, Signature<_, _>>::new();
    let mut records = 0;
    let stop = loop {
        match decoder.next_record(&mut arena) {
            Err(Unsupported("inductive semantics")) => {
                let result =
                    checked(&decoder, &arena).and_then(|group| group.publish(&mut declarations));
                if let Err(error) = result {
                    break Some(error);
                }
            }
            Err(error) => break Some(error),
            Ok(Some(Record::Theorem(_))) => break Some(Unsupported("end of structure-only probe")),
            Ok(Some(_)) => (),
            Ok(None) => break None,
        }
        records += 1;
    };
    (records, declarations.len(), stop)
}

#[test]
fn verified_prefix_is_not_a_verdict() {
    assert_eq!(prefix(BOX.as_bytes()), (41, 3, None));
    let repeated = format!("{BOX}{}\n", BOX.lines().last().unwrap());
    assert_eq!(
        prefix(repeated.as_bytes()),
        (41, 3, Some(CheckError::Invalid("duplicate declaration")))
    );
    if let Some(path) = std::env::var_os("STRUCTURE_INPUT") {
        let file = std::fs::File::open(path).unwrap();
        let (records, declarations, stop) = prefix(std::io::BufReader::new(file));
        let first_stop = stop.map(|error| (records + 1, error));
        println!(
            "structure-only probe: completed records={records}, verified declarations={declarations}, first stop={first_stop:?}"
        );
    }
}

#[test]
fn resolved_structure_and_use() {
    probe(BOX, &mut Arena::default()).unwrap();
    let mut arena = Arena::default();
    let magma = include_str!("../../tests/fixtures/magma.ndjson");
    let checked = probe(magma, &mut arena).unwrap();
    let mut declarations = HashMap::<_, Signature<_, _>>::new();
    checked.publish(&mut declarations).unwrap();
    let rec = &declarations[&NameId(21)];
    let ctor = &declarations[&NameId(19)];
    let mut caller = Scope::new(&arena.levels, &[]).unwrap();
    let sort = arena.levels.resolve(3).unwrap();
    let one = caller.sort_type(LevelId::ZERO).unwrap();
    let family = &declarations[&NameId(17)];
    let Expr::Pi { domain, body } = *arena.get(family.ty) else {
        panic!()
    };
    let (&Expr::Sort(input), &Expr::Sort(output)) = (arena.get(domain), arena.get(body)) else {
        panic!()
    };
    let mut function = caller
        .with_arguments(&family.params, &[LevelId::ZERO], |scope| {
            Ok([Sort(scope.sort(output)?), Sort(scope.sort(input)?)])
        })
        .unwrap();
    let too_large = caller
        .with_arguments(&family.params, &[LevelId::ZERO], |scope| {
            scope.sort_type(input)
        })
        .unwrap();
    assert_eq!(apply(&mut function, &[Sort(too_large)], None), None);
    assert_eq!(apply(&mut function, &[Sort(one)], None), Some(1));
    assert_eq!(function[0], Sort(one));
    for member in [ctor, rec] {
        let Expr::Pi { domain, .. } = *arena.get(member.ty) else {
            panic!()
        };
        assert_eq!(*arena.get(domain), Expr::Sort(sort));
        let args = vec![LevelId::ZERO; member.params.len()];
        assert_eq!(
            caller.with_arguments(&member.params, &args, |scope| scope.sort(sort)),
            Ok(one)
        );
        assert!(
            caller
                .with_arguments(&member.params, &[], |scope| scope.sort(sort))
                .is_err()
        );
        assert!(caller.sort(sort).is_err());
    }
}

#[test]
fn bad_references_and_semantics() {
    for (from, to) in [
        (r#""rhs":27"#, r#""rhs":28"#),
        (r#""ctor":3"#, r#""ctor":1"#),
        (r#""induct":1"#, r#""induct":3"#),
        (r#""nfields":1"#, r#""nfields":0"#),
        (r#""name":3,"us":[]"#, r#""name":4,"us":[]"#),
        (r#""arg":2,"fn":4"#, r#""arg":4,"fn":2"#),
        (r#""isUnsafe":false"#, r#""isUnsafe":true"#),
        (r#""isUnsafe":false"#, r#""isUnsafe":true,"isUnsafe":false"#),
        (r#""rhs":27"#, r#""rhs":26"#),
    ] {
        let input = BOX.replacen(from, to, 1);
        assert_ne!(input, BOX);
        assert!(probe(&input, &mut Arena::default()).is_err(), "{from}");
    }
}

#[test]
fn concealed_negative_occurrence() {
    let (prefix, group) = BOX.split_once(r#"{"inductive""#).unwrap();
    let mut input = prefix.to_owned();
    for (id, domain, body) in [(28, 8, 5), (29, 28, 5), (30, 0, 29)] {
        input.push_str(&serde_json::json!({"ie":id,"forallE":{"binderInfo":"default","name":4,"type":domain,"body":body}}).to_string());
        input.push('\n');
    }
    input.push_str(r#"{"inductive""#);
    input.push_str(&group.replacen(r#""type":7"#, r#""type":30"#, 1));
    assert!(matches!(
        probe(&input, &mut Arena::default()),
        Err(Unsupported("structure formation or field"))
    ));
}
