use std::collections::HashMap;
use std::io::BufRead;

mod context;
mod export;
mod indexed;
mod kernel;
mod level;
#[cfg_attr(not(any(test, kani)), allow(dead_code))]
mod nat_eligibility;
mod natural;
#[cfg(test)]
mod quotient;
mod term;

#[cfg(test)]
mod structures;

type Declarations = HashMap<term::NameId, term::Signature>;

#[derive(Debug, PartialEq, Eq)]
pub enum CheckError {
    Malformed(&'static str),
    Invalid(&'static str),
    Unsupported(&'static str),
}

pub fn check_export<R: BufRead>(input: R) -> Result<(), CheckError> {
    check_stream(input, &mut kernel::PrefixCache::default())
}

fn check_stream<R: BufRead>(input: R, cache: &mut kernel::PrefixCache) -> Result<(), CheckError> {
    check_records(
        &mut export::Decoder::new(input),
        cache,
        &mut Declarations::new(),
    )
}

fn check_records<R: BufRead>(
    decoder: &mut export::Decoder<R>,
    cache: &mut kernel::PrefixCache,
    declarations: &mut Declarations,
) -> Result<(), CheckError> {
    let mut arena = term::Arena::default();
    while let Some(record) = decoder.next_record(&mut arena, declarations)? {
        let (declaration, judgment) = match record {
            export::Record::Metadata
            | export::Record::Name(_)
            | export::Record::Expr(_)
            | export::Record::Level(_) => continue,
            export::Record::Structure(group) => {
                let natural = group.natural(decoder, &arena);
                group.publish(declarations)?;
                if natural.is_some() {
                    arena.nat = natural;
                }
                #[cfg(test)]
                {
                    decoder.published_groups += 1;
                }
                continue;
            }
            export::Record::Theorem(decl) => (decl, kernel::Judgment::Theorem(cache)),
            export::Record::Definition(decl) => (decl, kernel::Judgment::Definition),
        };
        if declarations.contains_key(&declaration.name) {
            return Err(CheckError::Invalid("duplicate declaration name"));
        }
        let body = matches!(judgment, kernel::Judgment::Definition).then_some(declaration.value);
        kernel::check_declaration(
            &arena,
            &declaration,
            declarations,
            judgment,
            decoder.allows_scoped_products(&declaration),
        )?;
        declarations.insert(
            declaration.name,
            term::Signature {
                name: declaration.name,
                params: declaration.params,
                ty: declaration.ty,
                inductive: None,
                body,
                recursor: None,
            },
        );
        if body.is_some() {
            arena.native.publish(declaration.name, |parent, child| {
                decoder.child(parent, child)
            });
        }
    }
    arena.check_pending()?;
    if declarations.is_empty() {
        return Err(CheckError::Malformed("no checked declaration"));
    }
    Ok(())
}

#[test]
fn only_successful_definitions_publish_bodies() {
    let identity = include_str!("../tests/fixtures/identity.ndjson");
    let definition = identity.replace(r#""thm":{"#, r#""def":{"safety":"safe","hints":"opaque","#);
    let wrong = definition.replace(r#""value":6"#, r#""value":5"#);
    for input in [identity, &definition, &wrong] {
        let mut declarations = Declarations::new();
        let result = check_records(
            &mut export::Decoder::new(input.as_bytes()),
            &mut kernel::PrefixCache::default(),
            &mut declarations,
        );
        if input == wrong {
            assert!(matches!(result, Err(CheckError::Invalid(_))));
            assert!(declarations.is_empty());
        } else {
            result.unwrap();
            let body = declarations[&term::NameId(1)].body;
            assert_eq!(
                body.map(term::ExprId::index),
                (input == definition).then_some(6)
            );
        }
    }
}

#[test]
fn indexed_registration_is_atomic() {
    let fixture = include_str!("../tests/fixtures/indexed.ndjson");
    let (prefix, rest) = fixture.split_once(r#"{"inductive""#).unwrap();
    let group = format!("{{\"inductive\"{}", rest.lines().next().unwrap());
    let mut declarations = Declarations::new();
    let mut cache = kernel::PrefixCache::default();
    let forged = group.replace(r#""rhs":41"#, r#""rhs":37"#);
    assert!(matches!(
        check_records(
            &mut export::Decoder::new(format!("{prefix}{forged}").as_bytes()),
            &mut cache,
            &mut declarations
        ),
        Err(CheckError::Invalid(_))
    ));
    assert!(declarations.is_empty());
    let prior = r#"{"ie":42,"forallE":{"type":0,"body":0,"name":0,"binderInfo":"default"}}
{"ie":43,"lam":{"type":0,"body":1,"name":0,"binderInfo":"default"}}
{"def":{"all":[10],"name":10,"type":42,"value":43,"levelParams":[2],"hints":"opaque","safety":"safe"}}
"#;
    assert_eq!(
        check_records(
            &mut export::Decoder::new(format!("{prefix}{prior}{group}").as_bytes()),
            &mut cache,
            &mut declarations
        ),
        Err(CheckError::Invalid("duplicate declaration name"))
    );
    assert_eq!(declarations.len(), 1);
    assert!(declarations[&term::NameId(10)].recursor.is_none());
}

#[test]
fn prefix_cache_cross_export_isolation() {
    let valid = include_str!("../tests/fixtures/identity.ndjson");
    let invalid = valid.replace(r#""bvar":0"#, r#""bvar":1"#);
    check_export(valid.as_bytes()).unwrap();
    assert_eq!(
        check_export(invalid.as_bytes()),
        Err(CheckError::Invalid("unbound proposition variable"))
    );
    check_export(valid.as_bytes()).unwrap();
}

#[test]
fn read_error_after_valid() {
    use std::io::{self, Read};
    struct Failed;
    impl Read for Failed {
        fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::other("injected failure"))
        }
    }
    let theorem = include_str!("../tests/fixtures/identity.ndjson");
    let definition = theorem.replace(r#""thm":{"#, r#""def":{"safety":"safe","hints":"opaque","#);
    let indexed = include_str!("../tests/fixtures/indexed.ndjson")
        .split_once(r#"{"in":15,"#)
        .unwrap()
        .0;
    let structure = include_str!("../tests/fixtures/nbox.ndjson");
    for valid in [theorem, &definition, structure, indexed] {
        check_export(valid.as_bytes()).unwrap();
        let input = io::BufReader::new(valid.as_bytes().chain(Failed));
        assert_eq!(
            check_export(input),
            Err(CheckError::Malformed("input read failure"))
        );
    }
}
