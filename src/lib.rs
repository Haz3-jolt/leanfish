use std::collections::HashMap;
use std::io::BufRead;

mod context;
mod export;
mod kernel;
mod level;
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
    while let Some(record) = decoder.next_record(&mut arena)? {
        let (declaration, judgment) = match record {
            export::Record::Metadata
            | export::Record::Name(_)
            | export::Record::Expr(_)
            | export::Record::Level(_) => continue,
            export::Record::Structure(group) => {
                group.publish(declarations)?;
                continue;
            }
            export::Record::Theorem(decl) => (decl, kernel::Judgment::Theorem(cache)),
            export::Record::Definition(decl) => (decl, kernel::Judgment::Definition),
            export::Record::Opaque(decl) => (decl, kernel::Judgment::Opaque),
        };
        let allows_scoped_products = decoder.allows_scoped_products(&declaration);
        let checked =
            judgment.check_entry(&arena, declaration, declarations, allows_scoped_products)?;
        declarations.insert(checked.name, checked);
    }
    if declarations.is_empty() {
        return Err(CheckError::Malformed("no checked declaration"));
    }
    Ok(())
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
    let opaque = theorem.replace(r#""thm":{"#, r#""opaque":{"isUnsafe":false,"#);
    let structure = include_str!("../tests/fixtures/nbox.ndjson");
    for valid in [theorem, &definition, &opaque, structure] {
        check_export(valid.as_bytes()).unwrap();
        let input = io::BufReader::new(valid.as_bytes().chain(Failed));
        assert_eq!(
            check_export(input),
            Err(CheckError::Malformed("input read failure"))
        );
    }
}
