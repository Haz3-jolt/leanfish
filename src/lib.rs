use std::collections::HashMap;
use std::io::BufRead;

mod context;
mod export;
mod kernel;
mod level;
#[cfg(test)]
mod quotient;
mod term;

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
    let mut decoder = export::Decoder::new(input);
    let mut arena = term::Arena::default();
    let mut declarations = HashMap::new();
    while let Some(record) = decoder.next_record(&mut arena)? {
        let (declaration, judgment) = match record {
            export::Record::Metadata
            | export::Record::Name(_)
            | export::Record::Expr(_)
            | export::Record::Level(_) => continue,
            export::Record::Theorem(decl) => (decl, kernel::Judgment::Theorem(cache)),
            export::Record::Definition(decl) => (decl, kernel::Judgment::Definition),
        };
        if declarations.contains_key(&declaration.name) {
            return Err(CheckError::Invalid("duplicate declaration name"));
        }
        kernel::check_declaration(
            &arena,
            &declaration,
            &declarations,
            judgment,
            decoder.allows_scoped_products(&declaration),
        )?;
        declarations.insert(declaration.name, declaration);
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
    for valid in [theorem, &definition] {
        check_export(valid.as_bytes()).unwrap();
        let input = io::BufReader::new(valid.as_bytes().chain(Failed));
        assert_eq!(
            check_export(input),
            Err(CheckError::Malformed("input read failure"))
        );
    }
}
