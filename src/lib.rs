use std::collections::HashMap;
use std::io::BufRead;

mod context;
mod export;
mod kernel;
mod level;
mod term;

#[derive(Debug, PartialEq, Eq)]
pub enum CheckError {
    Malformed(&'static str),
    Invalid(&'static str),
    Unsupported(&'static str),
}

pub fn check_export<R: BufRead>(input: R) -> Result<(), CheckError> {
    let mut decoder = export::Decoder::new(input);
    let mut arena = term::Arena::default();
    let mut declarations = HashMap::new();
    while let Some(record) = decoder.next_record(&mut arena)? {
        match record {
            export::Record::Metadata
            | export::Record::Name(_)
            | export::Record::Expr(_)
            | export::Record::Level(_) => {}
            export::Record::Theorem(theorem) => {
                if declarations.contains_key(&theorem.name) {
                    return Err(CheckError::Invalid("duplicate theorem name"));
                }
                kernel::check_theorem(&arena, &theorem, &declarations)?;
                declarations.insert(theorem.name, theorem);
            }
        }
    }
    if declarations.is_empty() {
        return Err(CheckError::Malformed("no theorem"));
    }
    Ok(())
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
    let valid = &include_bytes!("../tests/fixtures/identity.ndjson")[..];
    let input = io::BufReader::new(valid.chain(Failed));
    assert!(matches!(check_export(input), Err(CheckError::Malformed(_))));
}
