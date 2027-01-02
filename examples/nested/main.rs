mod classify;
#[path = "../recursive/main.rs"]
pub mod recursive;
mod rules;

pub use classify::NestedOccurrence;
use input::{Record, Tables, keys};
use leanfish::CheckError::{self, Invalid, Malformed, Unsupported};
use recursive::{check, input, syntax::field};
use std::io::Read;

type Result<T> = std::result::Result<T, CheckError>;

pub fn validate(input: impl Read) -> Result<NestedOccurrence> {
    const LIMIT: u64 = 1 << 20;
    let mut bytes = Vec::new();
    input
        .take(LIMIT + 1)
        .read_to_end(&mut bytes)
        .map_err(|_| Malformed("stdin"))?;
    if bytes.len() as u64 > LIMIT {
        return Err(Unsupported("probe size"));
    }
    let data = std::str::from_utf8(&bytes).map_err(|_| Malformed("stdin"))?;
    let mut tables = Tables::default();
    let mut prior = None;
    let mut evidence = None;
    for (number, line) in data.lines().enumerate() {
        let Record(record) = serde_json::from_str(line).map_err(|_| Malformed("export record"))?;
        if number == 0 {
            keys(&record, 1)?;
            if record["meta"]["format"]["version"] != "3.2.0" {
                return Err(Unsupported("export format"));
            }
        } else if evidence.is_some() {
            return Err(Unsupported("trailing records"));
        } else if let Some(group) = record.get("inductive") {
            keys(&record, 1)?;
            if let Some(container) = &prior {
                evidence = Some(classify::check_family(&tables, container, group)?);
            } else {
                prior = Some(classify::check_container(&tables, group)?);
            }
        } else if ["def", "thm", "axiom", "opaque", "quot"]
            .iter()
            .any(|tag| record.get(tag).is_some())
        {
            keys(&record, 1)?;
            return Err(Unsupported("declaration"));
        } else {
            tables.push(&record)?;
        }
    }
    evidence.ok_or(Unsupported("need prior container and nested family"))
}

#[cfg(not(test))]
fn main() -> std::process::ExitCode {
    use std::io::Write;
    let (message, code) = match validate(std::io::stdin().lock()) {
        Ok(occurrence) => (format!("prerequisite only: {occurrence:?}"), 0),
        Err(Unsupported(reason)) => (format!("unsupported: {reason}"), 2),
        Err(Invalid(reason)) => (format!("invalid: {reason}"), 1),
        Err(Malformed(reason)) => (format!("malformed: {reason}"), 1),
    };
    let _ = writeln!(std::io::stderr().lock(), "{message}");
    std::process::ExitCode::from(code)
}
