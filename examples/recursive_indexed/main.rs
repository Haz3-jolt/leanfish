mod check;
#[path = "../recursive/input.rs"]
pub mod input;
mod spine;
#[path = "../recursive/syntax.rs"]
pub mod syntax;

use check::ConstructorEvidence;
use input::{Record, Tables, keys};
use leanfish::CheckError::{self, Invalid, Malformed, Unsupported};
use std::io::Read;

type Result<T> = std::result::Result<T, CheckError>;

pub fn validate(input: impl Read) -> Result<Vec<ConstructorEvidence>> {
    const LIMIT: u64 = 1 << 20;
    let mut data = Vec::new();
    input
        .take(LIMIT + 1)
        .read_to_end(&mut data)
        .map_err(|_| Malformed("stdin"))?;
    if data.len() as u64 > LIMIT {
        return Err(Unsupported("probe size"));
    }
    let data = std::str::from_utf8(&data).map_err(|_| Malformed("stdin"))?;
    let mut tables = Tables::default();
    let mut lines = data.lines().peekable();
    let parse =
        |line: &str| serde_json::from_str::<Record>(line).map_err(|_| Malformed("export record"));
    let Record(header) = parse(lines.next().ok_or(Malformed("missing header"))?)?;
    keys(&header, 1)?;
    if header["meta"]["format"]["version"] != "3.2.0" {
        return Err(Unsupported("export format"));
    }
    while let Some(line) = lines.next() {
        let Record(record) = parse(line)?;
        if let Some(group) = record.get("inductive") {
            keys(&record, 1)?;
            if lines.peek().is_some() {
                return Err(Unsupported("additional records"));
            }
            return check::group(&tables, group);
        }
        tables.push(&record)?;
    }
    Err(Unsupported("no inductive group"))
}

#[cfg(not(test))]
fn main() -> std::process::ExitCode {
    let (kind, message, code) = match validate(std::io::stdin().lock()) {
        Ok(_) => ("prerequisite only", "indexed constructors", 0),
        Err(Malformed(reason)) => ("malformed", reason, 1),
        Err(Invalid(reason)) => ("invalid", reason, 1),
        Err(Unsupported(reason)) => ("unsupported", reason, 2),
    };
    eprintln!("{kind}: {message}");
    std::process::ExitCode::from(code)
}
