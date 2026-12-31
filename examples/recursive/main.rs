mod check;
#[path = "../../src/export/inductive/equation.rs"]
pub(crate) mod equation;
#[path = "../../src/export/recursive/field.rs"]
mod field;
pub(crate) mod input;
#[path = "../../src/export/recursive/schema.rs"]
pub(crate) mod schema;

use input::{Record, Tables, keys};
use leanfish::CheckError::{self, Invalid, Malformed, Unsupported};
use std::collections::HashSet;
use std::io::Read;

type Result<T> = std::result::Result<T, CheckError>;
type Name = usize;
type Universe = usize;

pub fn validate(input: impl Read) -> Result<(usize, usize)> {
    const LIMIT: u64 = 1 << 20;
    let mut data = String::new();
    input
        .take(LIMIT + 1)
        .read_to_string(&mut data)
        .map_err(|_| Malformed("stdin"))?;
    if data.len() as u64 > LIMIT {
        return Err(Unsupported("probe size"));
    }
    let mut tables = Tables::default();
    let mut seen = HashSet::new();
    let mut latest = None;
    let mut counts = (0, 0);
    for (number, line) in data.lines().enumerate() {
        let Record(record) = serde_json::from_str(line).map_err(|_| Malformed("export record"))?;
        if number == 0 {
            keys(&record, 1)?;
            let meta = &record["meta"];
            keys(meta, 3)?;
            keys(&meta["format"], 1)?;
            for (section, field) in [("lean", "githash"), ("exporter", "name")] {
                keys(&meta[section], 2)?;
                if !meta[section][field].is_string() || !meta[section]["version"].is_string() {
                    return Err(Malformed("metadata"));
                }
            }
            if meta["format"]["version"] != "3.2.0" {
                return Err(Unsupported("export format"));
            }
        } else if let Some(group) = record.get("inductive") {
            keys(&record, 1)?;
            let family = check::group(&tables, group)?;
            if family.names().any(|id| seen.contains(&id)) {
                return Err(Invalid("repeated group name"));
            }
            seen.extend(family.names());
            latest = Some(family);
            counts.0 += 1;
        } else if let Some(def) = record.get("def") {
            keys(&record, 1)?;
            let name = latest
                .as_ref()
                .ok_or(Unsupported("definition before group"))?
                .fold(&tables, def)?;
            if !seen.insert(name) {
                return Err(Invalid("repeated fold name"));
            }
            counts.1 += 1;
        } else {
            tables.push(&record)?;
        }
    }
    latest.ok_or(Unsupported("no recursive group"))?;
    Ok(counts)
}

#[cfg(not(test))]
fn main() -> std::process::ExitCode {
    use std::io::Write;
    let (reason, code) = match validate(std::io::stdin().lock()) {
        Ok((groups, folds)) => (
            format!("prerequisite only: {groups} groups, {folds} folds"),
            0,
        ),
        Err(Malformed(reason)) => (format!("malformed: {reason}"), 1),
        Err(Invalid(reason)) => (format!("invalid: {reason}"), 1),
        Err(Unsupported(reason)) => (format!("unsupported: {reason}"), 2),
    };
    let _ = writeln!(std::io::stderr().lock(), "{reason}");
    std::process::ExitCode::from(code)
}
