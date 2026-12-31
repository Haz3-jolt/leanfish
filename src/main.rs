use leanfish::{CheckError, check_export};
use std::io::{self, Write};
use std::process::ExitCode;

fn main() -> ExitCode {
    let (category, reason, status) = match check_export(io::stdin().lock()) {
        Ok(()) => return ExitCode::SUCCESS,
        Err(CheckError::Malformed(reason)) => ("malformed", reason, 1),
        Err(CheckError::Invalid(reason)) => ("invalid", reason, 1),
        Err(CheckError::Unsupported(reason)) => ("unsupported", reason, 2),
    };
    let _ = writeln!(io::stderr().lock(), "{category}: {reason}");
    ExitCode::from(status)
}
