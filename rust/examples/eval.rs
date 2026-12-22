//! Evaluate a compiled predicate with public facts supplied on the command line.
//! The caller chooses the policy and the meaning of each table slot.
//!
//! Try [the four-instruction grant](../../docs/TUTORIAL.md) first. Unlike
//! [the status host](status.rs), this example has no policy-specific fields.
//! Keep parsing, allocation, diagnostics, and exit codes here so the same
//! interpreter can run on a host without a filesystem or an allocator.

#![forbid(unsafe_code)]

use shikaku::{Facts, MAX_INSTRUCTIONS, Program};
use std::{env, error::Error, fs::File, io::Read, process::ExitCode};

const USAGE: &str = "usage: eval POLICY.shkc [--flags true,false] [--words 10,30,39] \
                     [--ids HEX,HEX] [--budget N]";

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let Some(path) = args.next() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    if (path == "--help" || path == "-h") && args.len() == 0 {
        println!("{USAGE}");
        println!("Each table starts at slot 0 and accepts up to 256 comma-separated values.");
        println!("Words are unsigned decimal integers. Each ID is 32 hexadecimal digits.");
        println!("Budget defaults to {MAX_INSTRUCTIONS} instructions.");
        println!("Exit status: 0 allow, 1 deny, 2 error.");
        return ExitCode::SUCCESS;
    }

    // A denial answers the policy question. A bad file or missing fact
    // means we could not ask it. Preserve that distinction for scripts.
    match evaluate(path, args) {
        Ok(true) => {
            println!("allow");
            ExitCode::SUCCESS
        }
        Ok(false) => {
            println!("deny");
            ExitCode::FAILURE
        }
        Err(error) => {
            eprintln!("eval: {error}");
            ExitCode::from(2)
        }
    }
}

fn evaluate(
    path: std::ffi::OsString,
    mut args: impl Iterator<Item = std::ffi::OsString>,
) -> Result<bool, Box<dyn Error>> {
    let mut flags = Vec::new();
    let mut words = Vec::new();
    let mut ids = Vec::new();
    let mut budget = None;

    // Each option owns the complete table, starting at slot zero.
    while let Some(option) = args.next() {
        let name = option.to_str().ok_or("expected a UTF-8 option name")?;
        let input = args.next().ok_or(USAGE)?;
        let value = input.to_str().ok_or("expected a UTF-8 option value")?;

        // A present table always contains at least one value. Reject duplicate
        // options so a later list cannot silently reassign the earlier slots.
        match name {
            "--flags" if flags.is_empty() => flags = table(name, value, |s| s.parse().ok())?,
            "--words" if words.is_empty() => words = table(name, value, decimal)?,
            "--ids" if ids.is_empty() => ids = table(name, value, identifier)?,
            "--budget" if budget.is_none() => {
                budget = Some(usize::try_from(decimal(value).ok_or("invalid budget")?)?);
            }
            "--flags" | "--words" | "--ids" | "--budget" => {
                return Err(format!("repeated {name}").into());
            }
            _ => return Err(USAGE.into()),
        }
    }

    // The four-byte header precedes two bytes per instruction. Read one
    // extra byte so an oversized file cannot pass as a valid prefix.
    let mut bytes = Vec::new();
    File::open(path)?
        .take((4 + 2 * MAX_INSTRUCTIONS + 1) as u64)
        .read_to_end(&mut bytes)?;
    let program = Program::validate(&bytes)?;

    // The vectors outlive this call. The VM can borrow their contents
    // directly and report any absent slot by returning MissingInput.
    let facts = Facts {
        flags: &flags,
        words: &words,
        ids: &ids,
    };
    Ok(program.evaluate(facts, budget.unwrap_or(MAX_INSTRUCTIONS))?)
}

fn table<T>(name: &str, value: &str, parse: impl Fn(&str) -> Option<T>) -> Result<Vec<T>, String> {
    // Indices 0 through 255 fit in the operand byte. Check the index
    // before parsing so a table can contain all 256 addressable slots.
    let mut result = Vec::new();
    for (index, item) in value.split(',').enumerate() {
        if index > usize::from(u8::MAX) {
            return Err(format!("{name} allows at most 256 values"));
        }
        result.push(parse(item).ok_or_else(|| format!("invalid {name} value at slot {index}"))?);
    }
    Ok(result)
}

fn decimal(text: &str) -> Option<u64> {
    // 2^64 - 1 has 20 decimal digits. The length bound keeps long runs
    // of leading zeros out. Parsing still checks the exact upper bound.
    if text.len() > 20 || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

fn identifier(text: &str) -> Option<[u8; 16]> {
    // Every pair of ASCII digits encodes one byte in input order.
    if text.len() != 32 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let mut id = [0; 16];
    for (i, byte) in id.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(id)
}
