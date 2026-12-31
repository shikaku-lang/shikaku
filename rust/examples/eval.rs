//! # Running a Shikaku policy from Rust
//!
//! Suppose a service lets someone read a file for a limited time. The
//! service needs a clock, a rule for deciding when access ends, and a
//! way to enforce the answer. Which of those belongs in Shikaku?
//!
//! ## About
//!
//! The rule lives in a text file ending in `.shk`. The compiler turns
//! it into bytecode, a sequence of instructions in a `.shkc` file. A
//! virtual machine executes those instructions whenever the service
//! needs an answer. The same file works for many different requests.
//!
//! The program calling the virtual machine is the *host*. Here the host
//! is a command-line tool. You get to supply the clock reading yourself,
//! so you can try the last instant of a grant and the very next instant
//! without waiting for time to pass.
//!
//! Watch what goes into the file and what stays on the command line.
//! The file says which numbers to compare. You choose their values.
//!
//! ## Example
//!
//! Is a grant that starts at tick 10 and lasts 30 ticks still valid at tick 39?
//!
//! A predicate is a yes/no question. Compile [the question](../../examples/grant.shk)
//! once, then run it on a virtual machine (VM) with different inputs called
//! *facts*. Here the facts are a start tick, a lifetime, and a current tick.
//! From the repository root, with Elan and Rust installed, run these commands.
//!
//! ```sh
//! (
//!   cd lean
//!   lake build
//!   lake env lean --run Main.lean compile ../examples/grant.shk ../grant.shkc
//! )
//! cargo run -q --manifest-path rust/Cargo.toml --example eval -- grant.shkc --words 10,30,39 --budget 4
//! ```
//!
//! The [compiler](../../lean/Main.lean) writes a program containing three
//! loads and one interval test. The first load reads `words[0]`, the start.
//! The next two read the lifetime and the current tick. All three quantities
//! use the same tick unit. At tick 39 the age is 39 - 10 = 29, less than 30,
//! so the fourth instruction returns true and the host prints `allow`.
//!
//! Try changing just the last word to 40. Now the age equals the lifetime.
//! The interval includes the start and excludes the end, so expect `deny`.
//! Try `--words 10,30` and the VM cannot decide. Reduce the budget
//! to three as well and the budget error takes precedence over the missing
//! input. [The tutorial](../../docs/TUTORIAL.md) traces the operand stack.
//!
//! This example accepts public test data directly from the caller. A real
//! service must choose the policy and obtain facts from appropriate sources.
//! See [the status host](status.rs) for a fixed policy with typed inputs.
//! Here file access, argument parsing, and allocation stay in the host so the
//! [interpreter](../src/lib.rs) can also run without a filesystem or heap.

#![forbid(unsafe_code)]

use shikaku::{Facts, MAX_INSTRUCTIONS, MAX_PROGRAM_BYTES, Program};
use std::{env, error::Error, fs::File, io::Read, process::ExitCode};

const USAGE: &str = "usage: eval POLICY.shkc [--flags true,false] [--words 10,30,39] \
                     [--ids HEX,HEX] [--budget N]";

fn main() -> ExitCode {
    // The first argument after the executable is the compiled file. Keep
    // the path in its native OS representation. Only the option names and
    // their values need to become text.
    let mut args = env::args_os().skip(1);
    let Some(path) = args.next() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };

    // Help also succeeds without a decision. The exit codes printed here
    // describe invocations that actually request an evaluation.
    if (path == "--help" || path == "-h") && args.len() == 0 {
        println!("{USAGE}");
        println!("Each table starts at slot 0 and accepts up to 256 comma-separated values.");
        println!("Words are unsigned decimal integers. Each ID is 32 hexadecimal digits.");
        println!("Budget defaults to {MAX_INSTRUCTIONS} instructions.");
        println!("Exit status: 0 allow, 1 deny, 2 error.");
        return ExitCode::SUCCESS;
    }

    // An evaluation prints "allow" or "deny" on stdout and exits with
    // 0 or 1 respectively. A bad file or missing fact yields no decision.
    // Write the diagnostic on stderr and give scripts a separate exit code.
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

/// Translate positional tables into a single VM call. This scalar interface
/// accepts marker `01` programs with flags, words, and IDs. Marker `02`
/// programs with borrowed byte slices need [a separate interface](../src/bytes.rs).
fn evaluate(
    path: std::ffi::OsString,
    mut args: impl Iterator<Item = std::ffi::OsString>,
) -> Result<bool, Box<dyn Error>> {
    let mut flags = Vec::new();
    let mut words = Vec::new();
    let mut ids = Vec::new();
    let mut budget = None;

    // The three tables have independent numbering. For example, --flags
    // true,false and --words 99,100 give flag:0 = true and word:0 = 99.
    // An omitted table starts empty. The program determines whether its
    // absence matters by the slots it loads.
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

            // The caller limits the number of instructions the VM may run.
            // On a 32-bit host some u64 values exceed usize::MAX. Reject
            // any limit we cannot represent exactly.
            "--budget" if budget.is_none() => {
                budget = Some(usize::try_from(decimal(value).ok_or("invalid budget")?)?);
            }
            "--flags" | "--words" | "--ids" | "--budget" => {
                return Err(format!("repeated {name}").into());
            }
            _ => return Err(USAGE.into()),
        }
    }

    // A scalar file has a four-byte header. Even the longest instruction
    // (two bytes plus an eight-byte literal) fits in ten bytes. Read one
    // byte beyond 4 + 10 * MAX_INSTRUCTIONS so validation can distinguish
    // a legal program at the limit from a prefix of an oversized file.
    let mut bytes = Vec::new();
    File::open(path)?
        .take((MAX_PROGRAM_BYTES + 1) as u64)
        .read_to_end(&mut bytes)?;

    // Validation simulates the stack with representative values. Every
    // instruction has a fixed stack effect and execution has no branches,
    // so this gives the exact instruction count and required table lengths
    // without consulting the caller's inputs.
    let program = Program::validate(&bytes)?;

    // The vectors own the values. Facts borrows them for this call.
    // The VM checks the budget first, then all three lengths. Even a false
    // left operand of AND cannot hide a missing input on the right.
    let facts = Facts {
        flags: &flags,
        words: &words,
        ids: &ids,
    };
    Ok(program.evaluate(facts, budget.unwrap_or(MAX_INSTRUCTIONS))?)
}

/// Require one value in every position. Skipping an empty field in
/// `10,,39` would turn the current tick into the lifetime. Report the
/// error at slot 1 so the caller can fix the missing value.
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
    // Each of the 16 bytes needs two hexadecimal digits. Requiring ASCII
    // also ensures that every byte boundary below is a UTF-8 boundary.
    if text.len() != 32 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }

    // Preserve the order of the pairs. An identifier is an opaque byte
    // string, so its first byte stays first on either host byte order.
    let mut id = [0; 16];
    for (i, byte) in id.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(id)
}
