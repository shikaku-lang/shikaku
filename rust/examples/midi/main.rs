//! Does Rust start a note when the sender releases a key?
//!
//! Run `cargo run --release --features verify --example midi` from rust/.
//! Add `--broken` to try a receiver that ignores velocity.
//! See [the guide](../../../docs/BINARY.md#does-this-message-start-a-note)
//! to compile the rule or test an existing decoder with `assert_agrees!`.

#![forbid(unsafe_code)]

use std::{env, fs::File, io::Read, process::ExitCode};

const RULE: shikaku::Agreement<3> = shikaku::agreement!("examples/midi.shk");

// The checker supplies complete messages with seven-bit data bytes.
// Only a Note On status and a positive velocity start a note.
fn starts_note([status, _, velocity]: [u8; 3]) -> bool {
    status >> 4 == 9 && velocity != 0
}

// Negative control. The status byte alone cannot distinguish a strike
// from a release encoded with a velocity of zero.
fn ignores_velocity([status, _, _]: [u8; 3]) -> bool {
    status >> 4 == 9
}

// CI also compiles the predicate independently. A different decision
// can have exactly the same layout. Compare the entire program, reading
// one extra byte to detect a file with trailing data.
fn check_program(reader: impl Read) -> Result<(), String> {
    let limit = u64::try_from(RULE.bytecode().len())
        .ok()
        .and_then(|n| n.checked_add(1))
        .ok_or("program too large")?;
    let mut bytes = Vec::new();
    reader
        .take(limit)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes != RULE.bytecode() {
        return Err("expected the compiled examples/midi.shk program".into());
    }
    Ok(())
}

fn run() -> Result<u32, String> {
    let mut args = env::args_os().skip(1).peekable();
    if let Some(path) = args.next_if(|path| path != "--broken") {
        check_program(File::open(path).map_err(|e| e.to_string())?)?;
    }
    let decoder: fn([u8; 3]) -> bool = match (args.next(), args.next()) {
        (None, None) => starts_note,
        (Some(arg), None) if arg == "--broken" => ignores_velocity,
        _ => return Err("usage: midi [midi.shkc] [--broken]".into()),
    };
    RULE.check(decoder).map_err(|e| e.to_string())
}

fn main() -> ExitCode {
    match run() {
        Ok(count) => {
            println!("verified {count} MIDI Note On messages");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use shikaku::{
        Facts,
        patterns::{Error, Program},
    };

    #[test]
    fn recognition_is_distinct_from_release() {
        let p = Program::validate(RULE.bytecode()).unwrap();
        let needs = p.requirements();
        let decide = |message: [u8; 3]| {
            p.evaluate(
                Facts::default(),
                &[&message],
                p.instruction_count(),
                needs.pairs,
                needs.reads,
            )
        };
        assert_eq!(decide([0x90, 60, 64]), Ok(true));
        assert_eq!(decide([0x90, 60, 0]), Ok(false));
        for other in [[0x80, 60, 0], [0x90, 188, 0], [0x90, 60, 128]] {
            assert_eq!(decide(other), Err(Error::RecognitionFailed));
        }
    }

    #[test]
    fn verify_starts_note() {
        shikaku::assert_agrees!("examples/midi.shk", starts_note);
    }

    #[test]
    fn catch_a_release_on_every_key_and_channel() {
        let report = RULE.check(ignores_velocity).unwrap_err().to_string();
        assert!(report.contains("[0x90, 0x00, 0x00]"));
        assert!(report.contains("expected: false\n    observed: true"));
        assert!(report.ends_with("2048 of 262144 inputs disagree"));
    }

    #[test]
    #[should_panic(expected = "message  = [0x90, 0x3C, 0x00]")]
    fn catch_a_receiver_that_retriggers_only_middle_c() {
        shikaku::assert_agrees!("examples/midi.shk", |message| {
            starts_note(message) || message == [0x90, 60, 0]
        });
    }

    #[test]
    fn report_the_actual_packet_even_for_one_bad_decision() {
        // This packet has three distinct field values. A diagnostic
        // with a fixed note or swapped data bytes must fail the test.
        let report = RULE
            .check(|message| starts_note(message) && message != [0x9f, 59, 127])
            .unwrap_err()
            .to_string();
        assert!(report.contains("[0x9F, 0x3B, 0x7F]"));
        assert!(report.contains("channel  = 15\n    note     = 59\n    velocity = 127"));
        assert!(report.contains("expected: true\n    observed: false"));
        assert!(report.ends_with("1 of 262144 inputs disagree"));
    }

    #[test]
    fn refuse_another_program_before_calling_rust() {
        // Redirect the velocity comparison to the note. The file is
        // still well typed, but the harness reviewed a different rule.
        let mut changed = RULE.bytecode().to_vec();
        let body = changed.last_chunk_mut::<8>().unwrap();
        body[1] = 254;
        Program::validate(&changed).unwrap();
        assert!(check_program(changed.as_slice()).is_err());
        let mut extra = RULE.bytecode().to_vec();
        extra.push(0);
        assert!(check_program(extra.as_slice()).is_err());
    }
}
