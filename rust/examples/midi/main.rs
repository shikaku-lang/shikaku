//! Does Rust start a note when the sender releases a key?
//!
//! Run `cargo run --release --example midi -- ../midi.shkc` from rust/
//! after [compiling the rule](../../../docs/BINARY.md#does-this-message-start-a-note).
//! Add `--broken` to try a receiver that ignores velocity.
//! To check your own code, pass its decision to [check::verify].

#![forbid(unsafe_code)]

mod check;

use std::{env, fs::File, io::Read, process::ExitCode};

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

fn run() -> Result<u32, String> {
    let mut args = env::args_os().skip(1);
    let usage = "usage: midi <midi.shkc> [--broken]";
    let path = args.next().ok_or(usage)?;
    let decoder: fn([u8; 3]) -> bool = match (args.next(), args.next()) {
        (None, None) => starts_note,
        (Some(arg), None) if arg == "--broken" => ignores_velocity,
        _ => return Err(usage.into()),
    };

    // Read one extra byte to reject a valid prefix with trailing data.
    let limit = u64::try_from(check::SPEC.len() + 1).expect("small fixed program");
    let mut bytes = Vec::new();
    File::open(path)
        .and_then(|file| file.take(limit).read_to_end(&mut bytes))
        .map_err(|e| e.to_string())?;
    check::verify(&bytes, decoder)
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
    use check::{SPEC, verify};
    use shikaku::{
        Facts,
        patterns::{Error, Program},
    };

    #[test]
    fn recognition_is_distinct_from_release() {
        let p = Program::validate(SPEC).unwrap();
        let decide = |message: [u8; 3]| p.evaluate(Facts::default(), &[&message], 11, 0, 6);
        assert_eq!(decide([0x90, 60, 64]), Ok(true));
        assert_eq!(decide([0x90, 60, 0]), Ok(false));
        for other in [[0x80, 60, 0], [0x90, 188, 0], [0x90, 60, 128]] {
            assert_eq!(decide(other), Err(Error::RecognitionFailed));
        }
    }

    #[test]
    fn check_every_key_including_middle_c() {
        assert_eq!(verify(SPEC, starts_note), Ok(16 * 128 * 128));

        // One disagreement per key and channel. Keep a deterministic
        // witness even though any of the 2,048 releases would suffice.
        let report = verify(SPEC, ignores_velocity).unwrap_err();
        assert!(report.contains("[0x90, 0x3C, 0x00]"));
        assert!(report.contains("expected: false\n    observed: true"));
        assert!(report.ends_with("2048 of 262144 messages disagree"));
    }

    #[test]
    fn report_the_actual_packet_even_for_one_bad_decision() {
        // This packet has three distinct field values. A diagnostic
        // with a fixed note or swapped data bytes must fail the test.
        let report = verify(SPEC, |message| {
            starts_note(message) && message != [0x9f, 59, 127]
        })
        .unwrap_err();
        assert!(report.contains("[0x9F, 0x3B, 0x7F]"));
        assert!(report.contains("channel  = 15\n    note     = 59\n    velocity = 127"));
        assert!(report.contains("expected: true\n    observed: false"));
        assert!(report.ends_with("1 of 262144 messages disagree"));
    }

    #[test]
    fn refuse_another_program_before_calling_rust() {
        // Redirect the velocity comparison to the note. The file is
        // still well typed, but the harness reviewed a different rule.
        let mut changed = SPEC.to_vec();
        let body = changed.last_chunk_mut::<8>().unwrap();
        body[1] = 254;
        Program::validate(&changed).unwrap();
        assert!(verify(&changed, |_| panic!("wrong program")).is_err());
    }
}
