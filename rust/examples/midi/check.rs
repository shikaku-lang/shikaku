//! Compare one Rust decision with [the Note On rule](../../../examples/midi.shk).
//! The caller supplies the compiled rule and a deterministic function of
//! three bytes. Both see the same packet. The example owns the input
//! enumeration and diagnostic names because bytecode erases those names.

use shikaku::{Facts, patterns::Program};

/// Pin the input generator and field labels to the reviewed layout and
/// decision. CI compiles the source independently. A changed literal could
/// otherwise shrink the domain or admit inputs we never try.
pub const SPEC: &[u8] = &[
    b'S', b'H', b'K', 3, 1, 0, // one byte input
    0, 0, 3, 0, 0, 0, 0, 0, 0, 0, // exactly three bytes in slot 0
    1, 0, 0, 6, 0, 0, 0, 0, // one split, six fields, no remainder
    2, 4, 9, 0, 0, 0, 0, 0, 0, 0, 1, 4, 255, // tag 9, channel
    2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 254, // high bit 0, note
    2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 253, // high bit 0, velocity
    2, 253, 4, 0, 8, 0, 5, 0, // !(velocity == 0)
];

/// Check every recognized message. A mismatch reports the first witness
/// and the total number of disagreements. An evaluation error stops the
/// check because there is no Boolean answer to compare.
pub fn verify(spec: &[u8], starts_note: impl Fn([u8; 3]) -> bool) -> Result<u32, String> {
    if spec != SPEC {
        return Err("expected the compiled examples/midi.shk program".into());
    }
    let program = Program::validate(spec).map_err(|error| error.to_string())?;
    let mut checked = 0;
    let mut failures = 0u32;
    let mut first = None;

    // The three literals fix six bits. The remaining 4 + 7 + 7 bits
    // vary independently. Start with middle C so that a fault affecting
    // every key has a familiar example. The two note ranges are disjoint.
    for status in 0x90..=0x9f {
        for note in (60..=127).chain(0..60) {
            for velocity in 0..=127 {
                let message = [status, note, velocity];

                // One split, six fields, and four decision instructions.
                // Each field touches one byte. No views are compared.
                let expected = program
                    .evaluate(Facts::default(), &[&message], 11, 0, 6)
                    .map_err(|error| format!("specification failed for {message:02X?}: {error}"))?;
                let observed = starts_note(message);
                checked += 1;
                if observed != expected {
                    first.get_or_insert((message, expected, observed));
                    failures += 1;
                }
            }
        }
    }

    if checked != 16 * 128 * 128 {
        return Err(format!("incomplete enumeration: {checked} messages"));
    }

    // Recover the labels from the witness itself. The decoder under
    // test might have picked the wrong channel or swapped the data bytes.
    if let Some(([status, note, velocity], expected, observed)) = first {
        let channel = status & 0x0f;
        return Err(format!(
            "implementation disagrees with specification

    message  = [0x{status:02X}, 0x{note:02X}, 0x{velocity:02X}]
    channel  = {channel}
    note     = {note}
    velocity = {velocity}

    expected: {expected}
    observed: {observed}

{failures} of {checked} messages disagree"
        ));
    }
    Ok(checked)
}
