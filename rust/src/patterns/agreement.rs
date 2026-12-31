//! Which inputs must the Rust implementation handle?
//!
//! For a fixed tag and a four-bit version, the Rust function must see all
//! 16 versions. Keeping only the version accepted by a `require` clause
//! would let a function that always returns `true` pass the test. Use
//! literals to construct the inputs and the entire VM to decide each one.

use super::{
    Action, Bindings, Contract, Cursor, Error, Facts, Field, Locals, Program, Rest, Side, bytes,
};
use core::fmt;

// Limit an exhaustive test to 2^20 calls. A wider domain needs another
// strategy, since sampling a prefix cannot establish agreement.
const MAX_FREE: usize = 20;

/// An invalid specification, an unsupported test, or a counterexample.
/// When two decisions differ, display the first input in byte order,
/// its decoded fields, both decisions, and the total mismatch count.
pub struct Failure<'a, const N: usize>(Cause<'a, N>);

enum Cause<'a, const N: usize> {
    Specification(Error),
    Unsupported(&'static str),
    TooWide(usize),
    Disagreement(Witness<'a, N>),
}

impl<const N: usize> From<Error> for Failure<'_, N> {
    fn from(error: Error) -> Self {
        Self(Cause::Specification(error))
    }
}

/// The first disagreement and the total count for this test.
struct Witness<'a, const N: usize> {
    input: [u8; N],
    name: &'a str,
    fields: Side<'a>,
    bindings: &'a [(u8, &'a str)],
    expected: bool,
    observed: bool,
    failures: u32,
    total: u32,
}

/// Check the actual Rust function once per recognized byte string.
/// It must terminate and give a deterministic answer for each input.
pub(crate) fn check<'a, const N: usize>(
    program: &'a [u8],
    input_name: &'a str,
    bindings: &'a [(u8, &'a str)],
    implementation: impl Fn([u8; N]) -> bool,
) -> Result<u32, Failure<'a, N>> {
    // A second input, even one never read, would leave part of the
    // domain unspecified. Check the whole byte table and all scalar loads.
    let program = Program::validate(program)?;
    let length = u64::try_from(N).map_err(|_| Error::LengthMismatch)?;
    bytes::check_contracts(program.rows, &[(0, Contract::Exact(length))])?;
    let needs = program.requirements();
    needs.scalar.check(&Facts::default()).map_err(Error::from)?;

    // A second split could constrain the same bits again. With one exact
    // split each bit belongs to exactly one field, in wire order.
    let mut cursor = Cursor(program.patterns);
    if cursor.count()? != 1 {
        return Err(Failure(Cause::Unsupported("expected a single bit pattern")));
    }
    let split = cursor.split(&mut 0)?;
    if split.source != 0 || !matches!(split.rest, Rest::End) {
        return Err(Failure(Cause::Unsupported(
            "expected an exact split of bytes:0",
        )));
    }

    // Build the smallest recognized input and record where its free
    // bits lie. A label for the wrong slot could give a plausible but
    // incorrect diagnostic, even when the decision itself is right.
    let mut base = [0u8; N];
    let mut positions = [0usize; MAX_FREE];
    let (mut bit, mut free) = (0usize, 0usize);
    let mut slots = bindings.iter().map(|&(slot, _)| slot);
    split
        .prefix
        .visit(|field| {
            let Field::Integer { width, action } = field else {
                return Err(Error::InvalidPattern);
            };
            if matches!(action, Action::Bind(slot) if slots.next() != Some(slot)) {
                return Err(Error::InvalidPattern);
            }

            // The first bit of a field goes to the highest remaining bit
            // of its byte. Validation proved this prefix covers exactly N
            // bytes. Fewer than 1,024 fields of at most 64 bits keep all bit
            // positions below 2^16, even on a 16-bit host.
            for shift in (0..width).rev() {
                if let Action::Match(value) = action {
                    if value >> shift & 1 != 0 {
                        base[bit / 8] |= 0x80 >> (bit % 8);
                    }
                } else {
                    // Rust can observe discarded bits. Count even past the
                    // limit so the diagnostic gives the full domain width.
                    if let Some(position) = positions.get_mut(free) {
                        *position = bit;
                    }
                    free += 1;
                }
                bit += 1;
            }
            Ok(())
        })
        .map_err(|_| {
            Failure(Cause::Unsupported(
                "expected integer fields with matching capture slots",
            ))
        })?;
    if slots.next().is_some() {
        return Err(Failure(Cause::Unsupported(
            "unexpected extra capture label",
        )));
    }
    if free > MAX_FREE {
        return Err(Failure(Cause::TooWide(free)));
    }

    // With k free positions there are exactly 2^k assignments, including
    // one assignment when k is zero. Put the low bit of the case number
    // in the last free position. Reading those bits back recovers the
    // case number, so each input occurs once in increasing byte order.
    let total = 1u32 << free;
    let mut failures = 0;
    let mut first = None;
    for case in 0..total {
        let mut input = base;
        for (shift, &pos) in positions[..free].iter().rev().enumerate() {
            if case >> shift & 1 != 0 {
                input[pos / 8] |= 0x80 >> (pos % 8);
            }
        }

        // A recognition error here means our construction failed. Propagate
        // every VM error before asking Rust about the very same bytes.
        let expected = program.evaluate(
            Facts::default(),
            &[&input],
            program.instruction_count(),
            needs.pairs,
            needs.reads,
        )?;
        let observed = implementation(input);
        if expected != observed {
            if first.is_none() {
                first = Some((input, expected, observed));
            }
            failures += 1;
        }
    }

    if let Some((input, expected, observed)) = first {
        return Err(Failure(Cause::Disagreement(Witness {
            input,
            name: input_name,
            fields: split.prefix,
            bindings,
            expected,
            observed,
            failures,
            total,
        })));
    }
    Ok(total)
}

impl<const N: usize> core::error::Error for Failure<'_, N> {}

impl<const N: usize> fmt::Debug for Failure<'_, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl<const N: usize> fmt::Display for Failure<'_, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let w = match &self.0 {
            Cause::Specification(e) => return write!(f, "specification failed: {e}"),
            Cause::Unsupported(reason) => return f.write_str(reason),
            Cause::TooWide(n) => {
                return write!(
                    f,
                    "exhaustive check needs {n} free bits, limit is {MAX_FREE}"
                );
            }
            Cause::Disagreement(w) => w,
        };

        // Decode the saved input with the same recognizer used by the VM.
        // Trusting fields from the implementation could hide a swapped pair.
        let mut captures = Bindings {
            words: Locals::new(0),
            views: Locals::new(&[]),
        };
        captures
            .recognize(w.fields, &w.input)
            .map_err(|_| fmt::Error)?;
        let width = w
            .bindings
            .iter()
            .map(|(_, name)| name.len())
            .fold(w.name.len(), usize::max);
        writeln!(f, "implementation disagrees with specification\n")?;
        write!(f, "    {:width$} = [", w.name)?;
        for (i, byte) in w.input.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "0x{byte:02X}")?;
        }
        writeln!(f, "]")?;
        for &(slot, name) in w.bindings {
            let value = bytes::local(captures.words.entries(), slot).ok_or(fmt::Error)?;
            writeln!(f, "    {name:width$} = {value}")?;
        }
        writeln!(
            f,
            "\n    expected: {}\n    observed: {}\n",
            w.expected, w.observed
        )?;
        write!(f, "{} of {} inputs disagree", w.failures, w.total)
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::check;
    use core::cell::Cell;
    use std::string::ToString;

    // 101 aa 10 b | bb __ 0110. The two-bit field a is separated from
    // b by a literal. Three-bit b crosses the byte boundary and Rust
    // can read the two discarded bits, even though the VM never does.
    const PACKET: &[u8] = &[
        b'S', b'H', b'K', 3, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, // two bytes
        1, 0, 0, 6, 0, 0, 0, 0, // one exact split
        2, 3, 5, 0, 0, 0, 0, 0, 0, 0, 1, 2, 255, // 101, a
        2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 3, 254, 0, 2, // 10, b, _
        2, 4, 6, 0, 0, 0, 0, 0, 0, 0, // 0110
        2, 254, 4, 5, 8, 0, // b == 5
    ];
    const NAMES: &[(u8, &str)] = &[(255, "a"), (254, "b")];

    #[test]
    fn no_free_bits_still_means_one_input() {
        // Check the full range of literal shifts and the difference between
        // the little-endian literal encoding and the wire's bit order.
        let fixed = [
            b'S', b'H', b'K', 3, 1, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, // eight bytes
            1, 0, 0, 1, 0, 0, 0, 0, // one exact split
            2, 64, 7, 6, 5, 4, 3, 2, 1, 128, // fixed 64-bit value
            0, 1, // true
        ];
        let count = check(&fixed, "packet", &[], |bytes| {
            bytes == [128, 1, 2, 3, 4, 5, 6, 7]
        });
        assert_eq!(count.unwrap(), 1);
    }

    #[test]
    fn each_recognized_input_once_including_discards() {
        // The 2 + 3 + 2 free bits admit 128 packets. Strictly increasing
        // order and the fixed mask independently rule out repeats and gaps.
        let previous = Cell::new(None);
        let count = check(PACKET, "packet", NAMES, |input| {
            let bits = u16::from_be_bytes(input);
            assert_eq!(bits & 0xe60f, 0xa406);
            assert!(previous.replace(Some(bits)).is_none_or(|prev| prev < bits));
            (bits >> 6) & 7 == 5
        });
        assert_eq!(count.unwrap(), 128);
    }

    #[test]
    fn disagreement_recovers_unaligned_value_from_original_input() {
        // AD 76 gives a = 1 and b = 5. Changing only the ignored bits
        // makes the faulty receiver agree on the other three encodings.
        let error = check(PACKET, "packet", NAMES, |input| {
            (u16::from_be_bytes(input) >> 6) & 7 == 5 && input != [0xad, 0x76]
        })
        .unwrap_err()
        .to_string();
        assert!(error.contains("packet = [0xAD, 0x76]\n    a      = 1\n    b      = 5"));
        assert!(error.ends_with("1 of 128 inputs disagree"));
    }

    #[test]
    fn reject_bad_inputs_before_calling_rust() {
        let never = |_: [u8; 2]| panic!("unverified test domain");
        assert!(check(&[], "packet", NAMES, never).is_err());
        assert!(check(PACKET, "packet", &NAMES[..1], never).is_err());
        assert!(check(PACKET, "packet", &[(254, "a"), (255, "b")], never).is_err());
        let extra = [(255, "a"), (254, "b"), (253, "c")];
        assert!(check(PACKET, "packet", &extra, never).is_err());

        // Discarding 24 bits still creates 2^24 distinct host inputs.
        let wide = [
            b'S', b'H', b'K', 3, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, // three bytes
            1, 0, 0, 1, 0, 0, 0, 0, 0, 24, 0, 1, // skip all bits and return true
        ];
        let error = check(&wide, "packet", &[], |_: [u8; 3]| panic!("over budget")).unwrap_err();
        assert!(error.to_string().contains("24 free bits, limit is 20"));
    }
}
