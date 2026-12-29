//! How can we locate the suffix without inspecting a single input byte?
//!
//! Decode the two lists of fixed fields and sum each length independently.
//! In a frame with one marker at each end the two lengths are both one,
//! even if the payload contains more copies of the marker. Retain cursors
//! into the immutable program so that a later pass can read the fields in
//! place. No buffer or recursion proportional to the field count is needed.

use super::{Error, MAX_INSTRUCTIONS, VmError};

/// Position in the bytecode, distinct from a position in a host view.
#[derive(Clone, Copy)]
pub(super) struct Cursor<'a>(pub &'a [u8]);

impl<'a> Cursor<'a> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], Error> {
        let (head, tail) = self.0.split_first_chunk().ok_or(Error::InvalidPattern)?;
        self.0 = tail;
        Ok(*head)
    }

    fn byte(&mut self) -> Result<u8, Error> {
        let [n] = self.take()?;
        Ok(n)
    }

    pub fn count(&mut self) -> Result<usize, Error> {
        Ok(usize::from(u16::from_le_bytes(self.take()?)))
    }

    fn field(&mut self) -> Result<Field, Error> {
        let tag = self.byte()?;
        match tag {
            0..=2 => {
                let width = self.byte()?;
                if !(1..=64).contains(&width) {
                    return Err(Error::InvalidPattern);
                }
                let action = match tag {
                    0 => Action::Discard,
                    1 => Action::Bind(self.byte()?),
                    _ => {
                        // All 64-bit literals fit a full word. Check narrower
                        // widths by inspecting the bits above the field.
                        let value = u64::from_le_bytes(self.take()?);
                        if width < 64 && value >> width != 0 {
                            return Err(Error::InvalidPattern);
                        }
                        Action::Match(value)
                    }
                };
                Ok(Field::Integer { width, action })
            }
            3 | 4 => {
                let dest = if tag == 4 { Some(self.byte()?) } else { None };
                let length = u64::from_le_bytes(self.take()?);
                Ok(Field::Span { length, dest })
            }
            _ => Err(Error::InvalidPattern),
        }
    }

    /// Count the split and both lists before walking either one. A
    /// malformed count must never control an unbounded validation loop.
    pub fn split(&mut self, steps: &mut usize) -> Result<Split<'a>, Error> {
        let source = self.byte()?;
        let front = self.count()?;
        let rest = match self.byte()? {
            0 => Rest::End,
            1 => Rest::Discard,
            2 => Rest::Bind(self.byte()?),
            _ => return Err(Error::InvalidPattern),
        };
        let back = self.count()?;
        if matches!(rest, Rest::End) && back != 0 {
            return Err(Error::InvalidPattern);
        }
        *steps = steps
            .checked_add(1)
            .and_then(|n| n.checked_add(front))
            .and_then(|n| n.checked_add(back))
            .filter(|&n| n <= MAX_INSTRUCTIONS)
            .ok_or(VmError::TooLong)?;

        let prefix = Side::measure(self, front)?;
        let suffix = Side::measure(self, back)?;
        let fixed = prefix
            .bytes
            .checked_add(suffix.bytes)
            .ok_or(Error::InvalidPattern)?;
        Ok(Split {
            source,
            prefix,
            suffix,
            fixed,
            rest,
        })
    }
}

pub(super) enum Action {
    Discard,
    Bind(u8),
    Match(u64),
}

pub(super) enum Field {
    Integer { width: u8, action: Action },
    Span { length: u64, dest: Option<u8> },
}

pub(super) enum Rest {
    End,
    Discard,
    Bind(u8),
}

pub(super) struct Split<'a> {
    pub source: u8,
    pub prefix: Side<'a>,
    pub suffix: Side<'a>,
    pub fixed: u64,
    pub rest: Rest,
}

/// Fields on one side of a rest. The input extent is measured in bytes.
/// The read cost counts overlapping integer fields separately.
#[derive(Clone, Copy)]
pub(super) struct Side<'a> {
    fields: Cursor<'a>,
    count: usize,
    pub bytes: u64,
    pub reads: usize,
}

impl<'a> Side<'a> {
    fn measure(cursor: &mut Cursor<'a>, count: usize) -> Result<Self, Error> {
        let fields = *cursor;
        let mut bytes = 0u64;
        let mut bits = 0u8;
        let mut reads = 0;

        for _ in 0..count {
            let whole = match cursor.field()? {
                Field::Span { length, .. } => {
                    if bits != 0 {
                        return Err(Error::InvalidPattern);
                    }
                    length
                }
                Field::Integer { width, action } => {
                    // At most 7 previous bits + 64 new ones. Round up the
                    // read extent but advance only past complete bytes.
                    // A discard advances without reading the input. The
                    // total charge cannot exceed 9 x 1,024 bytes.
                    let end = bits + width;
                    if !matches!(action, Action::Discard) {
                        reads += usize::from(end.div_ceil(8));
                    }
                    bits = end % 8;
                    u64::from(end / 8)
                }
            };
            bytes = bytes.checked_add(whole).ok_or(Error::InvalidPattern)?;
        }
        if bits != 0 {
            return Err(Error::InvalidPattern);
        }
        Ok(Self {
            fields,
            count,
            bytes,
            reads,
        })
    }

    /// Revisit exactly the descriptors whose extents were just checked.
    pub fn visit(mut self, mut f: impl FnMut(Field) -> Result<(), Error>) -> Result<(), Error> {
        for _ in 0..self.count {
            f(self.fields.field()?)?;
        }
        Ok(())
    }
}
