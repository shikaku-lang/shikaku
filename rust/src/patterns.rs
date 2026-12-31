//! What does a byte string say about a decision?
//!
//! A marker 03 policy first checks the lengths of all host inputs. It
//! then splits those inputs into unsigned fields and borrowed byte ranges.
//! A wrong literal or short field stops recognition before the policy can
//! negate the result. Only the final instruction stream produces a Boolean.
//!
//! Consider a one-byte input containing a four-bit format tag and a
//! four-bit version. The program requires tag 2 and asks whether the
//! version is 4. Both fields touch the same byte, so reserve two reads.
//!
//! ```
//! use shikaku::{Facts, patterns::{Contract, Error, Installed, Profile, Program, Slots}};
//!
//! let bytes = &[
//!     b'S', b'H', b'K', 3, 1, 0,
//!     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, // host slot 0, exactly one byte
//!     1, 0,                        // one split
//!     0, 2, 0, 0, 0, 0,             // slot 0, two fields, no rest
//!     2, 4, 2, 0, 0, 0, 0, 0, 0, 0, // expect 2 in four bits
//!     1, 4, 255,                    // bind four bits to local word 255
//!     2, 255, 4, 4, 8, 0,           // version == 4
//! ];
//! let policy = Program::validate(bytes)?;
//! let check = |input: &[u8]| policy.evaluate(Facts::default(), &[input], 6, 0, 2);
//! assert_eq!(check(&[0x24]), Ok(true));
//! assert_eq!(check(&[0x25]), Ok(false));
//! assert_eq!(check(&[0x34]), Err(Error::RecognitionFailed));
//! assert_eq!(check(&[]), Err(Error::LengthMismatch));
//!
//! // The host grants access to view 0. It declares word 0 but grants
//! // no host word reads. Word 255 comes from the input byte itself.
//! let profile = Profile {
//!     reserved_words: Slots::new(&[0]),
//!     bytes: Slots::new(&[0]),
//!     contracts: &[(0, Contract::Exact(1))],
//!     steps: 6,
//!     reads: 2,
//!     ..Profile::default()
//! };
//! let installed = Installed::new(bytes, &profile)?;
//! assert_eq!(installed.evaluate(Facts::default(), &[&[0x24]]), Ok(true));
//! # Ok::<(), Error>(())
//! ```
//!
//! [Validation](Program::validate) alone cannot tell which host words a
//! capture might hide. For independently supplied programs, use
//! [`Installed::new`] with a trusted [`Profile`] before evaluating.
//!
//! Treat the inputs as public. Lengths, literal checks, and byte equality
//! can cause early returns. Resource bounds make no timing guarantee.

#[cfg(feature = "verify")]
pub(crate) mod agreement;
mod install;
mod layout;

use crate::{
    Error as VmError, Facts, Inputs, MAX_INSTRUCTIONS,
    bytes::{self, Source, local},
    run_with,
};
use layout::{Action, Cursor, Field, Rest, Side};

pub use crate::bytes::{Contract, Error};
pub use install::{Installed, Profile, Slots};

/// Every split header fits in seven bytes. Each field and each body
/// instruction uses at most ten. Add a two-byte split count to the
/// marker 02 bound since the three kinds of step share one limit.
pub const MAX_PROGRAM_BYTES: usize = bytes::MAX_PROGRAM_BYTES + 2;

/// Maximum local words and maximum local views, counted independently.
pub const MAX_LOCALS: usize = 32;

/// Limits recovered from the program, before seeing any input.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Requirements {
    /// Required host scalar table lengths and peak operand depth.
    pub scalar: crate::Requirements,
    /// Required length of the host view table, including gaps.
    pub bytes: usize,
    /// Worst-case byte pairs examined by whole-view equality.
    pub pairs: u64,
    /// Byte reads for all bound and literal integer fields.
    pub reads: usize,
    /// Number of local words, separate from the host facts.
    pub words: usize,
    /// Number of borrowed local views, including named rests.
    pub views: usize,
}

/// A validated marker 03 program borrows only its wire bytes. Evaluating
/// it with another snapshot always starts with empty local tables.
#[derive(Clone, Copy, Debug)]
pub struct Program<'a> {
    rows: &'a [u8],
    patterns: &'a [u8],
    code: &'a [u8],
    steps: usize,
    needs: Requirements,
}

/// Local addresses share the wire operand size with host addresses.
/// Store only the bindings, never a whole padded copy of the input table.
/// Validation stores a contract for each view and zero for each word.
/// Evaluation stores the actual borrowed slices and extracted integers.
struct Locals<T> {
    slots: [(u8, T); MAX_LOCALS],
    len: usize,
}

impl<T: Copy> Locals<T> {
    fn new(fill: T) -> Self {
        Self {
            slots: [(0, fill); MAX_LOCALS],
            len: 0,
        }
    }

    fn entries(&self) -> &[(u8, T)] {
        // Only bind advances len and only after obtaining a free slot.
        &self.slots[..self.len]
    }

    fn bind(&mut self, index: u8, value: T) -> Result<(), Error> {
        if local(self.entries(), index).is_some() {
            return Err(Error::InvalidPattern);
        }
        *self.slots.get_mut(self.len).ok_or(Error::InvalidPattern)? = (index, value);
        self.len += 1;
        Ok(())
    }
}

/// A word load in the decision reads its local binding first. Falling
/// through to the original input reader records a host requirement
/// during validation and reads a host fact during evaluation.
struct Overlay<'a, T> {
    words: &'a [(u8, u64)],
    host: T,
}

impl<T: Inputs> Inputs for Overlay<'_, T> {
    fn flag(&mut self, i: u8) -> Result<bool, VmError> {
        self.host.flag(i)
    }

    fn word(&mut self, i: u8) -> Result<u64, VmError> {
        local(self.words, i).map_or_else(|| self.host.word(i), Ok)
    }

    fn id(&mut self, i: u8) -> Result<[u8; 16], VmError> {
        self.host.id(i)
    }

    fn pushed(&mut self, depth: usize) {
        self.host.pushed(depth);
    }
}

impl<'a> Program<'a> {
    /// Validate the host contracts, every split, and the decision stack.
    /// Count all fields and comparisons even when a later decision ignores
    /// their values. Reject a reference to a view before its definition.
    pub fn validate(bytes: &'a [u8]) -> Result<Self, Error> {
        Self::decode(bytes, None)
    }

    fn decode(bytes: &'a [u8], profile: Option<&Profile<'_>>) -> Result<Self, Error> {
        let body = bytes
            .strip_prefix(b"SHK\x03")
            .ok_or(VmError::InvalidHeader)?;
        if bytes.len() > MAX_PROGRAM_BYTES {
            return Err(VmError::TooLong.into());
        }
        let (rows, patterns) = bytes::split_rows(body)?;
        let bytes = bytes::coverage(rows)?;
        // A validated view operand names either a host row or a local.
        // All local destinations are disjoint from the complete row table.
        let check_view = |i| {
            if profile.is_some_and(|p| !p.bytes.contains(i) && bytes::lookup(rows, i).is_some()) {
                return Err(Error::ForbiddenRead);
            }
            Ok(())
        };
        let mut cursor = Cursor(patterns);
        let count = cursor.count()?;
        if !(1..=MAX_INSTRUCTIONS).contains(&count) {
            return Err(Error::InvalidPattern);
        }

        let mut views = Locals::new(Contract::Exact(0));
        let mut words = Locals::new(0);
        let mut steps = 0;
        let mut reads = 0;
        for _ in 0..count {
            let split = cursor.split(&mut steps)?;

            // Resolve the source before adding any destination of this
            // split. Subtract the fixed ends from the current bound,
            // even for an empty middle. A fixed-size input with no rest
            // must match its declared size exactly.
            let source = bytes::bound(rows, views.entries(), split.source)?;
            check_view(split.source)?;
            let n = source
                .limit()
                .checked_sub(split.fixed)
                .ok_or(Error::InvalidPattern)?;
            if matches!(source, Contract::Exact(_)) && matches!(split.rest, Rest::End) && n != 0 {
                return Err(Error::InvalidPattern);
            }

            // Keep all view addresses distinct from the host table.
            // Each split consumes at least one step, so summing up to
            // nine reads per field also fits on a 16-bit host.
            let mut bind_view = |i, contract| {
                if bytes::lookup(rows, i).is_some() {
                    return Err(Error::InvalidPattern);
                }
                views.bind(i, contract)
            };
            for side in [split.prefix, split.suffix] {
                reads += side.reads;
                side.visit(|field| match field {
                    Field::Integer {
                        action: Action::Bind(i),
                        ..
                    } => {
                        if profile
                            .is_some_and(|p| p.words.contains(i) || p.reserved_words.contains(i))
                        {
                            return Err(Error::ShadowedWord);
                        }
                        words.bind(i, 0)
                    }
                    Field::Span {
                        length,
                        dest: Some(i),
                    } => bind_view(i, Contract::Exact(length)),
                    _ => Ok(()),
                })?;
            }
            if let Rest::Bind(i) = split.rest {
                bind_view(
                    i,
                    match source {
                        Contract::Exact(_) => Contract::Exact(n),
                        Contract::Bounded(_) => Contract::Bounded(n),
                    },
                )?;
            }
        }

        // Reuse the original body interpreter and stack validation.
        // Local references contribute to the peak, but require no extra
        // data from the host. Equality uses the derived lengths above.
        let code = cursor.0;
        if code.len() % 2 != 0 {
            return Err(VmError::TruncatedInstruction.into());
        }
        let mut pairs = 0;
        let mut source = Source::Validate {
            rows,
            pairs: &mut pairs,
            locals: views.entries(),
        };
        let mut inputs = Overlay {
            words: words.entries(),
            host: install::Scalars {
                profile,
                ..Default::default()
            },
        };
        let (_, body_steps) = run_with(code, &mut inputs, |s, op, arg| {
            let value = source.step(s, op, arg)?;
            if let crate::Value::Bytes(i) = value {
                check_view(i)?;
            }
            Ok::<_, Error>(value)
        })?;
        if inputs.host.forbidden {
            return Err(Error::ForbiddenRead);
        }
        let steps = steps
            .checked_add(body_steps)
            .filter(|&n| n <= MAX_INSTRUCTIONS)
            .ok_or(VmError::TooLong)?;
        let needs = Requirements {
            scalar: inputs.host.needs,
            bytes,
            pairs,
            reads,
            words: words.len,
            views: views.len,
        };
        Ok(Self {
            rows,
            patterns,
            code,
            steps,
            needs,
        })
    }

    /// Recover a host slot's contract. Local views never appear here.
    pub fn contract(&self, slot: u8) -> Option<Contract> {
        bytes::lookup(self.rows, slot)
    }

    /// One step per split, per fixed field, and per body instruction.
    pub fn instruction_count(&self) -> usize {
        self.steps
    }

    /// Host coverage, peak operand depth, local counts, and byte budgets.
    pub fn requirements(&self) -> Requirements {
        self.needs
    }

    /// Check all budgets and all host contracts before recognizing any
    /// fields. A failed match always returns [`Error::RecognitionFailed`],
    /// even when its enclosing policy is negated or the value is unused.
    pub fn evaluate(
        &self,
        facts: Facts<'_>,
        views: &[&[u8]],
        budget: usize,
        pair_budget: u64,
        read_budget: usize,
    ) -> Result<bool, Error> {
        self.check_budget(budget, pair_budget, read_budget)?;
        self.run(facts, views)
    }

    fn check_budget(
        &self,
        budget: usize,
        pair_budget: u64,
        read_budget: usize,
    ) -> Result<(), Error> {
        if budget < self.steps {
            return Err(VmError::BudgetExceeded.into());
        }
        if pair_budget < self.needs.pairs {
            return Err(Error::PairBudgetExceeded);
        }
        if read_budget < self.needs.reads {
            return Err(Error::ReadBudgetExceeded);
        }
        Ok(())
    }

    fn run(&self, facts: Facts<'_>, views: &[&[u8]]) -> Result<bool, Error> {
        self.needs.scalar.check(&facts)?;
        bytes::admit(self.rows, self.needs.bytes, views)?;

        let mut cursor = Cursor(self.patterns);
        let mut slots = Bindings {
            words: Locals::new(0),
            views: Locals::new(&[][..]),
        };
        let mut steps = 0;
        for _ in 0..cursor.count()? {
            let split = cursor.split(&mut steps)?;
            let data = bytes::view(views, slots.views.entries(), split.source)?;

            // Establish both boundaries before reading even one literal.
            // Split the remainder again to prevent borrowing bytes from
            // the prefix or consuming a trailer as part of the middle.
            let prefix = size(split.prefix.bytes)?;
            let middle = data
                .len()
                .checked_sub(size(split.fixed)?)
                .ok_or(Error::RecognitionFailed)?;
            if matches!(split.rest, Rest::End) && middle != 0 {
                return Err(Error::RecognitionFailed);
            }
            let (front, tail) = data
                .split_at_checked(prefix)
                .ok_or(Error::RecognitionFailed)?;
            let (body, back) = tail
                .split_at_checked(middle)
                .ok_or(Error::RecognitionFailed)?;
            slots.recognize(split.prefix, front)?;
            slots.recognize(split.suffix, back)?;
            if let Rest::Bind(i) = split.rest {
                slots.views.bind(i, body)?;
            }
        }

        let mut inputs = Overlay {
            words: slots.words.entries(),
            host: facts,
        };
        let mut source = Source::Evaluate {
            views,
            locals: slots.views.entries(),
        };
        run_with(self.code, &mut inputs, |s, op, arg| source.step(s, op, arg)).map(|(b, _)| b)
    }
}

// A length that exceeds the host address space cannot fit any real
// slice. A large declared maximum alone must still allow shorter data.
fn size(n: u64) -> Result<usize, Error> {
    usize::try_from(n).map_err(|_| Error::RecognitionFailed)
}

struct Bindings<'a> {
    words: Locals<u64>,
    views: Locals<&'a [u8]>,
}

impl<'a> Bindings<'a> {
    /// Work on one fixed end in memory order. The bit offset is the
    /// number of high bits already consumed from the first byte.
    fn recognize(&mut self, side: Side<'_>, mut data: &'a [u8]) -> Result<(), Error> {
        let mut offset = 0;
        side.visit(|field| {
            match field {
                Field::Span { length, dest } => {
                    let (part, tail) = data
                        .split_at_checked(size(length)?)
                        .ok_or(Error::RecognitionFailed)?;
                    if let Some(i) = dest {
                        self.views.bind(i, part)?;
                    }
                    data = tail;
                }
                Field::Integer { width, action } => {
                    match action {
                        Action::Discard => {}
                        Action::Bind(i) => self.words.bind(i, extract(data, offset, width)?)?,
                        Action::Match(n) => {
                            if extract(data, offset, width)? != n {
                                return Err(Error::RecognitionFailed);
                            }
                        }
                    }

                    // A partial byte belongs to the following field too.
                    // Advance past only the completed bytes.
                    let end = offset + width;
                    data = data
                        .get(usize::from(end / 8)..)
                        .ok_or(Error::RecognitionFailed)?;
                    offset = end % 8;
                }
            }
            Ok(())
        })
    }
}

/// Append at most eight bits per byte. With seven bits skipped, a
/// 64-bit field needs nine reads. Keeping only the selected bits on
/// each step lets the result fit in one word even in that case.
fn extract(mut data: &[u8], mut skip: u8, mut width: u8) -> Result<u64, Error> {
    let mut value = 0;
    while width != 0 {
        let (&byte, tail) = data.split_first().ok_or(Error::RecognitionFailed)?;
        // The next bits follow the skipped prefix and precede any
        // low bits left for the next field. Shift those low bits away
        // and mask out the prefix before appending to the accumulator.
        let available = 8 - skip;
        let take = width.min(available);
        let chunk = byte >> (available - take);
        value = (value << take) | (u64::from(chunk) & ((1 << take) - 1));
        width -= take;
        skip = 0;
        data = tail;
    }
    Ok(value)
}

// The widest possible read can touch nine bytes. At offset four,
// discarding the first nibble shifts the first eight bytes left by
// four and leaves room for the high nibble of the ninth. All shorter
// prefixes must fail even though the backing array has all nine bytes.
// Allow nine loop iterations and one final exit test.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn pattern_nine_bytes() {
    let data: [u8; 9] = kani::any();
    let n = kani::any_where(|length| *length <= data.len());
    let got = extract(&data[..n], 4, 64);
    if n == data.len() {
        let [a, b, c, d, e, f, g, h, last] = data;
        let high = u64::from_be_bytes([a, b, c, d, e, f, g, h]);
        let expected = (high << 4) | u64::from(last >> 4);
        assert!(got == Ok(expected));
    } else {
        assert!(got == Err(Error::RecognitionFailed));
    }
    kani::cover!(got == Ok(u64::MAX), "all field bits set");
    kani::cover!(n == 8 && got.is_err(), "missing last nibble");
}
