//! Admit borrowed byte inputs before evaluating a policy.
//!
//! The [fingerprint policy](https://github.com/shikaku-lang/shikaku/blob/main/examples/fingerprint.shk)
//! expects 32 bytes and accepts candidates up to 64 bytes. A 33rd byte
//! changes the answer to false. A 65th prevents any answer, even under
//! negation. Marker 02 carries both contracts ahead of the instructions.
//! Use [`crate::Program`] for the original marker 01 calling convention.
//!
//! ```
//! use shikaku::{Facts, bytes::{Error, Program}};
//!
//! let fingerprint = Program::validate(&[
//!     b'S', b'H', b'K', 2, 2, 0,
//!     0, 0, 32, 0, 0, 0, 0, 0, 0, 0,
//!     1, 1, 64, 0, 0, 0, 0, 0, 0, 0,
//!     16, 1, 16, 0, 18, 0,
//! ])?;
//! let check = |input: &[u8]| fingerprint.evaluate(Facts::default(), &[&[7; 32], input], 3, 32);
//! assert_eq!(check(&[7; 32]), Ok(true));
//! assert_eq!(check(&[7; 33]), Ok(false));
//! assert_eq!(check(&[7; 65]), Err(Error::LengthMismatch));
//! # Ok::<(), Error>(())
//! ```
//!
//! These inputs are public. Equality can stop on the first difference.
//! The budget counts logical byte pairs, with no timing guarantee.

use super::{Error as VmError, Facts, MAX_INSTRUCTIONS, Stack, Value, read, run_with};
use core::fmt;

// One index, one contract kind, and eight bytes of length. A u8 slot
// address admits at most 256 distinct rows, including unused fields.
const ROW: usize = 10;
const SLOTS: usize = 256;

/// Four header bytes, a two-byte count, up to 256 contracts, and
/// up to ten encoded bytes for each of 1,024 instructions.
pub const MAX_PROGRAM_BYTES: usize = 6 + SLOTS * ROW + MAX_INSTRUCTIONS * 10;

/// One slot's length obligation in bytes. Both forms admit the empty
/// slice at zero, but retain their distinct encodings.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Contract {
    /// The input must have this many bytes.
    Exact(u64),
    /// The input may have any length up to and including this bound.
    Bounded(u64),
}

impl Contract {
    pub(super) fn limit(self) -> u64 {
        match self {
            Self::Exact(n) | Self::Bounded(n) => n,
        }
    }

    fn accepts(self, len: u64) -> bool {
        match self {
            Self::Exact(n) => len == n,
            Self::Bounded(n) => len <= n,
        }
    }
}

/// Independently recovered requirements for one program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Requirements {
    /// Scalar table lengths and peak depth across all four operand types.
    pub scalar: crate::Requirements,
    /// Required byte table length in slots, including gaps.
    pub bytes: usize,
    /// Worst-case byte pairs reserved per invocation.
    pub pairs: u64,
}

/// An error yields no policy decision. A denial is `Ok(false)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// A shared encoding, stack, instruction budget, or missing input error.
    Vm(VmError),
    /// Empty, oversized, truncated, unordered, duplicate, or unknown contract.
    InvalidContract,
    /// A byte load names a gap or an index outside the contract table.
    UndeclaredSlot,
    /// All equality reservations together exceed the largest u64.
    PairOverflow,
    /// The caller's byte pair budget is too small.
    PairBudgetExceeded,
    /// A present byte input violates its declared length.
    LengthMismatch,
    /// Marker 03 has a malformed layout, conflicting binding, or too many locals.
    InvalidPattern,
    /// The budget cannot cover the reads in all marker 03 fields.
    ReadBudgetExceeded,
    /// A marker 03 split failed to match its length or a literal.
    RecognitionFailed,
    /// A marker 03 program reads a host slot outside the local grants.
    ForbiddenRead,
    /// A marker 03 capture would hide a host word, even one never loaded.
    ShadowedWord,
    /// The complete byte contract table differs from the host's table.
    ContractMismatch,
}

impl From<VmError> for Error {
    fn from(error: VmError) -> Self {
        Self::Vm(error)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Vm(error) => return error.fmt(f),
            Self::InvalidContract => "invalid byte contract table",
            Self::UndeclaredSlot => "undeclared byte input",
            Self::PairOverflow => "byte pair total exceeds u64",
            Self::PairBudgetExceeded => "insufficient byte pair budget",
            Self::LengthMismatch => "byte input length violates its contract",
            Self::InvalidPattern => "invalid binary pattern",
            Self::ReadBudgetExceeded => "insufficient pattern read budget",
            Self::RecognitionFailed => "binary pattern did not match",
            Self::ForbiddenRead => "host slot read outside the permitted set",
            Self::ShadowedWord => "capture shadows a declared host word",
            Self::ContractMismatch => "byte contracts differ from the host interface",
        })
    }
}

impl core::error::Error for Error {}

/// Read exactly one fixed-size descriptor. Unknown kinds cannot select
/// the more permissive bounded interpretation.
fn descriptor(row: &[u8]) -> Result<(u8, Contract), Error> {
    let &[slot, tag, ref octets @ ..] = row else {
        return Err(Error::InvalidContract);
    };
    let n = u64::from_le_bytes(octets.try_into().map_err(|_| Error::InvalidContract)?);
    let contract = match tag {
        0 => Contract::Exact(n),
        1 => Contract::Bounded(n),
        _ => return Err(Error::InvalidContract),
    };
    Ok((slot, contract))
}

/// Binary search the borrowed rows. Splitting the remaining interval
/// in half takes at most nine probes for 256 rows. An index below the
/// largest declared slot can still name a gap.
pub(super) fn lookup(rows: &[u8], slot: u8) -> Option<Contract> {
    let (mut lo, mut hi) = (0, rows.len() / ROW);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let offset = mid * ROW;
        let (i, contract) = descriptor(rows.get(offset..offset + ROW)?).ok()?;
        match i.cmp(&slot) {
            core::cmp::Ordering::Equal => return Some(contract),
            core::cmp::Ordering::Less => lo = mid + 1,
            core::cmp::Ordering::Greater => hi = mid,
        }
    }
    None
}

/// The validated rows are sorted by slot. Compare the entire table in
/// that order so a missing, extra, or duplicate entry cannot go unnoticed.
pub(super) fn check_contracts(rows: &[u8], expected: &[(u8, Contract)]) -> Result<(), Error> {
    let rows = rows.chunks_exact(ROW);
    if rows.len() != expected.len() {
        return Err(Error::ContractMismatch);
    }
    for (row, &contract) in rows.zip(expected) {
        if descriptor(row)? != contract {
            return Err(Error::ContractMismatch);
        }
    }
    Ok(())
}

/// Markers 02 and 03 begin with the same host contracts. Check the count
/// before multiplying. Even at 256 slots, the table uses only 2,560 bytes.
pub(super) fn split_rows(body: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let (count, body) = body
        .split_first_chunk::<2>()
        .ok_or(Error::InvalidContract)?;
    let count = usize::from(u16::from_le_bytes(*count));
    if !(1..=SLOTS).contains(&count) {
        return Err(Error::InvalidContract);
    }
    body.split_at_checked(count * ROW)
        .ok_or(Error::InvalidContract)
}

/// The shortest legal table reaches one past the highest slot. Each
/// following index must be at least that previous length.
pub(super) fn coverage(rows: &[u8]) -> Result<usize, Error> {
    let mut bytes = 0;
    for row in rows.chunks_exact(ROW) {
        let (i, _) = descriptor(row)?;
        if usize::from(i) < bytes {
            return Err(Error::InvalidContract);
        }
        bytes = usize::from(i) + 1;
    }
    Ok(bytes)
}

/// Check coverage first. Even a bad length in slot zero cannot hide
/// a missing later slot, including a required empty slice.
pub(super) fn admit(rows: &[u8], needed: usize, views: &[&[u8]]) -> Result<(), Error> {
    if views.len() < needed {
        return Err(VmError::MissingInput.into());
    }
    for row in rows.chunks_exact(ROW) {
        let (i, contract) = descriptor(row)?;
        if !contract.accepts(length(read(views, i)?)?) {
            return Err(Error::LengthMismatch);
        }
    }
    Ok(())
}

/// A marker 02 program borrows the sorted contract rows and original
/// instructions. Its storage stays fixed regardless of declared lengths.
#[derive(Clone, Copy, Debug)]
pub struct Program<'a> {
    rows: &'a [u8],
    code: &'a [u8],
    steps: usize,
    needs: Requirements,
}

impl<'a> Program<'a> {
    /// Validate the entire file without consulting the host's inputs.
    /// Reject malformed contracts, undeclared loads, invalid instructions,
    /// type or resource violations, and non-Boolean results.
    pub fn validate(bytes: &'a [u8]) -> Result<Self, Error> {
        let body = bytes
            .strip_prefix(b"SHK\x02")
            .ok_or(VmError::InvalidHeader)?;
        if bytes.len() > MAX_PROGRAM_BYTES {
            return Err(VmError::TooLong.into());
        }

        let (rows, code) = split_rows(body)?;
        if code.len() % 2 != 0 {
            return Err(VmError::TruncatedInstruction.into());
        }
        let bytes = coverage(rows)?;

        // Every comparison is visited, including repeated reads of a
        // slot and operations in inactive arms. Reserve their full cost.
        let mut scalar = crate::Requirements::default();
        let mut pairs = 0;
        let mut source = Source::Validate {
            rows,
            pairs: &mut pairs,
            locals: &[],
        };
        let (_, steps) = run_with(code, &mut scalar, |s, op, arg| source.step(s, op, arg))?;
        Ok(Self {
            rows,
            code,
            steps,
            needs: Requirements {
                scalar,
                bytes,
                pairs,
            },
        })
    }

    /// Recover a slot's contract, including unused slots. Gaps have none.
    pub fn contract(&self, slot: u8) -> Option<Contract> {
        lookup(self.rows, slot)
    }

    /// Number of instructions in each successful invocation.
    pub fn instruction_count(&self) -> usize {
        self.steps
    }

    /// Minimum table lengths, peak stack depth, and reserved byte pairs.
    pub fn requirements(&self) -> Requirements {
        self.needs
    }

    /// Check the instruction budget, then byte pairs, then all table
    /// lengths, then every declared view. Even an unused slot must meet
    /// its contract. Pass whole views from one immutable snapshot.
    pub fn evaluate(
        &self,
        mut facts: Facts<'_>,
        views: &[&[u8]],
        budget: usize,
        pair_budget: u64,
    ) -> Result<bool, Error> {
        if self.steps > budget {
            return Err(VmError::BudgetExceeded.into());
        }
        if self.needs.pairs > pair_budget {
            return Err(Error::PairBudgetExceeded);
        }

        self.needs.scalar.check(&facts)?;
        admit(self.rows, self.needs.bytes, views)?;

        let mut source = Source::Evaluate { views, locals: &[] };
        run_with(self.code, &mut facts, |s, op, arg| source.step(s, op, arg)).map(|(b, _)| b)
    }
}

// Compare actual lengths in the contract's units. Never narrow a
// declared maximum to the host's possibly smaller pointer width.
fn length(view: &[u8]) -> Result<u64, Error> {
    u64::try_from(view.len()).map_err(|_| Error::LengthMismatch)
}

// Pop only references. A 16-byte view has no implicit conversion to ID.
fn pop(stack: &mut Stack) -> Result<u8, Error> {
    match stack.pop()? {
        Value::Bytes(i) => Ok(i),
        _ => Err(VmError::TypeMismatch.into()),
    }
}

/// Marker 03 adds at most 32 bindings of each kind. Look here first
/// so that even a padded input table cannot replace a local value.
pub(super) fn local<T: Copy>(locals: &[(u8, T)], i: u8) -> Option<T> {
    locals.iter().find(|(slot, _)| *slot == i).map(|&(_, x)| x)
}

// Use the same address resolution for a split's source and a body load.
// At validation a missing local must be declared by a contract. At run
// time only those host addresses have passed the length checks.
pub(super) fn bound(rows: &[u8], locals: &[(u8, Contract)], i: u8) -> Result<Contract, Error> {
    local(locals, i)
        .or_else(|| lookup(rows, i))
        .ok_or(Error::UndeclaredSlot)
}

pub(super) fn view<'a>(
    views: &[&'a [u8]],
    locals: &[(u8, &'a [u8])],
    i: u8,
) -> Result<&'a [u8], VmError> {
    local(locals, i).map_or_else(|| read(views, i), Ok)
}

/// Both runs push the same slot indices. The first reads only bounds,
/// the second reads only the immutable views checked at admission.
pub(super) enum Source<'a> {
    Validate {
        rows: &'a [u8],
        pairs: &'a mut u64,
        locals: &'a [(u8, Contract)],
    },
    Evaluate {
        views: &'a [&'a [u8]],
        locals: &'a [(u8, &'a [u8])],
    },
}

impl Source<'_> {
    pub(super) fn step(&mut self, stack: &mut Stack, op: u8, arg: u8) -> Result<Value, Error> {
        match (op, arg) {
            (16, i) => {
                if let Self::Validate { rows, locals, .. } = self {
                    bound(rows, locals, i)?;
                }
                Ok(Value::Bytes(i))
            }
            (17, 0) => {
                let i = pop(stack)?;
                Ok(Value::Word(match self {
                    Self::Validate { .. } => 0,
                    Self::Evaluate { views, locals } => length(view(views, locals, i)?)?,
                }))
            }
            (18, 0) => {
                let j = pop(stack)?;
                let i = pop(stack)?;
                let equal = match self {
                    Self::Validate {
                        rows,
                        pairs,
                        locals,
                    } => {
                        // Unequal lengths cost no pairs. Equal lengths
                        // fit both bounds, hence their minimum suffices.
                        let x = bound(rows, locals, i)?;
                        let y = bound(rows, locals, j)?;
                        let cost = x.limit().min(y.limit());
                        **pairs = pairs.checked_add(cost).ok_or(Error::PairOverflow)?;
                        false
                    }
                    Self::Evaluate { views, locals } => {
                        let x = view(views, locals, i)?;
                        let y = view(views, locals, j)?;
                        x.len() == y.len() && x == y
                    }
                };
                Ok(Value::Flag(equal))
            }
            _ => Err(VmError::InvalidOperand.into()),
        }
    }
}

#[cfg(kani)]
mod proofs;
