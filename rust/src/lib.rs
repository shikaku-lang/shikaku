//! Execute a straight-line Shikaku predicate over caller-supplied facts.
//!
//! Validate the bytecode once and reuse the borrowed program. When using it for
//! authorization, grant access only on `Ok(true)`. An error is not a decision.
//!
//! ```
//! use shikaku::{Facts, Program};
//!
//! // Load the current time and the deadline, then compare now < deadline.
//! let bytes = [b'S', b'H', b'K', 1, 2, 0, 2, 1, 10, 0];
//! let program = Program::validate(&bytes)?;
//! assert_eq!(program.requirements().words, 2);
//! let facts = Facts { words: &[12, 20], ..Facts::default() };
//! assert_eq!(program.evaluate(facts, 3), Ok(true));
//! # Ok::<(), shikaku::Error>(())
//! ```

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]

use core::fmt;

/// Maximum number of instructions, independent of the caller's budget.
pub const MAX_INSTRUCTIONS: usize = 1024;
/// Maximum number of values simultaneously on the operand stack.
pub const MAX_STACK_DEPTH: usize = 32;

/// Immutable input tables, each addressed independently by an 8-bit index.
/// The default has three empty tables. Reading a missing slot is an error.
#[derive(Clone, Copy, Default)]
pub struct Facts<'a> {
    /// Boolean facts.
    pub flags: &'a [bool],
    /// Unsigned quantities, such as timestamps in caller-defined units.
    pub words: &'a [u64],
    /// Opaque identifiers compared for equality. Do not use for secrets.
    pub ids: &'a [[u8; 16]],
}

/// Minimum input table lengths and peak operand depth for a complete run.
/// Lengths include any gaps: reading just slot 255 requires 256 elements.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Requirements {
    /// Number of elements needed in [`Facts::flags`].
    pub flags: usize,
    /// Number of elements needed in [`Facts::words`].
    pub words: usize,
    /// Number of elements needed in [`Facts::ids`].
    pub ids: usize,
    /// Maximum number of simultaneously live operand values.
    pub stack_depth: usize,
}

/// A validated view of a complete SHK v1 bytecode program.
#[derive(Clone, Copy, Debug)]
pub struct Program<'a> {
    code: &'a [u8],
    requirements: Requirements,
}

impl<'a> Program<'a> {
    /// Check the header, instruction encoding, size limits, and stack types.
    /// This cannot check whether the caller will supply all referenced facts.
    pub fn validate(bytes: &'a [u8]) -> Result<Self, Error> {
        let code = bytes.strip_prefix(b"SHK\x01").ok_or(Error::InvalidHeader)?;
        if code.len() > 2 * MAX_INSTRUCTIONS {
            return Err(Error::TooLong);
        }
        if code.len() % 2 != 0 {
            return Err(Error::TruncatedInstruction);
        }

        // All operators are total on their input types. There is no conditional
        // control flow, so representative values exercise every stack effect.
        let mut requirements = Requirements::default();
        run(code, &mut requirements)?;
        Ok(Self { code, requirements })
    }

    /// Return the requirements computed at validation, without reading facts.
    pub fn requirements(&self) -> Requirements {
        self.requirements
    }

    /// Exact cost of a successful evaluation, in instructions.
    pub fn instruction_count(&self) -> usize {
        self.code.len() / 2
    }

    /// Reject insufficient budgets before reading any inputs. Otherwise, run
    /// the entire predicate, including both operands of Boolean connectives.
    pub fn evaluate(&self, mut facts: Facts<'_>, budget: usize) -> Result<bool, Error> {
        if self.instruction_count() > budget {
            return Err(Error::BudgetExceeded);
        }
        run(self.code, &mut facts)
    }
}

/// Validation and evaluation failures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// Missing magic or unsupported version.
    InvalidHeader,
    /// The instruction stream exceeds the static size limit.
    TooLong,
    /// The last instruction is missing its operand.
    TruncatedInstruction,
    /// The opcode has no SHK v1 definition.
    UnknownOpcode,
    /// A Boolean literal is not 0 or 1, or a reserved operand is nonzero.
    InvalidOperand,
    /// The next push would exceed the stack depth limit.
    StackOverflow,
    /// An instruction needs more values than are available.
    StackUnderflow,
    /// An instruction or the final result has the wrong type.
    TypeMismatch,
    /// The final stack does not contain exactly one value.
    InvalidResult,
    /// The caller allowed fewer instructions than the program requires.
    BudgetExceeded,
    /// A referenced input is absent from its table.
    MissingInput,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidHeader => "invalid SHK v1 bytecode header",
            Self::TooLong => "program exceeds instruction limit",
            Self::TruncatedInstruction => "truncated instruction",
            Self::UnknownOpcode => "unknown opcode",
            Self::InvalidOperand => "invalid operand",
            Self::StackOverflow => "stack depth limit exceeded",
            Self::StackUnderflow => "insufficient operands",
            Self::TypeMismatch => "unexpected value type",
            Self::InvalidResult => "expected exactly one result",
            Self::BudgetExceeded => "insufficient instruction budget",
            Self::MissingInput => "missing input",
        })
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy)]
enum Value {
    Flag(bool),
    Word(u64),
    Id([u8; 16]),
}

struct Stack {
    slots: [Value; MAX_STACK_DEPTH],
    len: usize,
}

impl Stack {
    fn push(&mut self, value: Value) -> Result<(), Error> {
        *self.slots.get_mut(self.len).ok_or(Error::StackOverflow)? = value;
        self.len += 1;
        Ok(())
    }

    fn pop(&mut self) -> Result<Value, Error> {
        self.len = self.len.checked_sub(1).ok_or(Error::StackUnderflow)?;
        self.slots
            .get(self.len)
            .copied()
            .ok_or(Error::StackUnderflow)
    }

    fn flag(&mut self) -> Result<bool, Error> {
        match self.pop()? {
            Value::Flag(flag) => Ok(flag),
            _ => Err(Error::TypeMismatch),
        }
    }

    fn word(&mut self) -> Result<u64, Error> {
        match self.pop()? {
            Value::Word(word) => Ok(word),
            _ => Err(Error::TypeMismatch),
        }
    }
}

// Both passes execute the same instructions. Only validation records the
// resource bounds; evaluation must fail on an absent fact.
trait Inputs {
    fn flag(&mut self, index: u8) -> Result<bool, Error>;
    fn word(&mut self, index: u8) -> Result<u64, Error>;
    fn id(&mut self, index: u8) -> Result<[u8; 16], Error>;
    fn pushed(&mut self, _depth: usize) {}
}

impl Inputs for Requirements {
    fn flag(&mut self, index: u8) -> Result<bool, Error> {
        self.flags = self.flags.max(usize::from(index) + 1);
        Ok(false)
    }

    fn word(&mut self, index: u8) -> Result<u64, Error> {
        self.words = self.words.max(usize::from(index) + 1);
        Ok(0)
    }

    fn id(&mut self, index: u8) -> Result<[u8; 16], Error> {
        self.ids = self.ids.max(usize::from(index) + 1);
        Ok([0; 16])
    }

    fn pushed(&mut self, depth: usize) {
        self.stack_depth = self.stack_depth.max(depth);
    }
}

impl Inputs for Facts<'_> {
    fn flag(&mut self, index: u8) -> Result<bool, Error> {
        read(self.flags, index)
    }

    fn word(&mut self, index: u8) -> Result<u64, Error> {
        read(self.words, index)
    }

    fn id(&mut self, index: u8) -> Result<[u8; 16], Error> {
        read(self.ids, index)
    }
}

fn read<T: Copy>(table: &[T], index: u8) -> Result<T, Error> {
    table
        .get(usize::from(index))
        .copied()
        .ok_or(Error::MissingInput)
}

// Each instruction consumes an opcode and one operand byte and pushes one
// result. Binary operators pop the right operand first.
fn run(mut code: &[u8], inputs: &mut impl Inputs) -> Result<bool, Error> {
    let mut stack = Stack {
        slots: [Value::Flag(false); MAX_STACK_DEPTH],
        len: 0,
    };

    while let Some((&[op, arg], rest)) = code.split_first_chunk::<2>() {
        code = rest;
        let value = match (op, arg) {
            (0, 0 | 1) => Value::Flag(arg == 1),
            (1, i) => Value::Flag(inputs.flag(i)?),
            (2, i) => Value::Word(inputs.word(i)?),
            (3, i) => Value::Id(inputs.id(i)?),
            (4, n) => Value::Word(u64::from(n)),
            (5, 0) => Value::Flag(!stack.flag()?),
            (6 | 7, 0) => {
                let rhs = stack.flag()?;
                let lhs = stack.flag()?;
                Value::Flag(if op == 6 { lhs && rhs } else { lhs || rhs })
            }
            (8 | 10 | 11, 0) => {
                let rhs = stack.word()?;
                let lhs = stack.word()?;
                Value::Flag(match op {
                    8 => lhs == rhs,
                    10 => lhs < rhs,
                    _ => lhs <= rhs,
                })
            }
            (9, 0) => {
                let (Value::Id(rhs), Value::Id(lhs)) = (stack.pop()?, stack.pop()?) else {
                    return Err(Error::TypeMismatch);
                };
                Value::Flag(lhs == rhs)
            }
            (12, 0) => {
                // The half-open interval [start, start + width) may extend
                // past u64::MAX. Subtract instead: a negative age is outside,
                // and any nonnegative age fits in a word.
                let now = stack.word()?;
                let width = stack.word()?;
                let start = stack.word()?;
                Value::Flag(now.checked_sub(start).is_some_and(|age| age < width))
            }
            (0..=12, _) => return Err(Error::InvalidOperand),
            _ => return Err(Error::UnknownOpcode),
        };
        stack.push(value)?;
        inputs.pushed(stack.len);
    }

    if stack.len != 1 {
        return Err(Error::InvalidResult);
    }
    stack.flag()
}
