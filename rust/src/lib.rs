//! Run a compiled authorization policy inside a Rust application.
//!
//! A **predicate** answers a yes/no question about one set of inputs. The
//! [Lean compiler] turns a policy (`.shk`) into v0.2 bytecode (`.shkc`). This
//! `no_std` crate runs those bytes without an allocator or a Lean runtime.
//! The host chooses the policy, samples the inputs, and enforces the answer.
//!
//! # Is a grant still live?
//!
//! [The grant policy] reads three words in order. A grant made at tick 10
//! for 30 ticks includes tick 10. Which is the last tick it covers?
//!
//! ```
//! use shikaku::{Error, Facts, Program};
//!
//! // In an application these bytes could come from include_bytes!("grant.shkc").
//! let bytes = [b'S', b'H', b'K', 1, 2, 0, 2, 1, 2, 2, 12, 0];
//! let grant = Program::validate(&bytes)?;
//! assert_eq!(grant.requirements().words, 3);
//! assert_eq!(grant.instruction_count(), 4);
//!
//! // Reuse the program. Each call borrows its own clock sample.
//! for (now, expected) in [(9, false), (10, true), (39, true), (40, false)] {
//!     let facts = Facts {
//!         words: &[10, 30, now],
//!         ..Facts::default()
//!     };
//!     assert_eq!(grant.evaluate(facts, 4)?, expected);
//! }
//! # Ok::<(), Error>(())
//! ```
//!
//! At tick 39 the grant is 29 ticks old. At tick 40 it has used all 30.
//! The first four bytes identify the format. The next three pairs load
//! `words[0]`, `words[1]`, and `words[2]` onto a stack. The last pair,
//! `12, 0`, replaces those three numbers with the answer.
//!
//! # Integrating a policy
//!
//! 1. Pick a trusted program. [Validation](Program::validate) checks that
//!    the instructions fit together. A policy that always allows also passes.
//! 2. Match the program's [slot assignments] to your data. [`Requirements`]
//!    tells you how much space to supply. Only the host knows which clock
//!    a particular word represents.
//! 3. On each decision, build fresh [`Facts`] and [evaluate](Program::evaluate)
//!    within your instruction limit. Grant access only on `Ok(true)`. Keep
//!    `Ok(false)` distinct from [`Error`] for reporting and testing.
//!
//! The [status host] checks twice because a grant can be revoked between
//! accepting a request and sending its reply. For a fixed policy you can
//! also [generate a Rust function or check it with Kani]. The [proof guide]
//! distinguishes the Lean model, Rust tests, and fixed-program comparison.
//!
//! Enable `ffi` for the [C interface]. Add `std` only when the final
//! library should link the standard runtime, for example on a desktop.
//!
//! [C interface]: https://github.com/shikaku-lang/shikaku/blob/main/rust/FFI.md
//! [Lean compiler]: https://github.com/shikaku-lang/shikaku/blob/main/lean/Main.lean
//! [The grant policy]: https://github.com/shikaku-lang/shikaku/blob/main/examples/grant.shk
//! [slot assignments]: https://github.com/shikaku-lang/shikaku/blob/main/docs/DESIGN.md#shellguard-bindings
//! [status host]: https://github.com/shikaku-lang/shikaku/blob/main/rust/examples/status.rs
//! [generate a Rust function or check it with Kani]: https://github.com/shikaku-lang/shikaku/blob/main/docs/THREE-WAYS.md
//! [proof guide]: https://github.com/shikaku-lang/shikaku/blob/main/docs/LEAN.md
//!
//! Programs that compare whole byte strings use [`bytes::Program`].
//! For programs that destructure them, [`patterns::Program`] checks each
//! pattern and binds its fields before the first Boolean operation.
//!
//! With the optional `verify` feature, `shikaku::assert_agrees!` checks
//! a Rust function on every recognized input of a small, fixed-width
//! bit pattern. See the [MIDI walkthrough](https://github.com/shikaku-lang/shikaku/blob/main/docs/BINARY.md#does-this-message-start-a-note).

#![no_std]
#![cfg_attr(not(feature = "ffi"), forbid(unsafe_code))]
#![cfg_attr(feature = "ffi", deny(unsafe_code))]
#![deny(unsafe_op_in_unsafe_fn)]
#![deny(missing_docs)]

#[cfg(feature = "std")]
extern crate std;

#[cfg(feature = "ffi")]
#[allow(unsafe_code)]
pub mod ffi;

use core::fmt;

/// Maximum number of instructions, independent of the caller's budget.
pub const MAX_INSTRUCTIONS: usize = 1024;

pub mod bytes;
pub mod patterns;

#[cfg(feature = "verify")]
mod agreement;
#[cfg(feature = "verify")]
pub use agreement::{Agreement, AgreementError};
#[cfg(feature = "verify")]
pub use shikaku_derive::{agreement, assert_agrees};

/// Scalar program limit including the four-byte header. A wide literal is the
/// longest instruction: two bytes of opcode and operand, then eight
/// bytes for the word. Shorter instructions still count toward the
/// independent limit of [`MAX_INSTRUCTIONS`] steps.
pub const MAX_PROGRAM_BYTES: usize = 4 + 10 * MAX_INSTRUCTIONS;

/// Maximum number of values simultaneously on the operand stack.
pub const MAX_STACK_DEPTH: usize = 32;

/// Immutable input tables, each addressed independently by an 8-bit index.
///
/// For example, `flag:0` and `word:0` read the first elements of different
/// slices. Source names disappear during compilation. Swapping two words
/// can change the answer without causing a type error. Use one snapshot
/// for the whole decision and expose only inputs the policy may read.
///
/// The default has three empty tables. A table may be empty if the
/// program never loads from it. Otherwise [`Program::evaluate`] rejects
/// the empty table before execution with [`Error::MissingInput`].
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
///
/// A slice must reach the largest referenced index, even if intermediate
/// elements are unused. Reading slot 255 twice still needs 256 elements.
/// An unused table needs zero. Stack depth counts live values across all
/// three types, independently of the number of distinct inputs.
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

impl Requirements {
    // Every scalar load has a fixed index. Sufficient prefixes cover
    // even inactive arms and stay borrowed throughout the invocation.
    fn check(&self, facts: &Facts<'_>) -> Result<(), Error> {
        if facts.flags.len() < self.flags
            || facts.words.len() < self.words
            || facts.ids.len() < self.ids
        {
            return Err(Error::MissingInput);
        }
        Ok(())
    }
}

/// A validated view of a complete Shikaku v0.2 bytecode program.
///
/// The program borrows the original bytes for `'a`. Keep them alive across
/// calls to [`evaluate`](Self::evaluate). Each call uses a fresh stack and
/// may borrow much shorter-lived input tables.
#[derive(Clone, Copy, Debug)]
pub struct Program<'a> {
    code: &'a [u8],
    instructions: usize,
    requirements: Requirements,
}

impl<'a> Program<'a> {
    /// Check the header, instruction encoding, size limits, and stack types.
    ///
    /// Validation makes one pass without real inputs. It records the table
    /// lengths and peak stack depth for [`requirements`](Self::requirements).
    ///
    /// # Errors
    ///
    /// Returns an [`Error`] if the bytes fail to describe a complete program
    /// within both limits that leaves exactly one Boolean on the stack.
    pub fn validate(bytes: &'a [u8]) -> Result<Self, Error> {
        // Check the byte bound before walking the stream. Both instruction
        // widths are even. Reject a spare byte so it cannot disappear at
        // the end of the loop that reads opcode and operand pairs.
        let code = bytes.strip_prefix(b"SHK\x01").ok_or(Error::InvalidHeader)?;
        if bytes.len() > MAX_PROGRAM_BYTES {
            return Err(Error::TooLong);
        }
        if code.len() % 2 != 0 {
            return Err(Error::TruncatedInstruction);
        }

        // Replace every input by a value of the right type. For example,
        // comparing two zero words leaves a flag just as comparing two
        // real words would. No instruction branches on that flag, so the
        // next operator sees the same stack types in either run. See
        // step_erase and validation_iff in lean/Shikaku/Validation.lean.
        let mut requirements = Requirements::default();
        let (_, instructions) = run(code, &mut requirements)?;
        Ok(Self {
            code,
            instructions,
            requirements,
        })
    }

    /// Return the requirements computed at validation, without reading facts.
    pub fn requirements(&self) -> Requirements {
        self.requirements
    }

    /// Exact cost of a successful evaluation, in instructions.
    ///
    /// A wide literal and a short one each cost one instruction. The
    /// count says nothing about CPU cycles or time spent preparing facts.
    pub fn instruction_count(&self) -> usize {
        self.instructions
    }

    /// Check the budget and table lengths before executing any instruction.
    /// Then run the entire predicate, including both operands of Boolean
    /// connectives.
    ///
    /// # Errors
    ///
    /// [`Error::BudgetExceeded`] takes precedence over [`Error::MissingInput`].
    /// A false left operand cannot hide a missing right operand. Both
    /// contribute to the requirements calculated during validation.
    ///
    /// ```
    /// use shikaku::{Error, Facts, Program};
    ///
    /// // false AND flag:0
    /// let p = Program::validate(&[b'S', b'H', b'K', 1, 0, 0, 1, 0, 6, 0])?;
    /// assert_eq!(p.evaluate(Facts::default(), 2), Err(Error::BudgetExceeded));
    /// assert_eq!(p.evaluate(Facts::default(), 3), Err(Error::MissingInput));
    ///
    /// let complete = Facts { flags: &[true], ..Facts::default() };
    /// assert_eq!(p.evaluate(complete, 3), Ok(false));
    /// # Ok::<(), Error>(())
    /// ```
    pub fn evaluate(&self, mut facts: Facts<'_>, budget: usize) -> Result<bool, Error> {
        if self.instruction_count() > budget {
            return Err(Error::BudgetExceeded);
        }

        self.requirements.check(&facts)?;
        run(self.code, &mut facts).map(|(answer, _)| answer)
    }
}

/// Validation and evaluation failures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// Missing magic or unsupported bytecode marker.
    InvalidHeader,
    /// The program exceeds the byte or instruction limit.
    TooLong,
    /// The last instruction is missing an operand or literal bytes.
    TruncatedInstruction,
    /// The opcode has no v0.2 definition.
    UnknownOpcode,
    /// A noncanonical literal, invalid selector, or nonzero reserved operand.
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
            Self::InvalidHeader => "invalid Shikaku v0.2 bytecode header",
            Self::TooLong => "program exceeds byte or instruction limit",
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

/// The source checker has already distinguished jobs from windows.
/// These tags retain just the distinctions a bytecode operator needs.
#[derive(Clone, Copy)]
enum Value {
    Flag(bool),
    Word(u64),
    Id([u8; 16]),
    // Keep just an index. The invocation owns all borrowed views.
    Bytes(u8),
}

/// Only `slots[..len]` is live, with the newest value at the right.
/// Lean's `Stack` lists that same value first. Moving `len` back by one
/// implements the list's head/tail split without moving the other slots.
struct Stack {
    slots: [Value; MAX_STACK_DEPTH],
    len: usize,
}

impl Stack {
    fn push(&mut self, value: Value) -> Result<(), Error> {
        // A successful lookup implies len < 32. Check the increment
        // explicitly too, so overflow has no panic path even before
        // the compiler establishes that implication.
        let next = self.len.checked_add(1).ok_or(Error::StackOverflow)?;
        *self.slots.get_mut(self.len).ok_or(Error::StackOverflow)? = value;
        self.len = next;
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

/// Supply operands to the same instruction loop in two ways. During
/// validation, each load records a table bound and returns a stand-in.
/// During evaluation the table lengths have already been checked.
/// Keep each load checked as well, even if called in isolation.
trait Inputs {
    fn flag(&mut self, index: u8) -> Result<bool, Error>;
    fn word(&mut self, index: u8) -> Result<u64, Error>;
    fn id(&mut self, index: u8) -> Result<[u8; 16], Error>;
    fn pushed(&mut self, _depth: usize) {}
}

impl Inputs for Requirements {
    // A load at i needs a prefix of length i + 1. Take the maximum over
    // all loads in this table, widening first so 255 + 1 fits.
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

/// Execute the already framed body. Compare `step` in
/// `lean/Shikaku/Compiler.lean` and the opcode table in `docs/GRAMMAR.md`.
/// After each instruction the stack holds the values of completed
/// subexpressions that a later operator still needs to consume.
fn run(code: &[u8], inputs: &mut impl Inputs) -> Result<(bool, usize), Error> {
    // Marker 01 has no contract table. Reject even a length operation
    // on an empty stack as an unknown opcode, as earlier readers do.
    run_with(code, inputs, |_, _, _| Err(Error::UnknownOpcode))
}

/// All formats count the original instructions, including each byte
/// load. Markers 02 and 03 also supply byte operations. Their additional
/// errors stay outside the scalar API and C interface.
fn run_with<E: From<Error>>(
    mut code: &[u8],
    inputs: &mut impl Inputs,
    mut byte_step: impl FnMut(&mut Stack, u8, u8) -> Result<Value, E>,
) -> Result<(bool, usize), E> {
    let mut stack = Stack {
        slots: [Value::Flag(false); MAX_STACK_DEPTH],
        len: 0,
    };

    // Each step consumes a pair and possibly one eight-byte payload.
    // Count instructions here because byte length alone no longer gives
    // their number. The limit also bounds the increment below.
    let mut count = 0;
    while let Some((&[op, arg], rest)) = code.split_first_chunk::<2>() {
        if count == MAX_INSTRUCTIONS {
            return Err(Error::TooLong.into());
        }
        // Byte operations always consume one pair. Each pushes one
        // result, so record the depth here just as in the scalar step.
        if matches!(op, 16..=18) {
            let value = byte_step(&mut stack, op, arg)?;
            stack.push(value)?;
            inputs.pushed(stack.len);
            code = rest;
        } else {
            code = step(&mut stack, inputs, op, arg, rest)?;
        }
        count += 1;
    }

    Ok((finish(stack)?, count))
}

// Separate one transition from the loop so that Kani can start with
// arbitrary live values, without generating an instruction prefix.
fn step<'a>(
    stack: &mut Stack,
    inputs: &mut impl Inputs,
    op: u8,
    arg: u8,
    mut rest: &'a [u8],
) -> Result<&'a [u8], Error> {
    // The first five opcodes introduce leaves of the expression.
    // A load interprets arg as a table index. A literal uses it as
    // the value itself, so only 0 and 1 encode Boolean literals.
    let value = match (op, arg) {
        (0, 0 | 1) => Value::Flag(arg == 1),
        (1, i) => Value::Flag(inputs.flag(i)?),
        (2, i) => Value::Word(inputs.word(i)?),
        (3, i) => Value::Id(inputs.id(i)?),
        (4, n) => Value::Word(u64::from(n)),

        // Both subexpressions have already run. Pop both flags
        // before applying Rust's short-circuiting operators.
        (5, 0) => Value::Flag(!stack.flag()?),
        (6 | 7, 0) => {
            let rhs = stack.flag()?;
            let lhs = stack.flag()?;
            Value::Flag(if op == 6 { lhs && rhs } else { lhs || rhs })
        }

        // The compiler emits left, right, operator. Reading the top
        // first therefore gives the right operand. Reversing them
        // would preserve equality but invert an order comparison.
        (8 | 10 | 11, 0) => {
            let rhs = stack.word()?;
            let lhs = stack.word()?;
            Value::Flag(match op {
                8 => lhs == rhs,
                10 => lhs < rhs,
                _ => lhs <= rhs,
            })
        }

        // IDs have equality alone. Keep them opaque even if their
        // bytes happen to represent an integer on this host.
        (9, 0) => {
            let (Value::Id(rhs), Value::Id(lhs)) = (stack.pop()?, stack.pop()?) else {
                return Err(Error::TypeMismatch);
            };
            Value::Flag(lhs == rhs)
        }

        (12, 0) => {
            // The top of the stack is the last argument of within.
            // All three quantities use the same unit, such as ticks or bytes.
            let now = stack.word()?;
            let width = stack.word()?;
            let start = stack.word()?;

            // We want start <= now < start + width. Before the start,
            // checked_sub returns None. Otherwise subtract start from
            // both sides of now < start + width to get age < width.
            // The age fits even if the endpoint exceeds u64::MAX.
            // See validAt64_eq in lean/Shikaku/Time.lean for the
            // corresponding Lean law.
            Value::Flag(now.checked_sub(start).is_some_and(|age| age < width))
        }

        (13, 0..=2) => {
            // Compare a + b with c in the same units. For a quota,
            // the limit is on top of the request and the amount used.
            let c = stack.word()?;
            let b = stack.word()?;
            let a = stack.word()?;

            // If c < a, even a zero request makes all three tests
            // false. Otherwise subtract a from both sides. The remaining
            // allowance fits in a word even when a + b needs 65 bits.
            Value::Flag(c.checked_sub(a).is_some_and(|remaining| match arg {
                0 => b == remaining,
                1 => b < remaining,
                _ => b <= remaining,
            }))
        }

        (14, 0) => {
            // The eight payload bytes are data, never instructions.
            // Values below 256 already have an encoding with opcode 4.
            let (bytes, tail) = rest
                .split_first_chunk::<8>()
                .ok_or(Error::TruncatedInstruction)?;
            let word = u64::from_le_bytes(*bytes);
            if word <= u64::from(u8::MAX) {
                return Err(Error::InvalidOperand);
            }
            rest = tail;
            Value::Word(word)
        }

        (15, 0 | 1) => {
            // The intersection keeps exactly the requested bits present
            // in the first word. An empty request is contained in every
            // word but intersects none.
            let requested = stack.word()?;
            let common = stack.word()? & requested;
            Value::Flag(if arg == 0 {
                common == requested
            } else {
                common != 0
            })
        }

        // Distinguish a known opcode with a noncanonical operand
        // from an instruction outside this version of the format.
        (0..=15, _) => return Err(Error::InvalidOperand),
        _ => return Err(Error::UnknownOpcode),
    };

    // Each instruction pops zero or more values and pushes exactly
    // one. A new peak can occur only after this push.
    stack.push(value)?;
    inputs.pushed(stack.len);
    Ok(rest)
}

fn finish(mut stack: Stack) -> Result<bool, Error> {
    // A lone word has the right depth but the wrong result type. Check
    // the depth first so an extra value cannot hide below a valid flag.
    if stack.len != 1 {
        return Err(Error::InvalidResult);
    }
    stack.flag()
}

#[cfg(kani)]
mod proofs;
