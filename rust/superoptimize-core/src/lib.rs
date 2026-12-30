#![doc = include_str!("../README.md")]
#![no_std]
#![forbid(unsafe_code)]

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "Only tests inspect the shift bytecode")
)]
mod checker;
mod policy;
mod search;

pub use search::{Optimizer, targets};
pub use shikaku::Error;

/// A measured target profile. Each profile fixes the compiler configuration,
/// instruction costs, and observations used by the search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// i686 with SSE2.
    X86,
    /// x86-64.
    X86_64,
    /// Armv7-A in A32 mode.
    Arm,
    /// Little-endian AArch64.
    Aarch64,
    /// Armv6-M (Thumb-1).
    Thumbv6m,
    /// Armv7-M (Thumb-2).
    Thumbv7m,
    /// Armv7E-M (Thumb-2).
    Thumbv7em,
    /// RV32I without hardware multiplication.
    Rv32i,
    /// RV32IMAC.
    Rv32imac,
    /// RV64GC.
    Rv64gc,
    /// pi32v2.
    Pi32v2,
}

/// The cost to minimize. Equal costs retain the first admitted recipe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Goal {
    /// Minimize the encoded byte count.
    Size,
    /// Minimize static instruction count, a proxy for execution time.
    Speed,
}

/// A recognized expression on signed 32-bit integers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    /// Saturating absolute value.
    Magnitude,
    /// Saturating negation.
    Negation,
    /// Saturating addition.
    Sum,
    /// Saturating subtraction of the second operand from the first.
    Difference,
    /// Multiply by a byte, divide by 128 rounding down, and saturate.
    Scale,
    /// Multiply by an i16, divide by 2^15 rounding down, and saturate.
    Product15,
    /// Multiply by an i32, divide by 2^31 rounding down, and saturate.
    Product31,
    /// Two consecutive arithmetic right shifts on the same word.
    Shift {
        /// Inner Rust shift count in 1..=31.
        first: u8,
        /// Outer Rust shift count in 1..=31.
        second: u8,
    },
}

/// A proposed implementation. Its meaning depends on the requested
/// operation. Use [`Request::verify`] to check it against a target profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Recipe {
    /// Keep the original expression.
    Original,
    /// Apply a masked XOR correction to the wrapped result.
    Xor,
    /// Apply an additive correction to a wrapping magnitude or negation.
    Add,
    /// Select the wrapped or saturated value with complementary masks.
    Blend,
    /// Compute a scaled product using two narrower products.
    Split,
    /// Widen before adding or subtracting and compare the high word with the sign mask.
    Wide,
    /// Scale using signed averages and a saturating addition or subtraction.
    Halve,
    /// Effective count in 1..=32. At 32 the modeled instruction also
    /// shifts the sign bit into carry. Rust can observe only the result
    /// word, for which a shift by 31 gives the same sign fill.
    Shift(u8),
}

/// An optimization problem. Every field is public compile-time information.
/// The optimizer never receives the values of the function arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    /// Expression to preserve.
    pub operation: Operation,
    /// Measured cost to minimize.
    pub goal: Goal,
    /// Require a known trace that reveals nothing about secret arguments
    /// through the modeled branches, predication, or memory addresses.
    pub constant_time: bool,
    /// True if **all** operands are public. Each modeled input-dependent
    /// trace for a binary operation can reveal information about either input.
    pub public_input: bool,
}
