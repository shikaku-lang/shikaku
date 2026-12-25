//! Borrow a bytecode program and its input tables for one C call.
//!
//! For a grant made at tick 10 for 30 ticks, pass three words
//! `[10, 30, 39]` and a budget of four. Only a successful evaluation
//! can set the result's `allowed` byte. The checked-in header is
//! generated from this module; see [FFI.md](https://github.com/shikaku-lang/shikaku/blob/main/rust/FFI.md).

use crate::{Error, Facts, MAX_PROGRAM_BYTES, Program};
use core::slice;

#[cfg(test)]
mod tests;

/// C interface version, independent of the bytecode format.
pub const SHIKAKU_ABI_VERSION: u32 = 1;

/// The operation completed. For evaluation, also check allowed.
pub const SHIKAKU_OK: u32 = 0;
/// A required pointer is null or misaligned, or a table exceeds 256 entries.
pub const SHIKAKU_INVALID_ARGUMENT: u32 = 1;
/// An input flag is neither 0 nor 1.
pub const SHIKAKU_INVALID_FLAG: u32 = 2;
/// Missing or unrecognized program header.
pub const SHIKAKU_INVALID_HEADER: u32 = 3;
/// More than 10,244 bytes including the header, or more than 1,024 instructions.
pub const SHIKAKU_TOO_LONG: u32 = 4;
/// The last instruction lacks an operand or literal bytes.
pub const SHIKAKU_TRUNCATED_INSTRUCTION: u32 = 5;
/// Unknown opcode.
pub const SHIKAKU_UNKNOWN_OPCODE: u32 = 6;
/// Noncanonical instruction operand.
pub const SHIKAKU_INVALID_OPERAND: u32 = 7;
/// More than 32 live values.
pub const SHIKAKU_STACK_OVERFLOW: u32 = 8;
/// Too few operands.
pub const SHIKAKU_STACK_UNDERFLOW: u32 = 9;
/// Wrong operand or result type.
pub const SHIKAKU_TYPE_MISMATCH: u32 = 10;
/// The final stack does not have exactly one value.
pub const SHIKAKU_INVALID_RESULT: u32 = 11;
/// Insufficient instruction budget.
pub const SHIKAKU_BUDGET_EXCEEDED: u32 = 12;
/// A required input is missing.
pub const SHIKAKU_MISSING_INPUT: u32 = 13;

/// Borrowed inputs. Counts are in elements, not bytes. A zero count
/// permits a null pointer. Each table holds at most 256 entries.
#[repr(C)]
pub struct ShikakuFacts {
    /// One byte per flag, exactly 0 or 1.
    pub flags: *const u8,
    /// Number of flags.
    pub flag_count: usize,
    /// Naturally aligned, native-endian words.
    pub words: *const u64,
    /// Number of words.
    pub word_count: usize,
    /// Contiguous 16-byte IDs in slot order, with no padding.
    pub ids: *const u8,
    /// Number of IDs, NOT the length of the byte array.
    pub id_count: usize,
}

/// Validation result. All counts are zero on error.
#[derive(Default)]
#[repr(C)]
pub struct ShikakuRequirements {
    /// SHIKAKU_OK or an error code.
    pub status: u32,
    /// Minimum successful instruction budget.
    pub instruction_count: usize,
    /// Minimum number of flags.
    pub flag_count: usize,
    /// Minimum number of words.
    pub word_count: usize,
    /// Minimum number of 16-byte IDs.
    pub id_count: usize,
    /// Peak stack depth in values.
    pub stack_depth: usize,
}

/// Authorize only when status == SHIKAKU_OK and allowed == 1.
/// Returning a struct prevents using a nonzero error as a true result.
#[repr(C)]
pub struct ShikakuDecision {
    /// SHIKAKU_OK for either policy answer, or an error code.
    pub status: u32,
    /// Exactly 1 for allow. Always 0 on denial or error.
    pub allowed: u8,
}

// Keep the ABI independent of Rust enum layout and variant order.
// Adding a VM error requires choosing its public code explicitly.
fn status(error: Error) -> u32 {
    match error {
        Error::InvalidHeader => SHIKAKU_INVALID_HEADER,
        Error::TooLong => SHIKAKU_TOO_LONG,
        Error::TruncatedInstruction => SHIKAKU_TRUNCATED_INSTRUCTION,
        Error::UnknownOpcode => SHIKAKU_UNKNOWN_OPCODE,
        Error::InvalidOperand => SHIKAKU_INVALID_OPERAND,
        Error::StackOverflow => SHIKAKU_STACK_OVERFLOW,
        Error::StackUnderflow => SHIKAKU_STACK_UNDERFLOW,
        Error::TypeMismatch => SHIKAKU_TYPE_MISMATCH,
        Error::InvalidResult => SHIKAKU_INVALID_RESULT,
        Error::BudgetExceeded => SHIKAKU_BUDGET_EXCEEDED,
        Error::MissingInput => SHIKAKU_MISSING_INPUT,
    }
}

// All exported names are reserved by this ABI. Link only one provider.

/// Compare with SHIKAKU_ABI_VERSION before using the other functions.
#[unsafe(no_mangle)]
pub extern "C" fn shikaku_abi_version() -> u32 {
    SHIKAKU_ABI_VERSION
}

/// Validate the complete program without reading any facts. No pointer
/// is retained. Pass the length in bytes.
///
/// # Safety
/// Nonempty, nonnull input must name initialized bytes in one live
/// allocation, readable and unchanged until this function returns.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn shikaku_validate(code: *const u8, len: usize) -> ShikakuRequirements {
    // SAFETY: The caller provides the bytecode for this call only.
    match unsafe { program(code, len) } {
        Ok(p) => {
            let shape = p.requirements();
            ShikakuRequirements {
                status: SHIKAKU_OK,
                instruction_count: p.instruction_count(),
                flag_count: shape.flags,
                word_count: shape.words,
                id_count: shape.ids,
                stack_depth: shape.stack_depth,
            }
        }
        Err(status) => ShikakuRequirements {
            status,
            ..ShikakuRequirements::default()
        },
    }
}

/// Validate len bytes and evaluate once. No pointers are retained.
/// Validation and the instruction budget check precede reading facts.
///
/// # Safety
/// Initialize every pointer and count. Each nonempty, nonnull buffer
/// must contain the specified number of initialized elements in one
/// live allocation, readable and unchanged for the call. Supply 16
/// bytes per ID. Misaligned word pointers are rejected before use.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn shikaku_evaluate(
    code: *const u8,
    len: usize,
    facts: ShikakuFacts,
    budget: usize,
) -> ShikakuDecision {
    // SAFETY: The caller lends all four buffers for this call.
    match unsafe { evaluate(code, len, facts, budget) } {
        Ok(allowed) => ShikakuDecision {
            status: SHIKAKU_OK,
            allowed: u8::from(allowed),
        },
        Err(status) => ShikakuDecision { status, allowed: 0 },
    }
}

// SAFETY: The caller must meet shikaku_validate's buffer contract for
// the entire borrow. The byte bound allows for wide literal payloads.
unsafe fn program<'a>(code: *const u8, len: usize) -> Result<Program<'a>, u32> {
    if len > MAX_PROGRAM_BYTES {
        return Err(SHIKAKU_TOO_LONG);
    }
    // SAFETY: At most 10,244 bytes. The caller provides their storage.
    Program::validate(unsafe { borrow(code, len)? }).map_err(status)
}

// SAFETY: The caller must meet shikaku_evaluate's buffer contract.
unsafe fn evaluate(
    code: *const u8,
    len: usize,
    raw: ShikakuFacts,
    budget: usize,
) -> Result<bool, u32> {
    // SAFETY: Program borrows only the caller's bytecode for this call.
    let p = unsafe { program(code, len)? };
    if p.instruction_count() > budget {
        return Err(SHIKAKU_BUDGET_EXCEEDED);
    }

    // The largest slot is 255. Bound all counts before constructing
    // slices. Even the largest table then occupies only 256 * 16 bytes.
    const SLOTS: usize = u8::MAX as usize + 1;
    if raw.flag_count > SLOTS || raw.word_count > SLOTS || raw.id_count > SLOTS {
        return Err(SHIKAKU_INVALID_ARGUMENT);
    }

    // SAFETY: The caller supplies the bounded buffers until return.
    // A 16-byte array has byte alignment and no padding. Its length
    // counts IDs directly, so no caller-controlled multiplication occurs.
    let (bytes, words, ids) = unsafe {
        (
            borrow(raw.flags, raw.flag_count)?,
            borrow(raw.words, raw.word_count)?,
            borrow(raw.ids.cast::<[u8; 16]>(), raw.id_count)?,
        )
    };

    // Rust bool has only two valid representations. Decode as bytes
    // first and expose only the supplied prefix: absent is not false.
    let mut storage = [false; SLOTS];
    let flags = storage
        .get_mut(..bytes.len())
        .ok_or(SHIKAKU_INVALID_ARGUMENT)?;
    for (flag, byte) in flags.iter_mut().zip(bytes) {
        *flag = match byte {
            0 => false,
            1 => true,
            _ => return Err(SHIKAKU_INVALID_FLAG),
        };
    }

    p.evaluate(Facts { flags, words, ids }, budget)
        .map_err(status)
}

// SAFETY: For a nonempty, nonnull, aligned buffer the caller guarantees
// len initialized Ts in a single live allocation, readable and immutable
// for 'a, with total byte length at most isize::MAX and no address wrap.
unsafe fn borrow<'a, T>(ptr: *const T, len: usize) -> Result<&'a [T], u32> {
    // Rust requires a nonnull, aligned pointer even for an empty slice.
    // Produce a real empty slice without using the foreign pointer.
    if len == 0 {
        return Ok(&[]);
    }
    if ptr.is_null() || !ptr.is_aligned() {
        return Err(SHIKAKU_INVALID_ARGUMENT);
    }
    // SAFETY: Null and alignment checked above; the caller establishes
    // the allocation, initialization, lifetime, and size requirements.
    Ok(unsafe { slice::from_raw_parts(ptr, len) })
}
