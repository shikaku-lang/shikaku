//! Can two inputs give the same result and still take different paths?
//! Try `i32::MIN` and `i32::MAX`. Both return `i32::MAX`, but only the first
//! takes the saturation path. A second control varies a gain byte while
//! preserving the first argument. Each control must reveal a branch on its
//! own register so a missed secret cannot make the probes pass silently.
#![no_std]
#![forbid(unsafe_code)]

/// Compute the same magnitude as `magnitude_ct` with a deliberate leak.
pub fn branch(x: i32) -> i32 {
    // The magnitude of MIN is one greater than MAX. Keep this correction
    // behind an optimization barrier so LLVM has a reason to branch.
    if x == i32::MIN {
        core::hint::black_box(i32::MAX)
    } else {
        x.wrapping_abs()
    }
}

/// Preserve the sample for every gain byte, but take a different path
/// at zero gain. Only the low eight bits of the second argument matter.
pub fn level_branch(sample: i32, level: u8) -> i32 {
    if level == 0 {
        core::hint::black_box(sample)
    } else {
        sample
    }
}
