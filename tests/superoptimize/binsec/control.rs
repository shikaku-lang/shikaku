//! Can two inputs give the same result and still take different paths?
//! Try `i32::MIN` and `i32::MAX`. Both return `i32::MAX`, but only the first
//! takes the saturation path. BINSEC varies the secret argument and checks
//! whether the control flow can change.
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
