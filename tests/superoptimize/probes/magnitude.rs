//! Can the macro make a saturating magnitude smaller?
//!
//! Both `baseline(-7)` and `optimized(-7)` must return 7. At `i32::MIN`
//! even a wrapping absolute value is negative. Compare the machine code
//! each target emits for correcting that one input in [the probe guide](README.md).
#![no_std]
#![forbid(unsafe_code)]

use superoptimize::superoptimize;

/// The ordinary Rust implementation defines the required result at MIN.
#[superoptimize(none)]
pub fn baseline(x: i32) -> i32 {
    x.saturating_abs()
}

/// Keep the body identical so the attribute is the only difference.
#[superoptimize(size)]
pub fn optimized(x: i32) -> i32 {
    x.saturating_abs()
}

/// Exercise the trace model on each target that admits a magnitude.
/// Thumbv7E-M only admits public inputs because its correction uses predication.
#[cfg(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little"),
    all(
        target_arch = "arm",
        target_os = "none",
        target_endian = "little",
        target_abi = "eabi",
        not(target_has_atomic = "32")
    ),
    all(
        target_arch = "arm",
        target_os = "none",
        target_endian = "little",
        target_abi = "eabihf",
        target_has_atomic = "32",
        not(target_has_atomic = "64")
    ),
    all(
        target_arch = "riscv32",
        target_os = "none",
        target_endian = "little",
        target_feature = "a",
        target_feature = "m",
        target_feature = "c",
        not(any(target_feature = "d", target_feature = "f"))
    ),
    all(
        target_arch = "riscv64",
        target_os = "none",
        target_endian = "little",
        target_feature = "a",
        target_feature = "m",
        target_feature = "c",
        target_feature = "d",
        target_feature = "f"
    )
))]
pub mod traces {
    use super::*;

    /// With no parameter annotation, the search must treat the input as secret.
    #[cfg(not(all(target_arch = "arm", target_abi = "eabihf")))]
    #[superoptimize(speed, constant_time)]
    pub fn magnitude_ct(x: i32) -> i32 {
        x.saturating_abs()
    }

    /// Compare the same search with the caller declaring the input public.
    #[superoptimize(speed, constant_time)]
    pub fn magnitude_public(#[public] x: i32) -> i32 {
        x.saturating_abs()
    }

    #[test]
    fn trace_boundary_inputs() {
        for x in INPUTS {
            #[cfg(not(all(target_arch = "arm", target_abi = "eabihf")))]
            assert_eq!(magnitude_ct(x), baseline(x));
            assert_eq!(magnitude_public(x), baseline(x));
        }
    }
}

/// Only MIN has a negative wrapping magnitude. Replicating the sign bit
/// complements that one value to MAX and leaves all other values alone.
pub fn xor(x: i32) -> i32 {
    let y = x.wrapping_abs();
    y ^ (y >> 31)
}

/// The same sign mask represents -1 at MIN and zero elsewhere. Subtracting
/// one from MIN must wrap to MAX even with overflow checks enabled.
pub fn add(x: i32) -> i32 {
    let y = x.wrapping_abs();
    y.wrapping_add(y >> 31)
}

/// Two ordinary stages of fixed-point rescaling discard 23 bits in all.
#[superoptimize(none)]
pub fn shift_pair(product: i32) -> i32 {
    (product >> 15) >> 8
}

/// LLVM can already combine these shifts. Check the control case too.
#[superoptimize(size)]
pub fn rescale(product: i32) -> i32 {
    (product >> 15) >> 8
}

/// Shifting by 31 already fills the word with copies of its sign bit.
/// The last shift can change the machine carry, which Rust does not return.
#[superoptimize(speed)]
pub fn sign_mask(x: i32) -> i32 {
    (x >> 31) >> 1
}

#[cfg(test)]
const INPUTS: [i32; 7] = [i32::MIN, i32::MIN + 1, -1, 0, 1, 1 << 30, i32::MAX];

#[test]
fn boundary_inputs() {
    for x in INPUTS {
        let expected = baseline(x);
        assert_eq!(optimized(x), expected);
        assert_eq!(xor(x), expected);
        assert_eq!(add(x), expected);
        assert_eq!(rescale(x), shift_pair(x));
        assert_eq!(sign_mask(x), x >> 31);
    }
}
