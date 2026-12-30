//! How cheaply can we saturate a signed result?
//!
//! Both `baseline(-7)` and `optimized(-7)` must return 7. At `i32::MIN`
//! even a wrapping absolute value is negative. Compare the machine code
//! each target emits for correcting that one input in [the probe guide](README.md).
#![no_std]
#![forbid(unsafe_code)]

use optimizer::superoptimize;

pub mod binary;
pub mod product;
pub mod subtract;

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

/// Keep the original sum next to the size winner.
#[superoptimize(none)]
pub fn add_baseline(x: i32, y: i32) -> i32 {
    x.saturating_add(y)
}

#[superoptimize(size)]
pub fn add_size(x: i32, y: i32) -> i32 {
    x.saturating_add(y)
}

/// The intermediate retains all 40 signed bits until rescaling.
#[superoptimize(none)]
pub fn scale_baseline(x: i32, factor: u8) -> i32 {
    let shifted = (i64::from(x) * i64::from(factor)) >> 7;
    i32::try_from(shifted.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("clamped to i32")
}

#[superoptimize(size)]
pub fn scale_size(x: i32, factor: u8) -> i32 {
    let shifted = (i64::from(x) * i64::from(factor)) >> 7;
    i32::try_from(shifted.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("clamped to i32")
}

/// Exercise constant-time requests on the targets with modeled traces.
/// Leave the portable probes available on other development hosts.
#[cfg(any(
    all(
        target_arch = "x86",
        target_os = "linux",
        target_env = "gnu",
        target_feature = "sse2"
    ),
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little"),
    all(
        target_arch = "arm",
        target_os = "none",
        target_endian = "little",
        target_abi = "eabi"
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
        any(
            all(target_feature = "a", target_feature = "m", target_feature = "c"),
            all(
                target_abi = "",
                not(any(target_feature = "a", target_feature = "m", target_feature = "c"))
            )
        ),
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
    ),
    target_arch = "pi32v2"
))]
pub mod traces {
    use super::*;

    // The public annotation changes only the disclosure policy. The
    // probe body and signed coefficient format stay identical.
    product::signed!(product15_ct, i16, 15, [size, constant_time], [], []);
    product::signed!(product15_left_public, i16, 15, [size, constant_time], [#[public]], []);
    product::signed!(product15_mixed, i16, 15, [size, constant_time], [], [#[public]]);
    product::signed!(product15_public, i16, 15, [size, constant_time], [#[public]], [#[public]]);
    product::signed!(product31_ct, i32, 31, [size, constant_time], [], []);
    product::signed!(product31_left_public, i32, 31, [size, constant_time], [#[public]], []);
    product::signed!(product31_mixed, i32, 31, [size, constant_time], [], [#[public]]);
    product::signed!(product31_public, i32, 31, [size, constant_time], [#[public]], [#[public]]);

    #[test]
    fn signed_products() {
        for x in INPUTS {
            for y in INPUTS {
                let expected = product::product31_baseline(x, y);
                for f in [
                    product31_ct,
                    product31_left_public,
                    product31_mixed,
                    product31_public,
                ] {
                    assert_eq!(f(x, y), expected);
                }
            }
            for y in [i16::MIN, i16::MIN + 1, -1, 0, 1, i16::MAX] {
                let expected = product::product15_baseline(x, y);
                for f in [
                    product15_ct,
                    product15_left_public,
                    product15_mixed,
                    product15_public,
                ] {
                    assert_eq!(f(x, y), expected);
                }
            }
        }
    }

    #[superoptimize(speed, constant_time)]
    pub fn subtract_ct(x: i32, y: i32) -> i32 {
        x.saturating_sub(y)
    }

    #[superoptimize(size, constant_time)]
    pub fn subtract_mixed(x: i32, #[public] y: i32) -> i32 {
        x.saturating_sub(y)
    }

    #[superoptimize(size, constant_time)]
    pub fn subtract_left_public(#[public] x: i32, y: i32) -> i32 {
        x.saturating_sub(y)
    }

    #[superoptimize(speed, constant_time)]
    pub fn subtract_public(#[public] x: i32, #[public] y: i32) -> i32 {
        x.saturating_sub(y)
    }

    // The RV32IMAC short blend can branch on overflow only when both
    // signs are public. The speed objective still keeps the original.
    #[superoptimize(size, constant_time)]
    pub fn difference_public_size(#[public] x: i32, #[public] y: i32) -> i32 {
        x.saturating_sub(y)
    }

    /// Each of these probes has two independent secret inputs.
    #[superoptimize(speed, constant_time)]
    pub fn add_ct(x: i32, y: i32) -> i32 {
        x.saturating_add(y)
    }

    #[superoptimize(size, constant_time)]
    pub fn scale_ct(x: i32, factor: u8) -> i32 {
        let shifted = (i64::from(x) * i64::from(factor)) >> 7;
        i32::try_from(shifted.clamp(i64::from(i32::MIN), i64::from(i32::MAX)))
            .expect("clamped to i32")
    }

    #[superoptimize(size, constant_time)]
    pub fn scale_x_public(#[public] x: i32, factor: u8) -> i32 {
        let shifted = (i64::from(x) * i64::from(factor)) >> 7;
        i32::try_from(shifted.clamp(i64::from(i32::MIN), i64::from(i32::MAX)))
            .expect("clamped to i32")
    }

    #[superoptimize(size, constant_time)]
    pub fn scale_factor_public(x: i32, #[public] factor: u8) -> i32 {
        let shifted = (i64::from(x) * i64::from(factor)) >> 7;
        i32::try_from(shifted.clamp(i64::from(i32::MIN), i64::from(i32::MAX)))
            .expect("clamped to i32")
    }

    #[superoptimize(size, constant_time)]
    pub fn scale_public(#[public] x: i32, #[public] factor: u8) -> i32 {
        let shifted = (i64::from(x) * i64::from(factor)) >> 7;
        i32::try_from(shifted.clamp(i64::from(i32::MIN), i64::from(i32::MAX)))
            .expect("clamped to i32")
    }

    /// A conditional sum can disclose both signs. Making only one
    /// operand public must still rule that implementation out.
    #[superoptimize(size, constant_time)]
    pub fn add_mixed(x: i32, #[public] y: i32) -> i32 {
        x.saturating_add(y)
    }

    #[superoptimize(size, constant_time)]
    pub fn add_left_public(#[public] x: i32, y: i32) -> i32 {
        x.saturating_add(y)
    }

    #[superoptimize(size, constant_time)]
    pub fn add_public(#[public] x: i32, #[public] y: i32) -> i32 {
        x.saturating_add(y)
    }

    /// Request a fixed trace for every supported target, including Thumbv7E-M.
    #[superoptimize(speed, constant_time)]
    pub fn negate_ct(x: i32) -> i32 {
        x.saturating_neg()
    }

    /// A public input may change the choice of recipe. Keep this probe
    /// separate so CI can check the compiled result for either policy.
    #[superoptimize(size, constant_time)]
    pub fn negate_public(#[public] x: i32) -> i32 {
        x.saturating_neg()
    }

    /// The measured A32 and Thumb-2 forms predicate magnitude, so only
    /// public inputs qualify. The pi32v2 magnitude trace is unknown.
    #[cfg(any(
        probe_rejection,
        not(any(
            target_arch = "pi32v2",
            all(target_arch = "arm", target_has_atomic = "32")
        ))
    ))]
    #[superoptimize(speed, constant_time)]
    pub fn magnitude_ct(x: i32) -> i32 {
        x.saturating_abs()
    }

    /// Compare the same search with the caller declaring the input public.
    #[cfg(not(target_arch = "pi32v2"))]
    #[superoptimize(speed, constant_time)]
    pub fn magnitude_public(#[public] x: i32) -> i32 {
        x.saturating_abs()
    }

    #[test]
    fn trace_boundary_inputs() {
        for x in INPUTS {
            assert_eq!(negate_ct(x), negate_baseline(x));
            assert_eq!(negate_public(x), negate_baseline(x));
            for y in INPUTS {
                let sum = add_baseline(x, y);
                assert_eq!(add_ct(x, y), sum);
                assert_eq!(add_mixed(x, y), sum);
                assert_eq!(add_left_public(x, y), sum);
                assert_eq!(add_public(x, y), sum);
                let difference = x.saturating_sub(y);
                assert_eq!(subtract_ct(x, y), difference);
                assert_eq!(subtract_mixed(x, y), difference);
                assert_eq!(subtract_left_public(x, y), difference);
                assert_eq!(subtract_public(x, y), difference);
                assert_eq!(difference_public_size(x, y), difference);
            }
            for factor in 0..=u8::MAX {
                let scaled = scale_baseline(x, factor);
                assert_eq!(scale_ct(x, factor), scaled);
                assert_eq!(scale_x_public(x, factor), scaled);
                assert_eq!(scale_factor_public(x, factor), scaled);
                assert_eq!(scale_public(x, factor), scaled);
            }
            #[cfg(not(any(
                target_arch = "pi32v2",
                all(target_arch = "arm", target_has_atomic = "32")
            )))]
            assert_eq!(magnitude_ct(x), baseline(x));
            #[cfg(not(target_arch = "pi32v2"))]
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

/// Negate a signed integer, saturating only the most negative input.
#[superoptimize(none)]
pub fn negate_baseline(x: i32) -> i32 {
    x.saturating_neg()
}

/// The cheapest implementation can differ across targets.
#[superoptimize(size)]
pub fn negate_size(x: i32) -> i32 {
    x.saturating_neg()
}

/// The sign bits of x and its wrapping negative agree at MIN and zero.
/// Only MIN has both sign bits set, so the mask complements MIN to MAX.
pub fn negate_xor(x: i32) -> i32 {
    let n = x.wrapping_neg();
    n ^ ((x & n) >> 31)
}

/// The same all-ones mask represents -1. MIN - 1 wraps to MAX.
pub fn negate_add(x: i32) -> i32 {
    let n = x.wrapping_neg();
    n.wrapping_add((x & n) >> 31)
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
        let inverse = negate_baseline(x);
        assert_eq!(negate_size(x), inverse);
        assert_eq!(negate_xor(x), inverse);
        assert_eq!(negate_add(x), inverse);
        for y in INPUTS {
            assert_eq!(add_size(x, y), add_baseline(x, y));
        }
        for factor in 0..=u8::MAX {
            assert_eq!(scale_size(x, factor), scale_baseline(x, factor));
        }
        assert_eq!(rescale(x), shift_pair(x));
        assert_eq!(sign_mask(x), x >> 31);
    }
}
