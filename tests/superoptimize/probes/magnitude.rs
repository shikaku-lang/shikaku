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

/// Thumbv8-M Main can predicate this subtraction on overflow. Force a
/// request even on unmeasured targets so CI can check the diagnostic.
#[cfg(probe_unmeasured)]
#[superoptimize(speed, constant_time)]
pub fn unmeasured_subtract(x: i32, y: i32) -> i32 {
    x.saturating_sub(y)
}

/// A public input can disclose its value but cannot authorize an unknown
/// trace. Shifts check their certificates inside the shift count.
#[cfg(probe_unmeasured)]
#[superoptimize(size, constant_time)]
pub fn unmeasured_shift(#[public] x: i32) -> i32 {
    (x >> 1) >> 2
}

/// Exercise constant-time requests on the targets with modeled traces.
/// Leave the portable probes available on other development hosts.
#[cfg(superoptimize_measured)]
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

    /// A public zero must not specialize the secret subtraction into
    /// conditional control flow. Check the linked call on Thumb-1.
    pub fn subtract_zero(y: i32) -> i32 {
        subtract_left_public(0, y)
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
                assert_eq!(subtract_zero(y), 0_i32.saturating_sub(y));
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

// Force both unary corrections even when the source is cheaper.
include!(concat!(env!("OUT_DIR"), "/unary.rs"));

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
