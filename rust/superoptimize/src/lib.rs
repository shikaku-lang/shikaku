#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(feature = "derive", doc = include_str!("../README.md"))]
#![cfg_attr(
    not(feature = "derive"),
    doc = "Search for an integer rewrite and check its certificate. Enable the default `derive` feature for the Rust attribute."
)]

pub use superoptimize_core::*;

#[cfg(feature = "derive")]
/// Search a finite family of equivalent integer expressions. Accept
/// saturating magnitude, negation, addition, subtraction, two signed
/// shifts, and the fixed-point products in the crate documentation.
/// Minimize modeled bytes with `size` or static instructions with
/// `speed`. Use `none` as a control.
///
/// **Experimental. Do not use in production, especially for cryptography.**
///
/// `constant_time` filters candidates by the trace model in the crate
/// documentation. Every parameter is secret unless marked `#[public]`.
/// This filter cannot certify the final executable.
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(none, constant_time)]
/// fn half(x: i32) -> i32 { (x >> 7) >> 1 }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(speed)]
/// fn magnitude(#[public] x: i32) -> i32 { x.saturating_abs() }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size, constant_time)]
/// fn duplicate(#[public] #[public] x: i32) -> i32 { x.saturating_abs() }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn invalid(x: i32) -> i32 { (x >> 32) >> 1 }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(speed)]
/// fn truncates(x: i32) -> i32 { (x / 128) >> 1 }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn zero(x: i32) -> i32 { (x >> 0) >> 1 }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn offset(x: i32) -> i32 { (x + 1).saturating_neg() }
/// ```
///
/// A repeated operand, reversed subtraction, a different shift, or a
/// narrower output range changes the computation.
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn reversed(x: i32, y: i32) -> i32 { y.saturating_sub(x) }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn duplicate(x: i32, y: i32) -> i32 { x.saturating_add(x) }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(speed, constant_time)]
/// fn duplicate(x: i32, #[public] #[public] y: i32) -> i32 { x.saturating_add(y) }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn wrong_scale(x: i32, y: u8) -> i32 {
///     let q = (i64::from(x) * i64::from(y)) >> 6;
///     i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
/// }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn rectified(x: i32, y: u8) -> i32 {
///     let q = (i64::from(x) * i64::from(y)) >> 7;
///     i32::try_from(q.clamp(0, i64::from(i32::MAX))).expect("fits")
/// }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[allow(non_camel_case_types)]
/// type u8 = u16;
/// #[superoptimize(size)]
/// fn wider(x: i32, y: u8) -> i32 {
///     let q = (i64::from(x) * i64::from(y)) >> 7;
///     i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
/// }
/// ```
///
/// The shift must agree with the coefficient's actual width. Both of
/// these functions can overflow at many points besides MIN times MIN.
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn wrong_shift(x: i32, y: i32) -> i32 {
///     let q = (i64::from(x) * i64::from(y)) >> 15;
///     i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
/// }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[allow(non_camel_case_types)]
/// type i16 = i32;
/// #[superoptimize(size)]
/// fn wider_coefficient(x: i32, y: i16) -> i32 {
///     let q = (i64::from(x) * i64::from(y)) >> 15;
///     i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
/// }
/// ```
///
/// A name can shadow a primitive type, even in a path through `core`.
/// A logical shift by 31 followed by one more shift would return zero.
/// Replacing it with a single shift by 31 can return one.
///
/// ```compile_fail
/// extern crate self as core;
/// #[allow(non_camel_case_types)]
/// pub mod primitive { pub type i32 = u32; }
/// use primitive::i32;
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn unsigned(x: i32) -> i32 { (x >> 31) >> 1 }
/// ```
pub use superoptimize_derive::superoptimize;
