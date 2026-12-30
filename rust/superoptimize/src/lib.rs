#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(feature = "derive", doc = include_str!("../README.md"))]
#![cfg_attr(
    not(feature = "derive"),
    doc = "Search for an integer rewrite and check its certificate. Enable the default `derive` feature for the Rust attribute."
)]

pub use superoptimize_core::*;

/// The macro checks the active cfg branch against Cargo's destination
/// triple. The two can disagree even when every visible cfg matches.
#[doc(hidden)]
#[cfg(feature = "derive")]
pub const __MEASURED_TARGET: Option<Target> = include!(concat!(env!("OUT_DIR"), "/profile.rs"));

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
/// This filter cannot certify the final executable. The attribute
/// uses a retained function pointer and `#[inline(never)]` on free
/// functions to discourage specialization by the caller.
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size, constant_time)]
/// #[inline(always)]
/// fn difference(x: i32, y: i32) -> i32 { x.saturating_sub(y) }
/// ```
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
/// Macro hygiene can give two different parameters the same spelling.
/// A syntactic match would turn `4 - 9` into `9 - 4` on targets that
/// replace subtraction. Reject the reversed operands on every target.
///
/// ```compile_fail,E0308
/// use superoptimize::superoptimize;
/// macro_rules! reversed {
///     ($rhs:ident) => {
///         #[superoptimize(size)]
///         fn difference(x: i32, $rhs: i32) -> i32 { $rhs.saturating_sub(x) }
///     };
/// }
/// reversed!(x);
/// ```
///
/// The widened product type-checks even when it squares one operand.
///
/// ```compile_fail,E0308
/// use superoptimize::superoptimize;
/// macro_rules! square {
///     ($rhs:ident) => {
///         #[superoptimize(size)]
///         fn product(x: i32, $rhs: i32) -> i32 {
///             let q = (i64::from(x) * i64::from(x)) >> 31;
///             i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
///         }
///     };
/// }
/// square!(x);
/// ```
///
/// Even a unary receiver might denote another item with the same name.
///
/// ```compile_fail,E0308
/// use superoptimize::superoptimize;
/// fn x() -> i32 { 1 }
/// trait Other { fn saturating_neg(self) -> i32; }
/// impl<F: FnOnce() -> i32> Other for F {
///     fn saturating_neg(self) -> i32 { -self() }
/// }
/// macro_rules! unary {
///     ($arg:ident) => {
///         #[superoptimize(size)]
///         fn negate($arg: i32) -> i32 { x.saturating_neg() }
///     };
/// }
/// unary!(x);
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
