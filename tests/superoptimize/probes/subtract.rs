//! Which way of selecting the endpoint survives instruction selection?
//! MAX - (-1) wraps to MIN. The sign of that difference is necessary
//! to pick MAX, but its sign alone cannot tell us to correct it.

use super::superoptimize;

#[superoptimize(none)]
pub fn subtract_baseline(x: i32, y: i32) -> i32 {
    x.saturating_sub(y)
}

#[superoptimize(size)]
pub const fn subtract_size(x: i32, y: i32) -> i32 {
    x.saturating_sub(y)
}

/// If x and y have different signs and the difference changes the sign
/// of x, the mask is all ones. Flip just the bits that need changing.
pub fn difference_xor(x: i32, y: i32) -> i32 {
    let z = x.wrapping_sub(y);
    let m = ((x ^ z) & (x ^ y)) >> 31;
    z ^ (m & (z ^ (z >> 31) ^ i32::MIN))
}

/// On pi32v2, grouping the last two XOR operands together lets LLVM
/// predicate the selection. Keep this as a control for the fixed trace.
pub fn difference_regrouped(x: i32, y: i32) -> i32 {
    let z = x.wrapping_sub(y);
    let m = ((x ^ z) & (x ^ y)) >> 31;
    let endpoint = (z >> 31) ^ i32::MIN;
    z ^ (m & (z ^ endpoint))
}

/// Either keep all of z or select all of the endpoint.
pub fn difference_blend(x: i32, y: i32) -> i32 {
    let z = x.wrapping_sub(y);
    let m = ((x ^ z) & (x ^ y)) >> 31;
    (z & !m) ^ (m & ((z >> 31) ^ i32::MIN))
}

/// Subtract before narrowing so bit 32 retains the true sign.
pub fn difference_wide(x: i32, y: i32) -> i32 {
    let q = i64::from(x) - i64::from(y);
    let [a, b, c, d, e, f, g, h] = q.to_le_bytes();
    let z = i32::from_le_bytes([a, b, c, d]);
    let m = i32::from_le_bytes([e, f, g, h]) ^ (z >> 31);
    z ^ (m & (z ^ (z >> 31) ^ i32::MIN))
}

#[test]
fn differences() {
    const MAX: i32 = subtract_size(-1, i32::MIN);
    assert_eq!(MAX, i32::MAX);
    for x in super::INPUTS {
        for y in super::INPUTS {
            let expected = subtract_baseline(x, y);
            assert_eq!(subtract_size(x, y), expected);
            assert_eq!(difference_xor(x, y), expected);
            assert_eq!(difference_regrouped(x, y), expected);
            assert_eq!(difference_blend(x, y), expected);
            assert_eq!(difference_wide(x, y), expected);
        }
    }
}
