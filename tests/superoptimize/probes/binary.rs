//! Measure each two-input candidate independently of the selected code.
//! With x = i32::MAX and y = 1 the wrapped sum is negative. The same
//! low word also represents a valid input of i32::MIN when scaled by one.
//! Either correction therefore needs a separate overflow mask.

/// A sum overflows precisely when its sign differs from both inputs.
/// Broadcast this bit to select the correction in every bit position.
pub fn sum_xor(x: i32, y: i32) -> i32 {
    let z = x.wrapping_add(y);
    let m = ((x ^ z) & (y ^ z)) >> 31;
    z ^ (m & (z ^ (z >> 31) ^ i32::MIN))
}

/// On overflow the low word has the wrong sign. A negative low word
/// needs MAX and a nonnegative one needs MIN. Blend the two sources
/// under complementary masks to let the compiler select an endpoint.
pub fn sum_blend(x: i32, y: i32) -> i32 {
    let z = x.wrapping_add(y);
    let m = ((x ^ z) & (y ^ z)) >> 31;
    (z & !m) ^ (m & ((z >> 31) ^ i32::MIN))
}

/// A signed 33-bit result has only copies of its sign in the upper
/// 32 bits. A mismatch with bit 31 means the low word needs correction.
#[inline(always)]
fn narrow(q: i64) -> i32 {
    let [a, b, c, d, e, f, g, h] = q.to_le_bytes();
    let z = i32::from_le_bytes([a, b, c, d]);
    let m = i32::from_le_bytes([e, f, g, h]) ^ (z >> 31);
    z ^ (m & (z ^ (z >> 31) ^ i32::MIN))
}

/// Armv7-M predicates both corrections based on a wrapping sum.
/// Widen before adding to retain bit 32 for a branch-free mask.
pub fn sum_wide(x: i32, y: i32) -> i32 {
    narrow(i64::from(x) + i64::from(y))
}

/// The product needs 40 signed bits. Discard seven before clipping.
pub fn scale_xor(x: i32, factor: u8) -> i32 {
    narrow((i64::from(x) * i64::from(factor)) >> 7)
}

/// The high part contributes an integer after rescaling because
/// 256 / 128 = 2. Only the low byte can contribute a fraction.
pub fn scale_split(x: i32, factor: u8) -> i32 {
    let high = (x >> 8) * i32::from(factor);
    let low = (x & 255) * i32::from(factor);
    narrow(2 * i64::from(high) + i64::from(low >> 7))
}

/// RV32I lacks multiplication. Starting at zero, each average adds
/// either x or zero and divides by two, rounding down. Thus a set
/// bit i contributes x * 2^i / 128 before rounding. Bit 7 contributes
/// x when set, so only the final sum can overflow.
pub fn scale_halves(x: i32, factor: u8) -> i32 {
    let mut part = 0_i32;
    let mut bit = 1_u8;
    while bit != 128 {
        let term = x & -i32::from(factor & bit != 0);
        part = (term & part).wrapping_add((term ^ part) >> 1);
        bit <<= 1;
    }
    sum_xor(x & -i32::from(factor >> 7), part)
}

#[test]
fn compare_candidates_with_the_source() {
    for x in super::INPUTS {
        for y in super::INPUTS {
            let expected = super::add_baseline(x, y);
            assert_eq!(sum_xor(x, y), expected);
            assert_eq!(sum_blend(x, y), expected);
            assert_eq!(sum_wide(x, y), expected);
        }
        // The two signs and all 256 remainders exercise the split even
        // on hosts whose compiler can multiply full words directly.
        for factor in 0..=u8::MAX {
            for low in 0..256 {
                let word = (x & !255) | low;
                let expected = super::scale_baseline(word, factor);
                assert_eq!(scale_xor(word, factor), expected);
                assert_eq!(scale_split(word, factor), expected);
                assert_eq!(scale_halves(word, factor), expected);
            }
        }
    }
}
