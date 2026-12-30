//! What happens when a signed fractional multiplier is exactly -1?
//! At MIN the exact result is one past MAX. Every other input fits.
//! Keep the same reference expression in all the attributed probes.

use super::superoptimize;

macro_rules! signed {
    ($name:ident, $ty:ident, $shift:tt, [$($options:tt)*], [$($left:tt)*], [$($right:tt)*]) => {
        #[superoptimize($($options)*)]
        pub fn $name($($left)* x: i32, $($right)* factor: $ty) -> i32 {
            let q = (i64::from(x) * i64::from(factor)) >> $shift;
            i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("clamped")
        }
    };
}
pub(super) use signed;

signed!(product15_baseline, i16, 15, [none], [], []);
signed!(product15_size, i16, 15, [size], [], []);
signed!(product15_speed, i16, 15, [speed], [], []);
signed!(product31_baseline, i32, 31, [none], [], []);
signed!(product31_size, i32, 31, [size], [], []);
signed!(product31_speed, i32, 31, [speed], [], []);

/// Compare the high word with the sign extension of the low word.
/// The only mismatch is +2^31. Complement its low word to get MAX.
#[inline(always)]
fn correct(q: i64) -> i32 {
    let [a, b, c, d, e, f, g, h] = q.to_le_bytes();
    let low = i32::from_le_bytes([a, b, c, d]);
    let high = i32::from_le_bytes([e, f, g, h]);
    low ^ (high ^ (low >> 31))
}

pub fn product15_xor(x: i32, y: i16) -> i32 {
    correct((i64::from(x) * i64::from(y)) >> 15)
}

pub fn product31_xor(x: i32, y: i32) -> i32 {
    correct((i64::from(x) * i64::from(y)) >> 31)
}

/// Each low bit selects x or zero. Averaging halves the contribution
/// of all preceding bits. A final subtraction accounts for the sign.
#[inline(always)]
fn halves(x: i32, mut y: i32) -> i32 {
    let mut part = 0_i32;
    let mut bit = 1_i32;
    while bit != i32::MIN {
        let term = x & -(y & 1);
        part = (term & part).wrapping_add((term ^ part) >> 1);
        bit = bit.rotate_left(1);
        y >>= 1;
    }
    super::subtract::difference_xor(part, x & y)
}

pub fn product15_halves(x: i32, y: i16) -> i32 {
    halves(x, i32::from(y) << 16)
}

pub fn product31_halves(x: i32, y: i32) -> i32 {
    halves(x, y)
}

#[test]
fn every_signed_halfword_on_boundaries() {
    for x in super::INPUTS {
        for y in i16::MIN..=i16::MAX {
            let expected = product15_baseline(x, y);
            assert_eq!(product15_xor(x, y), expected);
            assert_eq!(product15_halves(x, y), expected);
            assert_eq!(product15_size(x, y), expected);
            assert_eq!(product15_speed(x, y), expected);

            // Shifting a halfword coefficient by 16 represents the
            // very same rational number with 31 fractional bits.
            assert_eq!(product31_xor(x, i32::from(y) << 16), expected);
        }
        for y in super::INPUTS {
            let expected = product31_baseline(x, y);
            assert_eq!(product31_xor(x, y), expected);
            assert_eq!(product31_halves(x, y), expected);
            assert_eq!(product31_size(x, y), expected);
            assert_eq!(product31_speed(x, y), expected);
        }
    }
}
