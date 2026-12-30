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
#[cfg(superoptimize_measured)]
pub(super) use signed;

signed!(product15_baseline, i16, 15, [none], [], []);
signed!(product15_size, i16, 15, [size], [], []);
signed!(product15_speed, i16, 15, [speed], [], []);
signed!(product31_baseline, i32, 31, [none], [], []);
signed!(product31_size, i32, 31, [size], [], []);
signed!(product31_speed, i32, 31, [speed], [], []);

// Force both corrections at each width. A signed product can only
// overflow at MIN times -1, where complementing MIN gives MAX.
include!(concat!(env!("OUT_DIR"), "/product.rs"));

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
