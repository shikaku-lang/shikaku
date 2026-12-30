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

include!(concat!(env!("OUT_DIR"), "/subtract.rs"));

/// A separate control outside the search. Grouping the last two
/// XOR operands together can let LLVM predicate the selection.
pub fn difference_regrouped(x: i32, y: i32) -> i32 {
    let z = x.wrapping_sub(y);
    let m = ((y ^ x) & (x ^ z)) >> 31;
    let endpoint = (z >> 31) ^ i32::MIN;
    z ^ (m & (z ^ endpoint))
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
