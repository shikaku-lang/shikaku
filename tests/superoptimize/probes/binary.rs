//! Measure each two-input candidate independently of the selected code.
//! With x = i32::MAX and y = 1 the wrapped sum is negative. The same
//! low word also represents a valid input of i32::MIN when scaled by one.
//! Either correction therefore needs a separate overflow mask.

// Compile all three sum corrections and all three scaling strategies
// even when a different implementation wins on this target.
include!(concat!(env!("OUT_DIR"), "/binary.rs"));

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
