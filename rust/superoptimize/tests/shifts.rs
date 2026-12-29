#![cfg(feature = "derive")]

//! Keep one function-pointer signature across all three modes.
use superoptimize::superoptimize;

#[superoptimize(size)]
fn rescale(product: i32) -> i32 {
    (product >> 15) >> 8
}

#[superoptimize(speed)]
const fn sign_mask(x: i32) -> i32 {
    (x >> 31) >> 1
}

#[superoptimize(none)]
fn truncate(product: i32) -> i32 {
    product / (1 << 23)
}

#[test]
fn preserves_signed_floor_and_signature() {
    let functions: [fn(i32) -> i32; 3] = [rescale, sign_mask, truncate];
    let unit = 1 << 23;
    for x in [
        i32::MIN,
        -unit - 1,
        -unit,
        -1,
        0,
        1,
        unit - 1,
        unit,
        1 << 30,
        i32::MAX,
    ] {
        assert_eq!(
            functions.map(|f| f(x)),
            [x.div_euclid(unit), if x < 0 { -1 } else { 0 }, x / unit]
        );
    }
    const SIGN: i32 = sign_mask(-1);
    assert_eq!(SIGN, -1);
}

#[test]
fn rescaling_keeps_the_intermediate_wide() {
    // Multiplying two values with 15 fractional bits produces 30.
    // At the positive endpoint, the two stages produce 32768 and 128.
    // Narrowing to i16 or i8 at those points would lose the sign.
    let scale = |x: i16, y: i16| rescale(i32::from(x) * i32::from(y));
    assert_eq!(scale(i16::MIN, i16::MIN), 128);
    assert_eq!(scale(i16::MIN, i16::MAX), -128);
    assert_eq!(scale(i16::MAX, i16::MAX), 127);

    // One step below an exact negative multiple rounds down.
    assert_eq!(scale(i16::MIN, 256), -1);
    assert_eq!(scale(i16::MIN, 257), -2);
}

macro_rules! shifts {
    ($a:literal, $b:literal) => {
        #[superoptimize(size)]
        fn generated(x: i32) -> i32 {
            (x >> $a) >> $b
        }
    };
}

shifts!(31, 31);

#[superoptimize(speed)]
fn adjacent(x: i32) -> i32 {
    x >> 15 >> 8
}

#[test]
fn accepts_macro_arguments_and_left_associative_shifts() {
    for x in [i32::MIN, -1, 0, 1, i32::MAX] {
        assert_eq!(generated(x), (x >> 31) >> 31);
        assert_eq!(adjacent(x), rescale(x));
    }
}
