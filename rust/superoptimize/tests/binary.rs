#![cfg(feature = "derive")]

//! Compare addition and fractional products with exact i64 arithmetic.
//! A factor of 128 encodes one and must preserve both endpoints.

use superoptimize::superoptimize;

#[superoptimize(size)]
const fn sum(left: i32, right: i32) -> i32 {
    left.saturating_add(right)
}

#[superoptimize(speed)]
fn add(x: i32, y: i32) -> i32 {
    x.saturating_add(y)
}

#[superoptimize(size)]
fn scale(x: i32, factor: u8) -> i32 {
    let shifted = (i64::from(x) * i64::from(factor)) >> 7;
    i32::try_from(shifted.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("clamped to i32")
}

#[superoptimize(speed)]
fn rescale(x: i32, y: u8) -> i32 {
    let q = (i64::from(x) * i64::from(y)) >> 7;
    i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
}

/// Choose the nearest endpoint when the exact result exceeds the output range.
fn clip(n: i64) -> i32 {
    i32::try_from(n).unwrap_or(if n < 0 { i32::MIN } else { i32::MAX })
}

#[test]
fn clipping_depends_on_both_operands() {
    const MAX: i32 = sum(i32::MAX, 1);
    assert_eq!(MAX, i32::MAX);
    let sums: [fn(i32, i32) -> i32; 2] = [sum, add];
    let words = [
        i32::MIN,
        i32::MIN + 1,
        -(1 << 30),
        -1,
        0,
        1,
        1 << 30,
        i32::MAX - 1,
        i32::MAX,
    ];
    for x in words {
        for y in words {
            assert_eq!(
                sums.map(|f| f(x, y)),
                [clip(i64::from(x) + i64::from(y)); 2]
            );
        }
    }
}

#[test]
fn floor_before_clipping_at_both_limits() {
    assert_eq!(scale(-1, 64), -1);
    assert_eq!(scale(i32::MIN, 0), 0);
    let scales: [fn(i32, u8) -> i32; 2] = [scale, rescale];
    for factor in 1..=u8::MAX {
        // Before rounding, |x| * factor / 128 reaches 2^31 at 2^38 / factor.
        // Probe both sides of that boundary and both input endpoints,
        // since a multiplier below one puts the boundary out of reach.
        let edge = (1_i64 << 38) / i64::from(factor);
        for center in [i64::from(i32::MIN), -edge, 0, edge, i64::from(i32::MAX)] {
            for delta in -256..=256 {
                let Ok(x) = i32::try_from(center + delta) else {
                    continue;
                };
                let exact = (i64::from(x) * i64::from(factor)).div_euclid(128);
                assert_eq!(scales.map(|f| f(x, factor)), [clip(exact); 2]);
            }
        }
    }
}

#[superoptimize(size)]
fn product15(x: i32, y: i16) -> i32 {
    let q = (i64::from(x) * i64::from(y)) >> 15;
    i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
}

#[superoptimize(speed)]
fn product31(x: i32, y: i32) -> i32 {
    let q = (i64::from(x) * i64::from(y)) >> 31;
    i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
}

#[test]
fn signed_fractions_round_down_and_clip_only_the_positive_endpoint() {
    // MIN encodes -1. Only -MIN needs to saturate. Adjacent coefficients
    // must retain all low bits, even when their product is negative.
    for x in [i32::MIN, i32::MIN + 1, -3, -1, 0, 1, i32::MAX] {
        for y in [i16::MIN, i16::MIN + 1, -1, 0, 1, i16::MAX] {
            let exact = (i64::from(x) * i64::from(y)).div_euclid(1 << 15);
            assert_eq!(product15(x, y), clip(exact));
            assert_eq!(product31(x, i32::from(y) << 16), clip(exact));
        }
        for y in [i32::MIN, i32::MIN + 1, -1, 0, 1, i32::MAX] {
            let exact = (i64::from(x) * i64::from(y)).div_euclid(1 << 31);
            assert_eq!(product31(x, y), clip(exact));
        }
    }
}

// Distinct bindings may legitimately have the same spelling. Check
// before shadowing the first parameter with the widened product.
#[test]
fn hygienic_operands_in_parameter_order() {
    macro_rules! pair {
        ($rhs:ident) => {
            #[superoptimize(size)]
            const fn difference(x: i32, $rhs: i32) -> i32 {
                x.saturating_sub($rhs)
            }

            #[superoptimize(size)]
            fn product(x: i32, $rhs: i32) -> i32 {
                let x = (i64::from(x) * i64::from($rhs)) >> 31;
                i32::try_from(x.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
            }
        };
    }
    pair!(x);
    assert_eq!(difference(9, 4), 5);
    assert_eq!(product(i32::MIN, 1), -1);
}
