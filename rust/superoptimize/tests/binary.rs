//! Check both binary operations against integer arithmetic with headroom.
//! In particular, calibration at 128 must preserve even the two extrema.

use superoptimize::superoptimize;

#[superoptimize(size)]
const fn sum(left: i32, right: i32) -> i32 {
    left.saturating_add(right)
}

#[superoptimize(speed)]
fn mix(x: i32, y: i32) -> i32 {
    x.saturating_add(y)
}

#[superoptimize(size)]
fn scale(count: i32, level: u8) -> i32 {
    let shifted = (i64::from(count) * i64::from(level)) >> 7;
    i32::try_from(shifted.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("clamped to i32")
}

#[superoptimize(speed)]
fn rescale(x: i32, y: u8) -> i32 {
    let q = (i64::from(x) * i64::from(y)) >> 7;
    i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
}

/// Choose the nearest rail when the exact result exceeds the output range.
fn clip(n: i64) -> i32 {
    i32::try_from(n).unwrap_or(if n < 0 { i32::MIN } else { i32::MAX })
}

#[test]
fn clipping_depends_on_both_operands() {
    const MAX: i32 = sum(i32::MAX, 1);
    assert_eq!(MAX, i32::MAX);
    let sums: [fn(i32, i32) -> i32; 2] = [sum, mix];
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
    for level in 1..=u8::MAX {
        // A scaled magnitude of 2^31 requires |x| * level = 2^38.
        // Probe both sides of that boundary and both input endpoints,
        // since a gain below one puts the boundary out of reach.
        let edge = (1_i64 << 38) / i64::from(level);
        for center in [i64::from(i32::MIN), -edge, 0, edge, i64::from(i32::MAX)] {
            for delta in -256..=256 {
                let Ok(x) = i32::try_from(center + delta) else {
                    continue;
                };
                let exact = (i64::from(x) * i64::from(level)).div_euclid(128);
                assert_eq!(scales.map(|f| f(x, level)), [clip(exact); 2]);
            }
        }
    }
}
