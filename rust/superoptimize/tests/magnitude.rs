#![cfg(feature = "derive")]

//! Check the attribute on a const function and a runtime function with
//! the same signature. Keep the arithmetic oracle wider than the input.
use superoptimize::superoptimize;

#[superoptimize(size)]
const fn magnitude(x: i32) -> i32 {
    x.saturating_abs()
}

#[superoptimize(speed)]
fn fast(value: i32) -> i32 {
    value.saturating_abs()
}

#[test]
fn handles_the_only_unrepresentable_magnitude() {
    const MAX: i32 = magnitude(i32::MIN);
    assert_eq!(MAX, i32::MAX);
    let functions: [fn(i32) -> i32; 2] = [magnitude, fast];
    // Sample both sides of zero and each endpoint. These ranges stay
    // within i32 even in debug builds with overflow checking enabled.
    for delta in 0..=65_535 {
        for x in [i32::MIN + delta, -delta, delta, i32::MAX - delta] {
            let exact = i64::from(x).abs().min(i64::from(i32::MAX));
            assert_eq!(functions.map(|f| i64::from(f(x))), [exact; 2]);
        }
    }
}
