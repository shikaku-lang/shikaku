#![cfg(feature = "derive")]

//! What is the saturating opposite of the smallest signed integer?
//! Widen before negating so the oracle represents the exact opposite.
use superoptimize::superoptimize;

#[superoptimize(size)]
const fn negate(x: i32) -> i32 {
    x.saturating_neg()
}

#[superoptimize(speed)]
fn fast(n: i32) -> i32 {
    n.saturating_neg()
}

#[test]
fn only_the_negative_endpoint_needs_saturation() {
    const NEGATED_MIN: i32 = negate(i32::MIN);
    assert_eq!(NEGATED_MIN, i32::MAX);
    let functions: [fn(i32) -> i32; 2] = [negate, fast];

    // Check both sides of zero and both ends of the signed range.
    // A mask using only the result's sign would corrupt positive inputs.
    for delta in 0..=65_535 {
        for x in [i32::MIN + delta, -delta, delta, i32::MAX - delta] {
            let exact = (-i64::from(x)).min(i64::from(i32::MAX));
            assert_eq!(functions.map(|f| i64::from(f(x))), [exact; 2]);
        }
    }
}

#[cfg(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
))]
#[test]
fn disclosure_changes_only_the_search() {
    #[superoptimize(size, constant_time)]
    const fn secret(mask: i32) -> i32 {
        mask.saturating_neg()
    }

    #[superoptimize(speed, constant_time)]
    fn public(#[public] value: i32) -> i32 {
        value.saturating_neg()
    }

    const MAX: i32 = secret(i32::MIN);
    assert_eq!(MAX, i32::MAX);
    for x in [i32::MIN, i32::MIN + 1, -1, 0, 1, 1 << 30, i32::MAX] {
        assert_eq!(secret(x), x.saturating_neg());
        assert_eq!(public(x), secret(x));
    }
}
