//! Does the request fit? Feed the same byte counts to the Rust and Wasm
//! tests, including 90 + 10 = 100 and the first sum above a full word.

/// Enumerate the three slots of `entry fits` independently. Cross the
/// sign bit as well as the word boundary to catch signed comparisons.
pub fn for_each(mut check: impl FnMut([u64; 3], bool)) {
    let counts = [
        0,
        1,
        2,
        9,
        10,
        11,
        90,
        99,
        100,
        101,
        i64::MAX as u64,
        1 << 63,
        u64::MAX - 1,
        u64::MAX,
    ];
    for used in counts {
        for request in counts {
            // Widen both inputs first. Even 2 * (2^64 - 1) fits in
            // 65 bits, so we can ask the original question directly
            // without using the compiler's window identity.
            let total = u128::from(used) + u128::from(request);
            for limit in counts {
                check([used, request, limit], total <= u128::from(limit));
            }
        }
    }
}
