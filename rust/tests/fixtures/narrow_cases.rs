//! Does 15 + 1 fit a limit of 16? Yes, but the same total supplied
//! as 16 + 0 has an invalid first counter. Check both the value and
//! the shape of the three raw words from `entry fits` in narrow.shk.

/// Compare the Rust VM, generated Rust, and Wasm with the same oracle.
/// Each four-bit counter has 16 values, and the five-bit limit has 32.
/// Include the first invalid word and the largest word in each slot.
pub fn for_each(mut check: impl FnMut([u64; 3], bool)) {
    for used in (0..=16).chain([u64::MAX]) {
        for request in (0..=16).chain([u64::MAX]) {
            // Two arbitrary host words can need 65 bits. Widen before
            // adding so the oracle is total even on malformed triples.
            let sum = u128::from(used) + u128::from(request);
            for limit in (0..=32).chain([u64::MAX]) {
                let valid = used < 16 && request < 16 && limit < 32;
                check([used, request, limit], valid && sum <= u128::from(limit));
            }
        }
    }
}
