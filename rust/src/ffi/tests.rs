//! Check the raw buffer boundary under Miri. The C test separately
//! checks the generated declarations against the linked library.

use super::*;
use core::ptr;

fn empty() -> ShikakuFacts {
    ShikakuFacts {
        flags: ptr::null(),
        flag_count: 0,
        words: ptr::null(),
        word_count: 0,
        ids: ptr::null(),
        id_count: 0,
    }
}

#[test]
fn last_slots_and_exact_lengths() {
    // Require the last flag, compare two words across the signed
    // boundary, and check the last ID against the first one.
    let code = [
        b'S', b'H', b'K', 1, 1, 255, 2, 0, 2, 255, 10, 0, 6, 0, 3, 0, 3, 255, 9, 0, 6, 0,
    ];
    let flags = [1u8; 256];
    let mut words = [0u64; 256];
    words[255] = u64::MAX;
    let ids = [[0u8; 16]; 256];
    let check = |n| {
        let facts = ShikakuFacts {
            flags: flags.as_ptr(),
            flag_count: 256,
            words: words.as_ptr(),
            word_count: 256,
            ids: ids.as_ptr().cast(),
            id_count: n,
        };
        // SAFETY: All the arrays remain live and immutable for the
        // call. The two supplied lengths both fit the ID array.
        assert!(n <= ids.len());
        let d = unsafe { shikaku_evaluate(code.as_ptr(), code.len(), facts, 9) };
        (d.status, d.allowed)
    };
    assert_eq!(check(256), (SHIKAKU_OK, 1));
    assert_eq!(check(255), (SHIKAKU_MISSING_INPUT, 0));
}

#[test]
fn reject_bad_descriptors_before_borrowing() {
    // A constant true policy needs no tables. Malformed descriptors
    // are still errors, even when their contents would never be read.
    let code = [b'S', b'H', b'K', 1, 0, 1];
    let storage = [0u64; 2];
    let misaligned = storage.as_ptr().cast::<u8>().wrapping_add(1).cast();
    for facts in [
        ShikakuFacts {
            words: misaligned,
            word_count: 1,
            ..empty()
        },
        ShikakuFacts {
            id_count: usize::MAX,
            ..empty()
        },
        ShikakuFacts {
            word_count: 257,
            ..empty()
        },
        ShikakuFacts {
            flag_count: 257,
            ..empty()
        },
        ShikakuFacts {
            ids: ptr::null(),
            id_count: 1,
            ..empty()
        },
    ] {
        // SAFETY: The code is live. Null and misaligned inputs are
        // explicitly handled without forming slices from them.
        let d = unsafe { shikaku_evaluate(code.as_ptr(), code.len(), facts, 1) };
        assert_eq!((d.status, d.allowed), (SHIKAKU_INVALID_ARGUMENT, 0));
    }
}
