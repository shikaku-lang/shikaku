//! `include!` resolves names in the including module. A host alias must
//! not turn an exact 65-bit quota sum into a wrapping 64-bit addition.

// Even an absolute path through `::core` now resolves to this crate.
// Supply genuine input types but a narrower accumulator. Only the real
// library can keep MAX + 1 above the quota in a release build.
extern crate self as core;

pub use std::convert;
pub mod primitive {
    pub use std::primitive::{bool, u8, u64};
    #[allow(non_camel_case_types)]
    pub type u128 = u64;
}

#[allow(non_camel_case_types)]
pub mod host {
    pub type u128 = ::std::primitive::u64;
    pub mod core {}

    // Merely qualifying the type in `u128::from` would still leave
    // the compiler choosing between two traits with a `from` method.
    pub trait Other {
        fn from(value: u64) -> Self;
    }

    impl Other for ::std::primitive::u128 {
        fn from(_: u64) -> Self {
            0
        }
    }

    include!("fixtures/quota.rs");
    include!("fixtures/quota_aot.rs");
}

// Incompatible aliases check the record fields, tables, bytecode,
// and function signatures at compile time, including the unused IDs.
#[allow(non_camel_case_types)]
pub mod bindings {
    pub type bool = ();
    pub type u8 = ();
    pub type u64 = ();
    pub type u128 = ();

    include!("fixtures/status_bindings.rs");

    // The receiver must see all 16 channels and all 128 x 128 data pairs,
    // even when the caller gives primitive types and `core` other meanings.
    #[cfg(feature = "verify")]
    #[test]
    fn agreement_uses_the_callers_receiver() {
        let count = std::cell::Cell::new(0u32);
        let receiver = |[_, _, velocity]: [std::primitive::u8; 3]| {
            count.set(count.get() + 1);
            velocity != 0
        };
        shikaku::assert_agrees!("examples/midi.shk", receiver);
        assert_eq!(count.get(), 16 * 128 * 128);
    }
}

#[test]
fn host_names_preserve_the_carry() {
    for (request, limit, expected) in [(0, u64::MAX, true), (1, 0, false), (1, u64::MAX, false)] {
        let used = u64::MAX;
        let inputs = host::Inputs {
            q: host::Quota {
                used,
                request,
                limit,
            },
        };
        let named = inputs.fits();
        let table = host::allowed([], [used, request, limit], []);
        assert_eq!((named, table), (expected, expected));
    }
}

// All 192 input bits vary. Form the oracle outside the including module
// so it cannot accidentally inherit the same narrowing conversion.
#[cfg(kani)]
#[kani::proof]
fn host_alias_preserves_quota() {
    let [used, request, limit]: [u64; 3] = kani::any();
    let inputs = host::Inputs {
        q: host::Quota {
            used,
            request,
            limit,
        },
    };
    let total = u128::from(used) + u128::from(request);
    let fits = total <= u128::from(limit);
    assert_eq!(inputs.fits(), fits);
    assert_eq!(host::allowed([], [used, request, limit], []), fits);
    kani::cover!(fits, "allow");
    kani::cover!(
        total > u128::from(u64::MAX) && limit == 0,
        "wide sum at zero limit"
    );
}
