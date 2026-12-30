//! `include!` resolves names in the including module. A host alias must
//! not turn an exact 65-bit quota sum into a wrapping 64-bit addition.

#[allow(non_camel_case_types)]
pub mod host {
    pub type u128 = ::core::primitive::u64;
    pub mod core {}

    // Merely qualifying the type in `u128::from` would still leave
    // the compiler choosing between two traits with a `from` method.
    pub trait Other {
        fn from(value: u64) -> Self;
    }

    impl Other for ::core::primitive::u128 {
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
        assert_eq!(inputs.fits(), expected);
        assert_eq!(host::allowed([], [used, request, limit], []), expected);
    }
}
