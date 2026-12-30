//! Exercise the direct Rust mask operations in a constant context.
//! The policy accepts a nonempty subset of the grant, excluding bits
//! two and three, with an inclusive limit of 4096 bytes.

#[path = "fixtures/upload_aot.rs"]
mod direct;

const fn upload(granted: u64, requested: u64, bytes: u64) -> bool {
    direct::Inputs {
        r: direct::Upload {
            granted,
            requested,
            bytes,
        },
    }
    .upload()
}

const _: () = assert!(upload(7, 3, 4096));

#[test]
fn every_request_needs_permission_and_an_allowed_size() {
    // Exercise both low bits and the top bit of a full host word.
    // Compare against independent set subtraction on the requested bits.
    for granted in [0, 1, 3, 7, 12, 1 << 63, u64::MAX] {
        for requested in [0, 1, 2, 3, 4, 8, 12, 1 << 63, u64::MAX] {
            let permitted = granted & !12;
            let valid = requested != 0 && requested & !permitted == 0;
            assert_eq!(upload(granted, requested, 4096), valid);
            assert!(!upload(granted, requested, 4097));
        }
    }
}
