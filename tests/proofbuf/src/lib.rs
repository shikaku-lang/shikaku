//! Does substituting a resource type preserve its Proofbuf representation?
//!
//! A lease on job ID I and a lease on the single-field record Job { id: I }
//! use the same scalar leaves in Shikaku. Only the latter has a message
//! boundary in [Proofbuf](../../../docs/GENERICS.md). These Rust types
//! exercise a proposed schema mapping, not a Shikaku serialization API.
//! Keep this separate from the interpreter and its dependencies.

#![forbid(unsafe_code)]
#![cfg(test)]

use proofbuf::{
    Decoder, Encoder, Message, Sha256Digest,
    decoder::{Decode, DecodeRef},
};
use std::fmt::Debug;

// The generic reference fixes field numbers and criticality, but its
// resource type determines how Proofbuf represents field zero.
#[derive(Debug, PartialEq)]
struct Lease<T> {
    resource: T,
    until: u64,
}

// These hand-expanded forms use Proofbuf 0.0.1's derive independently
// of the generic encoder and decoder below. The release supports fixed
// byte arrays in enum variants. A single variant with tag zero writes
// the same one required field as the Job record in the example.
#[derive(Message, Debug, PartialEq)]
struct PrincipalLease {
    #[field(tag = 0, wire_type = "uint64", critical = true)]
    resource: u64,
    #[field(tag = 1, wire_type = "uint64", critical = true)]
    until: u64,
}

#[derive(Message, Debug, PartialEq)]
enum Job {
    #[field(tag = 0, wire_type = "bytes", size = 16, critical = true)]
    Id([u8; 16]),
}

#[derive(Message, Debug, PartialEq)]
struct Deadline {
    #[field(tag = 1, wire_type = "uint64", critical = true)]
    until: u64,
}

#[derive(Message, Debug, PartialEq)]
struct JobLease {
    #[field(tag = 0, wire_type = "message", critical = true)]
    resource: Job,
    #[field(tag = 1, wire_type = "uint64", critical = true)]
    until: u64,
}

/// Check both the spelling of an instance and the value reconstructed
/// from that spelling. The resource callbacks select a wire type only;
/// Proofbuf computes the framing and the structured SHA-256 digest.
fn generic<T: Debug + PartialEq>(
    value: Lease<T>,
    expected: &[u8],
    write: impl Fn(&mut Encoder<'_>, &T),
    read: impl Fn(&mut Decoder, &mut &[u8]) -> T,
) -> Sha256Digest {
    let mut buffer = [0; 32];
    let mut encoder = Encoder::new(&mut buffer);
    write(&mut encoder, &value.resource);
    encoder.uint64(1, true, value.until).unwrap();
    let mut input = encoder.finish();
    assert_eq!(input, expected);

    // Consume the whole outer message. An inner message has a separate
    // length delimiter and contributes its own digest to the outer one.
    let mut decoder = Decoder::new();
    let resource = read(&mut decoder, &mut input);
    let until = decoder.decode(1, &mut input).unwrap();
    assert!(input.is_empty());
    assert_eq!(Lease { resource, until }, value);
    let mut digest = [0; 32];
    decoder.fill_digest(&mut digest).unwrap();
    digest
}

/// A concrete declaration must produce the same bytes and digest.
fn concrete<M: Message + Debug + PartialEq>(value: M, expected: &[u8]) -> Sha256Digest {
    let mut buffer = [0; 32];
    let bytes = value.encode(&mut buffer).unwrap();
    assert_eq!(bytes, expected);
    let mut decoder = Decoder::new();
    assert_eq!(M::decode(&mut decoder, bytes).unwrap(), value);
    let mut digest = [0; 32];
    decoder.fill_digest(&mut digest).unwrap();
    digest
}

/// Proofbuf 0.0.1 derives fixed byte arrays only on enum variants.
/// For a direct ID, concatenate the derived fields at tags 0 and 1
/// without a message header. Decode both in the same outer decoder:
/// resetting it between fields would hash only the deadline.
fn direct_id(expected: &[u8], until: u64) -> Sha256Digest {
    let (resource, deadline) = expected.split_at(Job::Id(ID).encoded_len());
    let mut buffer = [0; 32];
    assert_eq!(Job::Id(ID).encode(&mut buffer).unwrap(), resource);
    assert_eq!(Deadline { until }.encode(&mut buffer).unwrap(), deadline);

    let mut decoder = Decoder::new();
    assert_eq!(Job::decode(&mut decoder, resource).unwrap(), Job::Id(ID));
    assert_eq!(
        Deadline::decode(&mut decoder, deadline).unwrap().until,
        until
    );
    let mut digest = [0; 32];
    decoder.fill_digest(&mut digest).unwrap();
    digest
}

const ID: [u8; 16] = [0x11; 16];
const PRINCIPAL: &[u8] = &[0x15, 0x0f, 0x35, 0x55];

#[test]
fn substitution_preserves_wire_types() {
    // For the small unsigned values in the example, vint64(n) = 2*n+1.
    // The principal 7 becomes 0x0f and the deadline 42 becomes 0x55.
    let until = 42;
    let principal = generic(
        Lease {
            resource: 7u64,
            until,
        },
        PRINCIPAL,
        |e, t| e.uint64(0, true, *t).unwrap(),
        |d, b| d.decode(0, b).unwrap(),
    );
    assert_eq!(
        principal,
        concrete(PrincipalLease { resource: 7, until }, PRINCIPAL)
    );

    // The direct ID occupies 16 bytes. Its length delimiter is 0x21.
    // In a Job, the header and length add two bytes to the child, so
    // the parent's length delimiter is 2*18+1 = 0x25.
    let direct = [&[0x19, 0x21][..], &ID, &[0x35, 0x55]].concat();
    let nested = [&[0x1d, 0x25][..], &direct].concat();
    let id = generic(
        Lease {
            resource: ID,
            until,
        },
        &direct,
        |e, t| e.bytes(0, true, t).unwrap(),
        |d, b| {
            let bytes: &[u8] = d.decode_ref(0, b).unwrap();
            bytes.try_into().unwrap()
        },
    );
    assert_eq!(id, direct_id(&direct, until));

    let job = generic(
        Lease {
            resource: Job::Id(ID),
            until,
        },
        &nested,
        |e, t| e.message(0, true, t).unwrap(),
        |d, b| d.decode(0, b).unwrap(),
    );
    assert_eq!(
        job,
        concrete(
            JobLease {
                resource: Job::Id(ID),
                until
            },
            &nested
        )
    );
    assert_ne!(id, job);

    // A message cannot stand in for a scalar, or vice versa, even if
    // the child contains exactly the expected scalar.
    assert!(PrincipalLease::decode(&mut Decoder::new(), &nested).is_err());
    assert!(JobLease::decode(&mut Decoder::new(), PRINCIPAL).is_err());
    assert!(JobLease::decode(&mut Decoder::new(), &direct).is_err());
    let bytes: Result<&[u8], _> = Decoder::new().decode_ref(0, &mut nested.as_slice());
    assert!(bytes.is_err());
}
