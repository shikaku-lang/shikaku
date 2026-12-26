//! A 33rd byte makes a [fingerprint](../../examples/fingerprint.shk)
//! comparison fail even if the first 32 match. A 65th prevents the
//! comparison altogether. Check both outcomes against borrowed views,
//! then use [an upload](../../examples/upload-window.shk) to test
//! arithmetic on the actual length of the same view.

use shikaku::{
    Error as VmError, Facts, MAX_INSTRUCTIONS, MAX_STACK_DEPTH, Requirements as ScalarRequirements,
    bytes::{Contract, Error, Program, Requirements},
};

/// The expected fingerprint occupies slot 0. The predicate loads the
/// candidate first, independently of the table's ascending slot order.
pub const FINGERPRINT: &[u8] = &[
    0x53, 0x48, 0x4b, 2, 2, 0, // two contracts
    0, 0, 32, 0, 0, 0, 0, 0, 0, 0, // exactly 32 bytes
    1, 1, 64, 0, 0, 0, 0, 0, 0, 0, // at most 64 bytes
    16, 1, 16, 0, 18, 0, // compare the complete views
];

/// The maximum 4,096 is 16 x 256. Its low byte comes first.
pub const UPLOAD: &[u8] = &[
    0x53, 0x48, 0x4b, 2, 1, 0, // one contract
    0, 1, 0, 16, 0, 0, 0, 0, 0, 0, // at most 4,096 bytes
    2, 0, 2, 1, 16, 0, 17, 0, 13, 2, // offset + count <= len(payload)
];

const MISSING: Error = Error::Vm(VmError::MissingInput);
const SHORT: Error = Error::Vm(VmError::BudgetExceeded);

// Keep both example literals independent of the compiler. For additional
// cases, allow even invalid tags and out-of-order or repeated slots.
fn encode(contracts: &[(u8, u8, u64)], code: &[u8]) -> Vec<u8> {
    let mut bytes = b"SHK\x02".to_vec();
    bytes.extend(u16::try_from(contracts.len()).unwrap().to_le_bytes());
    for &(slot, tag, bound) in contracts {
        bytes.extend([slot, tag]);
        bytes.extend(bound.to_le_bytes());
    }
    bytes.extend(code);
    bytes
}

#[test]
fn fingerprint_checks_the_whole_view() {
    if let Some(path) = std::env::var_os("SHIKAKU_FINGERPRINT_FILE") {
        assert_eq!(std::fs::read(path).unwrap(), FINGERPRINT);
    }
    let p = Program::validate(FINGERPRINT).unwrap();
    assert_eq!(p.instruction_count(), 3);
    assert_eq!(p.contract(0), Some(Contract::Exact(32)));
    assert_eq!(p.contract(1), Some(Contract::Bounded(64)));
    assert_eq!(p.contract(2), None);
    assert_eq!(
        p.requirements(),
        Requirements {
            scalar: ScalarRequirements {
                stack_depth: 2,
                ..Default::default()
            },
            bytes: 2,
            pairs: 32,
        }
    );

    // Equal subviews have different neighbors in their backing buffers.
    // Test every admitted length and the first one outside the contract.
    let pattern: [u8; 34] = core::array::from_fn(|i| i as u8);
    let expected = &pattern[1..33];
    let mut storage = [0xff; 67];
    storage[1..33].copy_from_slice(expected);
    let check = |candidate: &[u8]| p.evaluate(Facts::default(), &[expected, candidate], 3, 32);
    for n in 0..=64 {
        let candidate = &storage[1..1 + n];
        assert_eq!(check(candidate), Ok(candidate == expected), "length {n}");
    }
    assert_eq!(check(&storage[1..66]), Err(Error::LengthMismatch));
    for i in 1..33 {
        let mut different = storage;
        different[i] ^= 1;
        assert_eq!(check(&different[1..33]), Ok(false), "byte {i}");
    }

    // A smaller declared maximum reduces the charge only because it
    // also excludes the 32-byte candidate before any comparison.
    let smaller = encode(&[(0, 0, 32), (1, 1, 31)], &[16, 1, 16, 0, 18, 0]);
    let p = Program::validate(&smaller).unwrap();
    assert_eq!(p.requirements().pairs, 31);
    assert_eq!(
        p.evaluate(Facts::default(), &[expected, expected], 3, 31),
        Err(Error::LengthMismatch)
    );
}

#[test]
fn upload_uses_the_actual_length_and_exact_sum() {
    if let Some(path) = std::env::var_os("SHIKAKU_UPLOAD_FILE") {
        assert_eq!(std::fs::read(path).unwrap(), UPLOAD);
    }
    let p = Program::validate(UPLOAD).unwrap();
    assert_eq!(p.instruction_count(), 5);
    assert_eq!(p.contract(0), Some(Contract::Bounded(4096)));
    assert_eq!(
        p.requirements(),
        Requirements {
            scalar: ScalarRequirements {
                words: 2,
                stack_depth: 3,
                ..Default::default()
            },
            bytes: 1,
            pairs: 0,
        }
    );

    // Two u64 byte counts need at most 65 bits. Widen before adding
    // so an endpoint just beyond u64::MAX cannot wrap back to zero.
    let storage = [0; 4097];
    let edges = [0, 1, 2, 10, 12, 13, 4096, u64::MAX];
    for n in [0, 11, 12, 4096] {
        for offset in edges {
            for count in edges {
                let facts = Facts {
                    words: &[offset, count],
                    ..Facts::default()
                };
                let fits = u128::from(offset) + u128::from(count) <= n as u128;
                assert_eq!(p.evaluate(facts, &[&storage[..n]], 5, 0), Ok(fits));
            }
        }
    }
    let facts = Facts {
        words: &[0, 0],
        ..Facts::default()
    };
    assert_eq!(p.evaluate(facts, &[&storage], 4, 0), Err(SHORT));
    assert_eq!(
        p.evaluate(facts, &[&storage], 5, 0),
        Err(Error::LengthMismatch)
    );
}

#[test]
fn budgets_then_coverage_then_lengths_precede_every_decision() {
    let p = Program::validate(FINGERPRINT).unwrap();
    let run = |views: &[&[u8]], steps, pairs| p.evaluate(Facts::default(), views, steps, pairs);
    assert_eq!(run(&[], 2, 31), Err(SHORT));
    assert_eq!(run(&[], 3, 31), Err(Error::PairBudgetExceeded));
    assert_eq!(run(&[&[]], 3, 32), Err(MISSING));
    assert_eq!(run(&[&[0; 32], &[]], 3, 31), Err(Error::PairBudgetExceeded));
    for n in [31, 33] {
        assert_eq!(
            run(&[&[0; 33][..n], &[]], 3, 32),
            Err(Error::LengthMismatch)
        );
    }

    // The true alternative and the negation cannot hide an invalid
    // view. Both copies of the comparison reserve 32 pairs in advance.
    let code = [
        0, 1, 16, 0, 16, 1, 18, 0, 7, 0, // true OR equality
        16, 1, 16, 0, 18, 0, 5, 0, 7, 0, // OR its negation
    ];
    let encoded = encode(&[(0, 0, 32), (1, 1, 64)], &code);
    let p = Program::validate(&encoded).unwrap();
    let check = |view: &[u8], pairs| p.evaluate(Facts::default(), &[&[0; 32], view], 10, pairs);
    assert_eq!(p.requirements().pairs, 64);
    assert_eq!(check(&[], 63), Err(Error::PairBudgetExceeded));
    assert_eq!(check(&[], 64), Ok(true));
    assert_eq!(check(&[0; 65], 64), Err(Error::LengthMismatch));
}

#[test]
fn unused_slot_255_still_requires_a_present_empty_view() {
    // A false flag makes the answer inevitable. All scalar tables and
    // the unused byte slot are still mandatory. Gaps carry no constraint.
    let code = [1, 0, 2, 0, 4, 0, 8, 0, 6, 0, 3, 0, 3, 0, 9, 0, 6, 0];
    let encoded = encode(&[(255, 0, 0)], &code);
    let p = Program::validate(&encoded).unwrap();
    assert_eq!(p.requirements().bytes, 256);
    assert_eq!(p.contract(254), None);
    let facts = Facts {
        flags: &[false],
        words: &[0],
        ids: &[[0; 16]],
    };
    let mut views: [&[u8]; 256] = [b"padding"; 256];
    for short in [
        Facts {
            flags: &[],
            ..facts
        },
        Facts {
            words: &[],
            ..facts
        },
        Facts { ids: &[], ..facts },
    ] {
        assert_eq!(p.evaluate(short, &views, 9, 0), Err(MISSING));
    }
    assert_eq!(p.evaluate(facts, &views[..255], 9, 0), Err(MISSING));
    assert_eq!(p.evaluate(facts, &views, 9, 0), Err(Error::LengthMismatch));
    views[255] = &[];
    assert_eq!(p.evaluate(facts, &views, 9, 0), Ok(false));
}

#[test]
fn full_contract_table_distinguishes_the_two_empty_types() {
    let rows: Vec<_> = (0..=u8::MAX).map(|i| (i, i % 2, 0)).collect();
    let encoded = encode(&rows, &[16, 0, 16, 255, 18, 0]);
    let p = Program::validate(&encoded).unwrap();
    assert_eq!(p.contract(0), Some(Contract::Exact(0)));
    assert_eq!(p.contract(255), Some(Contract::Bounded(0)));
    let mut views: [&[u8]; 256] = [&[]; 256];
    assert_eq!(p.evaluate(Facts::default(), &views, 3, 0), Ok(true));
    views[255] = b"x";
    assert_eq!(
        p.evaluate(Facts::default(), &views, 3, 0),
        Err(Error::LengthMismatch)
    );
}

#[test]
fn pair_totals_are_checked_without_allocating_the_declared_lengths() {
    // Two self-comparisons cost A + B. A = 2^63 leaves exactly
    // 2^63 - 1 pairs. Increasing B by one would wrap to zero.
    let code = [16, 0, 16, 0, 18, 0, 16, 1, 16, 1, 18, 0, 6, 0];
    let half = 1 << 63;
    let fits = encode(&[(0, 1, half), (1, 1, half - 1)], &code);
    let p = Program::validate(&fits).unwrap();
    assert_eq!(p.requirements().pairs, u64::MAX);
    assert_eq!(
        p.evaluate(Facts::default(), &[&[], &[]], 7, u64::MAX),
        Ok(true)
    );
    let over = encode(&[(0, 1, half), (1, 1, half)], &code);
    assert_eq!(
        Program::validate(&over).map(|_| ()),
        Err(Error::PairOverflow)
    );

    // Unequal exact lengths still reserve the smaller bound.
    let unequal = encode(&[(2, 0, 9), (7, 0, 5)], &[16, 2, 16, 7, 18, 0]);
    assert_eq!(Program::validate(&unequal).unwrap().requirements().pairs, 5);
}

#[test]
fn malformed_contracts_and_programs_are_rejected_before_execution() {
    assert!(shikaku::Program::validate(FINGERPRINT).is_err());
    assert!(Program::validate(b"SHK\x01\x00\x01").is_err());
    for n in 0..FINGERPRINT.len() {
        assert!(Program::validate(&FINGERPRINT[..n]).is_err(), "prefix {n}");
    }
    let mut other = FINGERPRINT.to_vec();
    other[3] = 3;
    assert!(Program::validate(&other).is_err());
    for rows in [
        &[][..],
        &[(0, 2, 0)],
        &[(0, 0, 1), (0, 1, 2)],
        &[(1, 0, 1), (0, 0, 2)],
        &[(0, 1, 0); 257],
    ] {
        let invalid = encode(rows, &[0, 1]);
        assert_eq!(
            Program::validate(&invalid).map(|_| ()),
            Err(Error::InvalidContract)
        );
    }

    // Slot 1 lies inside the required prefix but has no contract.
    // An ID and a byte view remain different VM sorts at length 16.
    for (code, error) in [
        (&[16, 1, 17, 0, 4, 0, 8, 0][..], Error::UndeclaredSlot),
        (&[17, 0], Error::Vm(VmError::StackUnderflow)),
        (&[16, 2, 18, 0], Error::Vm(VmError::StackUnderflow)),
        (&[16, 2], Error::Vm(VmError::TypeMismatch)),
        (&[3, 0, 17, 0], Error::Vm(VmError::TypeMismatch)),
        (&[3, 0, 16, 2, 18, 0], Error::Vm(VmError::TypeMismatch)),
        (&[16, 2, 17, 1], Error::Vm(VmError::InvalidOperand)),
        (&[16, 2, 16, 2, 18, 1], Error::Vm(VmError::InvalidOperand)),
        (&[19, 0], Error::Vm(VmError::UnknownOpcode)),
    ] {
        let invalid = encode(&[(2, 0, 16)], code);
        assert_eq!(
            Program::validate(&invalid).map(|_| ()),
            Err(error),
            "{code:?}"
        );
    }
}

#[test]
fn a_wide_payload_cannot_load_an_undeclared_view() {
    // The literal 0x0110 starts with [16, 1] on the wire. Only slot
    // zero exists. A decoder treating the payload as instructions would
    // report an undeclared load or overcharge this four-step predicate.
    let code = [16, 0, 17, 0, 14, 0, 16, 1, 0, 0, 0, 0, 0, 0, 8, 0];
    let encoded = encode(&[(0, 1, u64::MAX)], &code);
    let p = Program::validate(&encoded).unwrap();
    assert_eq!(p.instruction_count(), 4);
    assert_eq!(p.evaluate(Facts::default(), &[&[0; 272]], 4, 0), Ok(true));
}

#[test]
fn byte_loads_share_the_scalar_stack_and_instruction_limits() {
    // Leave room for two byte loads above the pending flags. Their
    // equality leaves one flag, then each AND removes one pending flag.
    let pending = MAX_STACK_DEPTH - 2;
    let mut code = [0, 1].repeat(pending);
    code.extend([16, 0, 16, 0, 18, 0]);
    code.extend([6, 0].repeat(pending));
    let wrap = |code: &[u8]| encode(&[(0, 1, 1)], code);
    let overflow = wrap(&[&[0, 1][..], &code, &[6, 0]].concat());
    assert_eq!(
        Program::validate(&overflow).map(|_| ()),
        Err(Error::Vm(VmError::StackOverflow))
    );

    // Negation leaves the depth unchanged and adds exactly one step.
    code.extend([5, 0].repeat(MAX_INSTRUCTIONS - (2 * pending + 3)));
    let limit = wrap(&code);
    let p = Program::validate(&limit).unwrap();
    assert_eq!(p.instruction_count(), MAX_INSTRUCTIONS);
    assert_eq!(p.requirements().scalar.stack_depth, MAX_STACK_DEPTH);
    assert_eq!(
        p.evaluate(Facts::default(), &[b"x"], MAX_INSTRUCTIONS, 1),
        Ok(false)
    );
    code.extend([5, 0]);
    assert_eq!(
        Program::validate(&wrap(&code)).map(|_| ()),
        Err(Error::Vm(VmError::TooLong))
    );
}
