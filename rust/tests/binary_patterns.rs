//! Can a frame's trailer become part of its payload? Compare the
//! [frame](../../examples/frame.shk) and [AArch64](../../examples/framed-add.shk)
//! programs against independently written wire bytes. Exercise the same
//! VM with layouts that cross bytes, reserve both ends, or bind no fields.

use shikaku::{
    Error as VmError, Facts, MAX_INSTRUCTIONS, Requirements as Scalars, bytes,
    patterns::{Error, MAX_LOCALS, Program, Requirements},
};

// Address the two borrowed views from 255 down. The count and kind
// also start at 255, in the independent word address space.
const FRAME: &[u8] = &[
    0x53, 0x48, 0x4b, 3, 1, 0, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, // at most 259 bytes
    2, 0, // two splits
    0, 1, 0, 2, 255, 1, 0, // one field at each end of slot zero
    2, 8, 1, 0, 0, 0, 0, 0, 0, 0, // tag
    2, 8, 255, 0, 0, 0, 0, 0, 0, 0, // trailer
    255, 3, 0, 2, 254, 0, 0, // inside the markers
    2, 4, 2, 0, 0, 0, 0, 0, 0, 0, // record tag
    1, 8, 255, 1, 4, 254, // count, kind
    2, 254, 4, 4, 8, 0, // kind == 4
    2, 255, 16, 254, 17, 0, 8, 0, 6, 0, // AND count == len(body)
];

// The first four bytes of the inner view encode one instruction.
// The last byte and one bit of the preceding byte identify the form.
// The other fields select registers, a shift, and an immediate.
const FRAMED_ADD: &[u8] = &[
    0x53, 0x48, 0x4b, 3, 1, 0, 0, 1, 10, 0, 0, 0, 0, 0, 0, 0, // at most ten bytes
    2, 0, // two splits
    0, 1, 0, 2, 255, 1, 0, // both ends of slot zero
    2, 8, 1, 0, 0, 0, 0, 0, 0, 0, // tag
    2, 8, 255, 0, 0, 0, 0, 0, 0, 0, // trailer
    255, 8, 0, 2, 254, 0, 0, // eight fields of one instruction
    1, 3, 255, 1, 5, 254, // rn_lo, rd
    1, 6, 253, 1, 2, 252, // imm_lo, rn_hi
    2, 1, 0, 0, 0, 0, 0, 0, 0, 0, // fixed zero
    1, 1, 251, 1, 6, 250, // sh, imm_hi
    2, 8, 145, 0, 0, 0, 0, 0, 0, 0, // high byte
    2, 254, 4, 0, 8, 0, 2, 252, 4, 0, 8, 0, // rd == 0, rn_hi == 0
    2, 255, 4, 1, 8, 0, 2, 251, 4, 0, 8, 0, // rn_lo == 1, sh == 0
    2, 250, 4, 0, 8, 0, 2, 253, 4, 1, 8, 0, // imm_hi == 0, imm_lo == 1
    6, 0, 6, 0, 6, 0, 6, 0, 6, 0, // right-associated conjunction
];

const MISMATCH: Error = Error::RecognitionFailed;
const MISSING: Error = Error::Vm(VmError::MissingInput);

#[test]
fn frame_checks_lengths_after_recognition() {
    if let Some(path) = std::env::var_os("SHIKAKU_FRAME_FILE") {
        assert_eq!(std::fs::read(path).unwrap(), FRAME);
    }
    let p = Program::validate(FRAME).unwrap();
    assert_eq!(p.instruction_count(), 15);
    assert_eq!(p.contract(0), Some(bytes::Contract::Bounded(259)));
    assert_eq!(p.contract(255), None);
    assert_eq!(
        p.requirements(),
        Requirements {
            scalar: Scalars {
                stack_depth: 3,
                ..Default::default()
            },
            bytes: 1,
            pairs: 0,
            reads: 6,
            words: 2,
            views: 2,
        }
    );

    let check = |data: &[u8]| p.evaluate(Facts::default(), &[data], 15, 0, 6);
    assert_eq!(check(&[1, 0x20, 0x24, 0, 0x91, 255]), Ok(true));
    assert_eq!(check(&[1, 0x20, 4, 0, 0x91, 255]), Ok(false));
    assert_eq!(check(&[1, 0x20, 4, 255]), Ok(true));
    assert_eq!(check(&[1, 0x30, 0x24, 0, 0x91, 255]), Err(MISMATCH));
    assert_eq!(check(&[1, 0x20, 255]), Err(MISMATCH));
    assert_eq!(check(&[1]), Err(MISMATCH));
    assert_eq!(check(&[1, 255]), Err(MISMATCH));
    assert_eq!(check(&[1, 0x20, 4, 254]), Err(MISMATCH));
    assert_eq!(check(&[0; 260]), Err(Error::LengthMismatch));

    // The full eight-bit count may span two nibbles. Make all
    // payload bytes look like the trailer, then vary only its extent.
    let mut wire = [255; 259];
    wire[..3].copy_from_slice(&[1, 0x2f, 0xf4]);
    assert_eq!(check(&wire), Ok(true));
    assert_eq!(check(&wire[..258]), Ok(false));

    // No decision may use a partially recognized environment. The
    // host cannot substitute even an explicitly supplied local slot.
    let mut supplied: [&[u8]; 256] = [&[]; 256];
    supplied[0] = &[1, 0x20, 4, 255];
    let facts = Facts {
        words: &[99; 256],
        ..Facts::default()
    };
    assert_eq!(p.evaluate(facts, &supplied, 15, 0, 6), Ok(true));
    assert_eq!(
        p.evaluate(facts, &[], 14, 0, 6),
        Err(Error::Vm(VmError::BudgetExceeded))
    );
    assert_eq!(
        p.evaluate(facts, &[], 15, 0, 5),
        Err(Error::ReadBudgetExceeded)
    );
    assert_eq!(p.evaluate(facts, &[], 15, 0, 6), Err(MISSING));
}

#[test]
fn instruction_errors_survive_negation() {
    if let Some(path) = std::env::var_os("SHIKAKU_FRAMED_ADD_FILE") {
        assert_eq!(std::fs::read(path).unwrap(), FRAMED_ADD);
    }
    let p = Program::validate(FRAMED_ADD).unwrap();
    let mut negative = FRAMED_ADD.to_vec();
    negative.extend([5, 0]);
    let neg = Program::validate(&negative).unwrap();
    assert_eq!(p.instruction_count(), 35);
    assert_eq!(p.requirements().scalar.stack_depth, 7);
    assert_eq!(p.requirements().reads, 10);

    let check = |data: &[u8], expected: Result<bool, Error>| {
        assert_eq!(p.evaluate(Facts::default(), &[data], 35, 0, 10), expected);
        assert_eq!(
            neg.evaluate(Facts::default(), &[data], 36, 0, 10),
            expected.map(|x| !x)
        );
    };
    check(&[1, 0x20, 4, 0, 0x91, 255], Ok(true));
    check(&[1, 0x20, 4, 0, 0x91, 0, 8, 0, 0x91, 255], Ok(true));
    check(&[1, 0x24, 4, 0, 0x91, 255], Ok(false));
    check(&[1, 0x20, 5, 1, 0x91, 255], Ok(false));
    check(&[1, 0x20, 4, 0, 0xd1, 255], Err(MISMATCH));
    check(&[1, 0x20, 4, 0x80, 0x91, 255], Err(MISMATCH));
    check(&[1, 0x20, 4, 0, 255], Err(MISMATCH));
}

// One bounded input and one split. The caller chooses the full
// descriptor and the body, including intentionally malformed versions.
fn one(bound: u64, split: &[u8], code: &[u8]) -> Vec<u8> {
    let mut file = b"SHK\x03\x01\x00\x00\x01".to_vec();
    file.extend(bound.to_le_bytes());
    file.extend([1, 0]);
    file.extend(split);
    file.extend(code);
    file
}

#[test]
fn all_field_widths_and_bit_offsets() {
    // The independent oracle reads all nine bytes into a u128. Extract
    // the selected field by removing bits from both ends in one step.
    let data = [0x83, 0x41, 0xf1, 0xa7, 0x11, 0x59, 0xeb, 0x67, 0x9e];
    let whole = data.iter().fold(0u128, |n, &b| n * 256 + u128::from(b));
    for offset in 0..8u8 {
        for width in 1..=64u8 {
            let end = offset + width;
            let n = usize::from(end.div_ceil(8));
            let pad = (8 - end % 8) % 8;
            let expected = (whole >> (72 - end)) & ((1u128 << width) - 1);
            let mut split = vec![
                0,
                1 + u8::from(offset != 0) + u8::from(pad != 0),
                0,
                0,
                0,
                0,
            ];
            if offset != 0 {
                split.extend([0, offset]);
            }
            split.extend([1, width, 255]);
            if pad != 0 {
                split.extend([0, pad]);
            }
            let wire = one(9, &split, &[2, 255, 2, 0, 8, 0]);
            let p = Program::validate(&wire).unwrap();
            assert_eq!(p.requirements().reads, n);
            assert_eq!(p.requirements().scalar.words, 1);
            let check = |x| {
                p.evaluate(
                    Facts {
                        words: &[x],
                        ..Facts::default()
                    },
                    &[&data[..n]],
                    7,
                    0,
                    n,
                )
            };
            let x = u64::try_from(expected).unwrap();
            assert_eq!(check(x), Ok(true));
            assert_eq!(check(x ^ 1), Ok(false));
        }
    }
}

#[test]
fn borrowed_ends_and_middle_use_their_own_bounds() {
    // Borrow two bytes at the front, up to two in the middle, and
    // one at the end. Compare the first two views, then compare the
    // trailer with itself. Reserve min(2,2) + min(1,1) = 3 pairs.
    let file = one(
        5,
        &[
            0, 1, 0, 2, 2, 1, 0, // middle at slot 2
            4, 1, 2, 0, 0, 0, 0, 0, 0, 0, // front at slot 1
            4, 3, 1, 0, 0, 0, 0, 0, 0, 0, // back at slot 3
        ],
        &[16, 1, 16, 2, 18, 0, 16, 3, 16, 3, 18, 0, 6, 0],
    );
    let p = Program::validate(&file).unwrap();
    assert_eq!(p.instruction_count(), 10);
    assert_eq!(p.requirements().pairs, 3);
    let check = |v: &[u8], pairs| p.evaluate(Facts::default(), &[v], 10, pairs, 0);
    assert_eq!(check(&[1, 2, 1, 2, 3], 3), Ok(true));
    assert_eq!(check(&[1, 2, 1, 3, 3], 3), Ok(false));
    assert_eq!(check(&[1, 2, 1, 2], 3), Ok(false));
    assert_eq!(check(&[1, 2, 3], 3), Ok(false));
    assert_eq!(check(&[1, 2], 3), Err(MISMATCH));
    assert_eq!(check(&[], 2), Err(Error::PairBudgetExceeded));
}

#[test]
fn a_nested_read_cannot_consume_the_trailer() {
    // The second split requires one byte, regardless of its value.
    // Supply a padded host table and a trailer that would otherwise
    // satisfy that split. Neither is part of the borrowed middle.
    let mut file = one(4, &[0, 0, 0, 2, 1, 1, 0, 0, 8], &[]);
    file[16] = 2;
    file.extend([1, 1, 0, 1, 0, 0, 1, 8, 1, 0, 1]);
    let p = Program::validate(&file).unwrap();
    let check = |v: &[u8]| p.evaluate(Facts::default(), &[v, &[9]], 5, 0, 1);
    let data = [9, 9];
    assert_eq!(check(&data), Ok(true));
    assert_eq!(check(&data[..1]), Err(MISMATCH));
}

#[test]
fn unused_and_exact_patterns_still_require_recognition() {
    // No use of the field can be seen in the body (false OR true).
    // The input still has to match exactly one byte equal to 2.
    let file = one(
        3,
        &[0, 1, 0, 0, 0, 0, 2, 8, 2, 0, 0, 0, 0, 0, 0, 0],
        &[0, 0, 0, 1, 7, 0],
    );
    let p = Program::validate(&file).unwrap();
    let check = |v: &[u8]| p.evaluate(Facts::default(), &[v], 5, 0, 1);
    assert_eq!(check(&[2]), Ok(true));
    assert_eq!(check(&[2, 3]), Err(MISMATCH));
    assert_eq!(check(&[3]), Err(MISMATCH));
    assert_eq!(check(&[]), Err(MISMATCH));

    // A host slot missing from the decision still requires admission.
    let mut extra = file.clone();
    extra[4] = 2;
    extra.splice(16..16, [1, 0, 1, 0, 0, 0, 0, 0, 0, 0]);
    let p = Program::validate(&extra).unwrap();
    assert_eq!(p.evaluate(Facts::default(), &[&[]], 5, 0, 1), Err(MISSING));
    assert_eq!(
        p.evaluate(Facts::default(), &[&[], &[]], 5, 0, 1),
        Err(Error::LengthMismatch)
    );
}

#[test]
fn malformed_descriptors_and_overflow_are_rejected() {
    for i in 0..FRAME.len() - 16 {
        assert!(Program::validate(&FRAME[..i]).is_err());
    }
    assert!(shikaku::Program::validate(FRAME).is_err());
    assert!(bytes::Program::validate(FRAME).is_err());

    for split in [
        &[0, 0, 0, 3, 0, 0][..],                                    // unknown rest
        &[0, 0, 0, 0, 1, 0, 0, 8],                                  // exact split with suffix
        &[0, 1, 0, 1, 0, 0, 0, 0],                                  // zero bits
        &[0, 1, 0, 1, 0, 0, 0, 65],                                 // wider than a word
        &[0, 1, 0, 1, 1, 0, 0, 3, 0, 5],                            // rest in a byte
        &[0, 1, 0, 1, 0, 0, 2, 8, 0, 1, 0, 0, 0, 0, 0, 0],          // oversized literal
        &[0, 3, 0, 1, 0, 0, 0, 4, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4], // unaligned span
        &[0, 2, 0, 1, 0, 0, 1, 8, 1, 1, 8, 1],                      // word rebound
        &[0, 0, 0, 2, 0, 0, 0],                                     // rest collides with host
        &[1, 0, 0, 2, 1, 0, 0],                                     // forward reference
        &[0, 1, 0, 2, 1, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0],       // duplicate local view
        &[
            0, 1, 0, 1, 1, 0, 3, 255, 255, 255, 255, 255, 255, 255, 255, 0, 8,
        ], // P + S overflows
    ] {
        assert!(Program::validate(&one(u64::MAX, split, &[0, 1])).is_err());
    }

    // Requiring exactly one byte is possible with a bound of two,
    // but impossible with an exact length of two.
    let mut exact = one(2, &[0, 1, 0, 0, 0, 0, 0, 8], &[0, 1]);
    assert!(Program::validate(&exact).is_ok());
    exact[7] = 0;
    assert_eq!(
        Program::validate(&exact).unwrap_err(),
        Error::InvalidPattern
    );

    // The full-width bound alone is legal. Two comparisons on that
    // rest overflow even if the host plans to supply an empty slice.
    let split = [0, 0, 0, 2, 1, 0, 0];
    let mut file = one(u64::MAX, &split, &[16, 1, 16, 1, 18, 0]);
    let p = Program::validate(&file).unwrap();
    assert_eq!(
        p.evaluate(Facts::default(), &[&[]], 4, u64::MAX, 0),
        Ok(true)
    );
    file.extend([16, 1, 16, 1, 18, 0, 6, 0]);
    assert_eq!(Program::validate(&file).unwrap_err(), Error::PairOverflow);
}

#[test]
fn splits_and_body_share_the_step_limit() {
    // Zero-length exact splits still cost one step. Leave exactly one
    // for the literal decision, then append one more instruction.
    let count = u16::try_from(MAX_INSTRUCTIONS - 1).unwrap();
    let mut file = one(0, &[], &[]);
    file[16..18].copy_from_slice(&count.to_le_bytes());
    for _ in 0..count {
        file.extend([0; 6]);
    }
    file.extend([0, 1]);
    let p = Program::validate(&file).unwrap();
    assert_eq!(p.instruction_count(), MAX_INSTRUCTIONS);
    assert_eq!(
        p.evaluate(Facts::default(), &[&[]], MAX_INSTRUCTIONS, 0, 0),
        Ok(true)
    );
    file.extend([5, 0]);
    assert_eq!(
        Program::validate(&file).unwrap_err(),
        Error::Vm(VmError::TooLong)
    );
}

#[test]
fn local_banks_are_bounded_independently() {
    // Bind a zero-length view and one integer under each address.
    // The integer at the last address must be available without a
    // single host word. Only the 33rd local exceeds storage.
    let n = u8::try_from(MAX_LOCALS).unwrap();
    for (words, views) in [(n, n), (n + 1, n), (n, n + 1)] {
        let mut split = vec![0, words + views, 0, 0, 0, 0];
        for i in 1..=views {
            split.extend([4, i, 0, 0, 0, 0, 0, 0, 0, 0]);
        }
        for i in 1..=words {
            split.extend([1, 8, i]);
        }
        let file = one(u64::from(words), &split, &[2, n, 4, 9, 8, 0]);
        let result = Program::validate(&file);
        if words == n && views == n {
            let p = result.unwrap();
            assert_eq!(
                p.evaluate(Facts::default(), &[&[9; MAX_LOCALS]], 68, 0, MAX_LOCALS),
                Ok(true)
            );
        } else {
            assert_eq!(result.unwrap_err(), Error::InvalidPattern);
        }
    }
}

// The example supplies an encoding predicate for a proposed ASR rewrite.
// Check every triple of count fields against a separate calculation on
// decoded counts. Zero represents 32, including for a saturated sum.
#[test]
#[ignore = "requires ../pi32v2-asr.shkc compiled from superoptimize/pi32v2/asr-bytes.shk"]
fn pi32v2_shift_counts() {
    let code = std::fs::read("../pi32v2-asr.shkc").unwrap();
    let p = Program::validate(&code).unwrap();
    assert_eq!(p.instruction_count(), 82);
    assert_eq!(p.requirements().reads, 18);
    assert_eq!(p.requirements().scalar.stack_depth, 13);

    let count = |x: u8| if x == 0 { 32 } else { x };
    let check =
        |before: &[u8], after: &[u8]| p.evaluate(Facts::default(), &[before, after], 82, 0, 18);
    for a in 0..32 {
        for b in 0..32 {
            let before = [0x8b, 0xa0 | a, 0xbb, 0xa0 | b];
            let expected = (count(a) + count(b)).min(32);
            for c in 0..32 {
                let after = [0x8b, 0xa0 | c];
                assert_eq!(check(&before, &after), Ok(count(c) == expected));
            }
        }
    }

    // Changing just the destination denies the rewrite. A bad
    // instruction tag instead prevents recognition of the layout.
    let before = [0x8b, 0xa7, 0xbb, 0xa1];
    assert_eq!(check(&before, &[0x8c, 0xa8]), Ok(false));
    assert_eq!(check(&before, &[0x8b, 0x88]), Err(MISMATCH));
}
