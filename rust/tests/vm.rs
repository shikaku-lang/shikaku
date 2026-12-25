use shikaku::{
    Error, Facts, MAX_INSTRUCTIONS, MAX_PROGRAM_BYTES, MAX_STACK_DEPTH, Program, Requirements,
};

fn bytes(code: &[u8]) -> Vec<u8> {
    [b"SHK\x01".as_slice(), code].concat()
}

fn rejected(code: &[u8], expected: Error) {
    assert_eq!(Program::validate(&bytes(code)).unwrap_err(), expected);
}

#[test]
fn validation_requires_a_supported_header_and_complete_instructions() {
    for invalid in [b"".as_slice(), b"SHK", b"SHK\x02\0\0", b"SKH\x01\0\0"] {
        assert_eq!(
            Program::validate(invalid).unwrap_err(),
            Error::InvalidHeader
        );
    }
    rejected(&[0, 1, 5], Error::TruncatedInstruction);
    // Reject an invalid comparison before trying to read the empty stack.
    rejected(&[13, 3], Error::InvalidOperand);
}

#[test]
fn every_instruction_pair_matches_the_v0_2_wire_table() {
    for op in 0..=u8::MAX {
        // Supply the required operands and turn any non-Boolean result
        // into a flag. A stack error must never mask an encoding error.
        let (before, after, max_arg): (&[u8], &[u8], u8) = match op {
            0 => (&[], &[], 1),
            1 => (&[], &[], 255),
            2 | 4 => (&[], &[4, 0, 8, 0], 255),
            3 => (&[], &[3, 0, 9, 0], 255),
            5 => (&[0, 0], &[], 0),
            6 | 7 => (&[0, 0, 0, 0], &[], 0),
            8 | 10 | 11 => (&[4, 0, 4, 0], &[], 0),
            9 => (&[3, 0, 3, 0], &[], 0),
            12 => (&[4, 0, 4, 0, 4, 0], &[], 0),
            13 => (&[4, 0, 4, 0, 4, 0], &[], 2),
            14 => (&[], &[0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 8, 0], 0),
            15 => (&[4, 0, 4, 0], &[], 1),
            _ => (&[], &[], 0),
        };
        for arg in 0..=u8::MAX {
            let encoded = [b"SHK\x01".as_slice(), before, &[op, arg], after].concat();
            let expected = if op > 15 {
                Err(Error::UnknownOpcode)
            } else if arg > max_arg {
                Err(Error::InvalidOperand)
            } else {
                Ok(())
            };
            let actual = Program::validate(&encoded).map(|_| ());
            assert_eq!(actual, expected, "opcode {op}, operand {arg}");
        }
    }
}

#[test]
fn bad_stacks_fail_before_any_facts_are_supplied() {
    rejected(&[], Error::InvalidResult);
    rejected(&[1, 0, 1, 1], Error::InvalidResult);
    rejected(&[2, 0], Error::TypeMismatch);
    rejected(&[3, 0], Error::TypeMismatch);
    rejected(&[1, 0, 6, 0], Error::StackUnderflow);
    rejected(&[4, 0, 2, 0, 12, 0], Error::StackUnderflow);
    rejected(&[2, 0, 5, 0], Error::TypeMismatch);
    rejected(&[3, 0, 2, 0, 8, 0], Error::TypeMismatch);
    rejected(&[2, 0, 3, 0, 9, 0], Error::TypeMismatch);
    for relation in 0..=1 {
        rejected(&[4, 0, 15, relation], Error::StackUnderflow);
        rejected(&[0, 1, 4, 0, 15, relation], Error::TypeMismatch);
        rejected(&[4, 1, 3, 0, 15, relation], Error::TypeMismatch);
    }

    // Every sum comparison needs three words, even if the first
    // addend alone already exceeds the limit.
    for relation in 0..=2 {
        rejected(&[4, 1, 4, 0, 13, relation], Error::StackUnderflow);
        rejected(&[0, 1, 4, 0, 4, 0, 13, relation], Error::TypeMismatch);
        rejected(&[4, 1, 3, 0, 4, 0, 13, relation], Error::TypeMismatch);
        rejected(&[4, 1, 4, 0, 0, 0, 13, relation], Error::TypeMismatch);
    }
}

#[test]
fn wide_literals_require_exactly_eight_bytes_and_no_short_encoding() {
    let wide = [14, 0, 0, 1, 0, 0, 0, 0, 0, 0];
    for len in 2..wide.len() {
        rejected(&wide[..len], Error::TruncatedInstruction);
    }
    rejected(&[14, 1], Error::InvalidOperand);
    for small in [0, 1, 255] {
        rejected(&[14, 0, small, 0, 0, 0, 0, 0, 0, 0], Error::InvalidOperand);
    }

    // Compare a fact with the first wide value, an asymmetric byte
    // pattern, and bytes that would all be unknown opcodes.
    for (payload, n) in [
        ([0, 1, 0, 0, 0, 0, 0, 0], 256),
        ([1, 2, 3, 4, 5, 6, 7, 8], 0x0807_0605_0403_0201),
        ([255; 8], u64::MAX),
    ] {
        let mut code = vec![2, 0, 14, 0];
        code.extend(payload);
        code.extend([8, 0]);
        let encoded = bytes(&code);
        let p = Program::validate(&encoded).unwrap();
        assert_eq!(p.instruction_count(), 3);
        assert_eq!(p.requirements().stack_depth, 2);
        for word in [n, n - 1] {
            let facts = Facts {
                words: &[word],
                ..Facts::default()
            };
            assert_eq!(p.evaluate(facts, 3), Ok(word == n));
        }
    }
}

#[test]
fn bit_relations_distinguish_all_from_any_including_an_empty_mask() {
    let high = 1 << 63;
    for (held, requested, all, any) in [
        (0, 0, true, false),
        (u64::MAX, 0, true, false),
        (0, high, false, false),
        (high | 1, high, true, true),
        (high, high | 1, false, true),
        (high, 1, false, false),
        (u64::MAX, u64::MAX, true, true),
    ] {
        let facts = Facts {
            words: &[held, requested],
            ..Facts::default()
        };
        for (arg, expected) in [(0, all), (1, any)] {
            let encoded = bytes(&[2, 0, 2, 1, 15, arg]);
            let p = Program::validate(&encoded).unwrap();
            assert_eq!(p.evaluate(facts, 3), Ok(expected));
        }
    }
}

#[test]
fn stack_limit_is_inclusive_and_counts_live_values() {
    let mut code = [0, 1].repeat(MAX_STACK_DEPTH);
    code.extend([6, 0].repeat(MAX_STACK_DEPTH - 1));
    let encoded = bytes(&code);
    let program = Program::validate(&encoded).unwrap();
    assert_eq!(program.evaluate(Facts::default(), usize::MAX), Ok(true));

    // The extra push overflows before the first reduction.
    code.splice(0..0, [0, 1]);
    code.extend([6, 0]);
    rejected(&code, Error::StackOverflow);
}

#[test]
fn instruction_limit_and_budget_are_independent() {
    let mut code = vec![0, 1];
    code.extend([5, 0].repeat(MAX_INSTRUCTIONS - 1));
    let encoded = bytes(&code);
    let program = Program::validate(&encoded).unwrap();
    assert_eq!(program.instruction_count(), 1024);
    assert_eq!(
        program.evaluate(Facts::default(), 1023),
        Err(Error::BudgetExceeded)
    );
    assert_eq!(program.evaluate(Facts::default(), 1024), Ok(false));

    code.extend([5, 0]);
    rejected(&code, Error::TooLong);
}

#[test]
fn wide_payloads_do_not_count_as_instructions() {
    // Two literals, then a test of containment, then 1,021 negations.
    // This exceeds the old byte limit by eight bytes at exactly 1,024 steps.
    let mut code = vec![14, 0, 0, 0, 0, 0, 0, 0, 0, 128, 4, 1, 15, 0];
    code.extend([5, 0].repeat(MAX_INSTRUCTIONS - 3));
    let encoded = bytes(&code);
    let p = Program::validate(&encoded).unwrap();
    assert_eq!(p.instruction_count(), MAX_INSTRUCTIONS);
    assert_eq!(
        p.evaluate(Facts::default(), MAX_INSTRUCTIONS - 1),
        Err(Error::BudgetExceeded)
    );
    assert_eq!(p.evaluate(Facts::default(), MAX_INSTRUCTIONS), Ok(true));

    code.extend([5, 0]);
    rejected(&code, Error::TooLong);
    rejected(&vec![0; MAX_PROGRAM_BYTES - 4 + 2], Error::TooLong);
}

#[test]
fn budget_precedes_input_lookup_and_boolean_operators_are_strict() {
    // Even true OR missing and false AND missing require the missing flag.
    for code in [[0, 1, 1, 0, 7, 0], [0, 0, 1, 0, 6, 0]] {
        let encoded = bytes(&code);
        let program = Program::validate(&encoded).unwrap();
        assert_eq!(
            program.evaluate(Facts::default(), 2),
            Err(Error::BudgetExceeded)
        );
        assert_eq!(
            program.evaluate(Facts::default(), 3),
            Err(Error::MissingInput)
        );
    }
    for code in [[2, 0, 4, 0, 8, 0], [3, 0, 3, 0, 9, 0]] {
        let encoded = bytes(&code);
        let program = Program::validate(&encoded).unwrap();
        assert_eq!(
            program.evaluate(Facts::default(), 3),
            Err(Error::MissingInput)
        );
    }
}

#[test]
fn distinct_tables_and_highest_index() {
    // (ids[0] == ids[255] && flags[0]) || words[0] == 255
    let encoded = bytes(&[3, 0, 3, 255, 9, 0, 1, 0, 6, 0, 2, 0, 4, 255, 8, 0, 7, 0]);
    let program = Program::validate(&encoded).unwrap();
    assert_eq!(program.requirements().ids, 256);
    let mut ids = [[0; 16]; 256];
    let run = |ids: &[[u8; 16]], enabled, word| {
        program.evaluate(
            Facts {
                ids,
                flags: &[enabled],
                words: &[word],
            },
            9,
        )
    };
    assert_eq!(run(&ids[..255], true, 255), Err(Error::MissingInput));
    assert_eq!(run(&ids, false, 0), Ok(false));
    assert_eq!(run(&ids, true, 0), Ok(true));
    ids[255][15] = 1;
    assert_eq!(run(&ids, true, 0), Ok(false));
    assert_eq!(run(&ids, false, 255), Ok(true));
}

#[test]
fn sparse_inputs_and_live_window_operands() {
    // Flag 4 stays live while checking a 10-tick window starting at word 255.
    let encoded = bytes(&[1, 4, 2, 255, 4, 10, 2, 0, 12, 0, 6, 0]);
    let program = Program::validate(&encoded).unwrap();
    let needed = program.requirements();
    assert_eq!(
        needed,
        Requirements {
            flags: 5,
            words: 256,
            ids: 0,
            stack_depth: 4,
        }
    );

    // The advertised minimum suffices. The host may supply longer
    // tables, including an unused ID table, without changing the result.
    let flags = vec![true; needed.flags];
    let words = vec![30; needed.words];
    let facts = Facts {
        flags: &flags,
        words: &words,
        ids: &[],
    };
    assert_eq!(program.evaluate(facts, 6), Ok(true));
    let padded = Facts {
        flags: &[true; 256],
        ids: &[[0; 16]],
        ..facts
    };
    assert_eq!(program.evaluate(padded, 6), Ok(true));

    // Extra slots in one table cannot make up for a missing slot in
    // another. Even a false flag at index 4 still requires word 255.
    let short_flags = Facts {
        flags: &flags[..4],
        ..padded
    };
    let short_words = Facts {
        flags: &[false; 256],
        words: &words[..255],
        ..padded
    };
    assert_eq!(program.evaluate(short_words, 5), Err(Error::BudgetExceeded));
    assert_eq!(program.evaluate(short_flags, 6), Err(Error::MissingInput));
    assert_eq!(program.evaluate(short_words, 6), Err(Error::MissingInput));
}

#[test]
fn comparisons_preserve_unsigned_order_and_operand_order() {
    for (op, equal) in [(10, false), (11, true)] {
        let encoded = bytes(&[2, 0, 2, 1, op, 0]);
        let program = Program::validate(&encoded).unwrap();
        for (lhs, rhs, expected) in [(0, u64::MAX, true), (42, 42, equal), (5, 4, false)] {
            let facts = Facts {
                words: &[lhs, rhs],
                ..Facts::default()
            };
            assert_eq!(program.evaluate(facts, 3), Ok(expected));
        }
    }
}

#[test]
fn window_agrees_with_widened_endpoint_arithmetic() {
    let encoded = bytes(&[2, 0, 2, 1, 2, 2, 12, 0]);
    let program = Program::validate(&encoded).unwrap();
    let edges = [0, 1, 2, 3, u64::MAX - 1, u64::MAX];
    for start in edges {
        for width in edges {
            for now in edges {
                // Use a wider type for the mathematical endpoint, independently
                // of the interpreter's checked subtraction.
                let end = u128::from(start) + u128::from(width);
                let expected = start <= now && u128::from(now) < end;
                let facts = Facts {
                    words: &[start, width, now],
                    ..Facts::default()
                };
                assert_eq!(program.evaluate(facts, 4), Ok(expected));
            }
        }
    }
}
