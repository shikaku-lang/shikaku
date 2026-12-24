use shikaku::{Error, Facts, MAX_INSTRUCTIONS, MAX_STACK_DEPTH, Program, Requirements};

fn bytes(code: &[u8]) -> Vec<u8> {
    [b"SHK\x01".as_slice(), code].concat()
}

fn rejected(code: &[u8], expected: Error) {
    assert_eq!(Program::validate(&bytes(code)).unwrap_err(), expected);
}

#[test]
fn only_complete_canonical_encodings_validate() {
    for invalid in [b"".as_slice(), b"SHK", b"SHK\x02\0\0", b"SKH\x01\0\0"] {
        assert_eq!(
            Program::validate(invalid).unwrap_err(),
            Error::InvalidHeader
        );
    }
    rejected(&[0, 1, 5], Error::TruncatedInstruction);
    rejected(&[0, 2], Error::InvalidOperand);
    for op in 5..=12 {
        rejected(&[op, 1], Error::InvalidOperand);
    }
    for op in 13..=u8::MAX {
        rejected(&[op, 0], Error::UnknownOpcode);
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
    // (and flag:4 (within word:255 const:10 word:0))
    // The flag stays live while all three window arguments are on the stack.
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
