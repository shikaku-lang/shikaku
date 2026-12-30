//! Can [a narrow quota](../../examples/narrow.shk) accept a five-bit
//! sum while denying a five-bit counter? Check the VM and generated
//! Rust on all 16 x 16 x 32 valid inputs and out-of-range host words.

use shikaku::{Error, Facts, Program, Requirements};

#[path = "fixtures/narrow_aot.rs"]
mod direct;
#[path = "fixtures/narrow.rs"]
mod generated;
#[path = "fixtures/narrow_cases.rs"]
mod narrow_cases;

// Start with the ordinary quota decision. Each subsequent group reads
// one unmodified slot, compares it to 2^width - 1, and conjoins the
// result with the running decision. Each check leaves one Boolean.
const PROGRAM: [u8; 36] = [
    0x53, 0x48, 0x4b, 1, // header
    2, 0, 2, 1, 2, 2, 13, 2, // used + request <= limit
    2, 0, 4, 15, 11, 0, 6, 0, // used <= 15
    2, 1, 4, 15, 11, 0, 6, 0, // request <= 15
    2, 2, 4, 31, 11, 0, 6, 0, // limit <= 31
];

#[test]
fn exact_sum_requires_all_three_widths() {
    // CI passes the compiler output. Keep the literal independent so
    // a Rust-only checkout also exercises the complete program.
    if let Some(path) = std::env::var_os("SHIKAKU_NARROW_FILE") {
        assert_eq!(std::fs::read(path).unwrap(), PROGRAM);
    }
    let program = Program::validate(&PROGRAM).unwrap();
    narrow_cases::for_each(|words, expected| {
        let facts = Facts {
            words: &words,
            ..Facts::default()
        };
        assert_eq!(program.evaluate(facts, 16), Ok(expected), "{words:?}");
        let [used, request, limit] = words;
        let inputs = direct::Inputs {
            q: direct::Quota {
                used,
                request,
                limit,
            },
        };
        assert_eq!(inputs.fits(), expected, "{words:?}");
        assert_eq!(generated::allowed([], words, []), expected, "{words:?}");
    });
}

#[test]
fn guards_cost_four_steps_each_without_growing_the_peak() {
    // Three loads and a comparison cost four instructions. Each of
    // the three guards adds four more. The running decision plus a
    // word and its bound fit the original three-operand peak.
    let program = Program::validate(&PROGRAM).unwrap();
    assert_eq!(program.instruction_count(), 16);
    assert_eq!(
        program.requirements(),
        Requirements {
            flags: 0,
            words: 3,
            ids: 0,
            stack_depth: 3,
        }
    );

    // The first word is out of range. This is a denial only after
    // admission: the budget and all three slots are still required.
    let mut facts = Facts {
        words: &[16, 0],
        ..Facts::default()
    };
    assert_eq!(program.evaluate(facts, 16), Err(Error::MissingInput));
    facts.words = &[16, 0, 16];
    assert_eq!(program.evaluate(facts, 15), Err(Error::BudgetExceeded));
    assert_eq!(program.evaluate(facts, 16), Ok(false));
}
