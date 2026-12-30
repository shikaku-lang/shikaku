//! Can [the quota policy](../../examples/quota.shk) deny a request
//! whose sum needs 65 bits? Compare the interpreter and generated Rust
//! with a widened sum, including a one-byte request at `u64::MAX`.

use shikaku::{Error, Facts, Program, Requirements};

#[path = "fixtures/quota_aot.rs"]
mod direct;
#[path = "fixtures/quota.rs"]
mod generated;
#[path = "fixtures/quota_cases.rs"]
mod quota_cases;

// Pin the bytes independently of the compiler. Only the comparison
// operand varies: used, request, and limit always occupy words 0, 1, and 2.
const fn comparison(relation: u8) -> [u8; 12] {
    [0x53, 0x48, 0x4b, 1, 2, 0, 2, 1, 2, 2, 13, relation]
}

const EQUAL: [u8; 12] = comparison(0);
const STRICT: [u8; 12] = comparison(1);
const PROGRAM: [u8; 12] = comparison(2);

// The window expansion keeps the lower bound live while loading the
// three operands of the window test.
const WINDOW: [u8; 22] = [
    0x53, 0x48, 0x4b, 1, // header
    2, 0, 2, 2, 11, 0, // used <= limit
    2, 0, 2, 1, 2, 2, 12, 0, // within(used, request, limit)
    5, 0, 6, 0, // negate the window and combine both tests
];

#[test]
fn comparison_agrees_with_wide_sum() {
    // CI checks the actual compiler output. The literal also lets a
    // Rust-only build exercise both paths without installing Lean.
    if let Some(path) = std::env::var_os("SHIKAKU_QUOTA_FILE") {
        assert_eq!(std::fs::read(path).unwrap(), PROGRAM);
    }
    let program = Program::validate(&PROGRAM).unwrap();
    let equal = Program::validate(&EQUAL).unwrap();
    let strict = Program::validate(&STRICT).unwrap();
    let window = Program::validate(&WINDOW).unwrap();
    quota_cases::for_each(|words, expected| {
        let facts = Facts {
            words: &words,
            ..Facts::default()
        };
        // Compare in 128 bits even when the sum crosses the word
        // boundary. The window expansion costs nine steps.
        let total = u128::from(words[0]) + u128::from(words[1]);
        let limit = u128::from(words[2]);
        assert_eq!(equal.evaluate(facts, 4), Ok(total == limit), "{words:?}");
        assert_eq!(strict.evaluate(facts, 4), Ok(total < limit), "{words:?}");
        assert_eq!(program.evaluate(facts, 4), Ok(expected), "{words:?}");
        assert_eq!(window.evaluate(facts, 9), Ok(expected), "{words:?}");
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
fn admission_errors_are_not_denials() {
    let program = Program::validate(&PROGRAM).unwrap();
    assert_eq!(program.instruction_count(), 4);
    assert_eq!(
        program.requirements(),
        Requirements {
            flags: 0,
            words: 3,
            ids: 0,
            stack_depth: 3,
        }
    );

    // With both resources short, the budget error takes precedence.
    // Restoring the limit gives a decision: already over quota, even
    // though the request itself costs nothing.
    let mut facts = Facts {
        words: &[101, 0],
        ..Facts::default()
    };
    assert_eq!(program.evaluate(facts, 3), Err(Error::BudgetExceeded));
    assert_eq!(program.evaluate(facts, 4), Err(Error::MissingInput));
    facts.words = &[101, 0, 100];
    assert_eq!(program.evaluate(facts, 3), Err(Error::BudgetExceeded));
    assert_eq!(program.evaluate(facts, 4), Ok(false));
}

// Each VM pass takes four steps plus the loop exit. Fix all three
// comparison programs and leave all 192 input bits symbolic.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn fixed_quota_matches_sum() {
    let program = Program::validate(&PROGRAM).unwrap();
    let equal = Program::validate(&EQUAL).unwrap();
    let strict = Program::validate(&STRICT).unwrap();
    let words: [u64; 3] = kani::any();
    let facts = Facts {
        words: &words,
        ..Facts::default()
    };

    // Two 64-bit counts need at most 65 bits. Convert before adding
    // so the specification stays exact even when the request overflows.
    let total = u128::from(words[0]) + u128::from(words[1]);
    let limit = u128::from(words[2]);
    let fits = total <= limit;
    assert!(equal.evaluate(facts, 4) == Ok(total == limit));
    assert!(strict.evaluate(facts, 4) == Ok(total < limit));
    assert!(program.evaluate(facts, 4) == Ok(fits));
    assert!(generated::allowed([], words, []) == fits);
    kani::cover!(fits, "allow");
    kani::cover!(!fits && total > u128::from(u64::MAX), "wide sum denied");
}
