//! Run the same witness through the in-tree VM and the generated
//! predicate. Build the VM table independently to catch layout changes.

use shikaku::{Error, Facts, Program};

#[path = "../../rust/superoptimize/src/checker.rs"]
mod checker;
use checker::{Inputs, PROGRAM, Shift};

#[test]
fn interpreter_and_attribute_agree() {
    let raw = shikaku::patterns::Program::validate(include_bytes!("pi32v2-asr.shkc")).unwrap();
    assert_eq!(raw.instruction_count(), 82);
    let program = Program::validate(PROGRAM).unwrap();
    assert_eq!(program.instruction_count(), 30);
    assert_eq!(program.requirements().words, 9);
    assert_eq!(
        program.evaluate(Facts::default(), 29),
        Err(Error::BudgetExceeded)
    );

    // r3 receives the first result from r0. Holding both registers
    // fixed leaves three independent five-bit fields to exhaust.
    for a in 1..=32 {
        for b in 1..=32 {
            for c in 1..=32 {
                let shift = |src, count| Shift { src, dst: 3, count };
                let inputs = Inputs {
                    a: shift(0, a),
                    b: shift(3, b),
                    c: shift(0, c),
                };
                let words = [0, 3, a, 3, 3, b, 0, 3, c];
                let facts = Facts {
                    words: &words,
                    ..Facts::default()
                };
                // In the 16-bit immediate encoding, field zero means
                // 32. The low byte holds the opcode and register pair.
                // Encode r3 <- r0, then r3 <- r3 in memory order.
                let hi = |count: u64| 0xa0 | u8::try_from(count % 32).unwrap();
                let pair = [0x8b, hi(a), 0xbb, hi(b)];
                let candidate = [0x8b, hi(c)];
                assert_eq!(
                    raw.evaluate(Facts::default(), &[&pair, &candidate], 82, 0, 18),
                    Ok(inputs.allowed()),
                    "{words:?}"
                );
                assert_eq!(inputs.pack().1, words);
                assert_eq!(
                    program.evaluate(facts, 30),
                    Ok(inputs.allowed()),
                    "{words:?}"
                );
            }
        }
    }
}
