//! Which parts of a lease survive specialization?
//! [The policy](../../examples/lease.shk) requires two `Lease<JobId>`
//! values, but compares only their deadlines. At equal deadlines the
//! comparison must succeed even when the VM has no identifier table.

use shikaku::{Error, Facts, Program, Requirements};

// After the header, load x.until (word:0) and y.until (word:1), then
// compare them with opcode 11 (le). Neither id:3 nor id:4 is loaded.
const PROGRAM: [u8; 10] = [0x53, 0x48, 0x4b, 1, 2, 0, 2, 1, 11, 0];

#[test]
fn compare_deadlines_without_loading_resources() {
    // CI supplies the actual compiler output; the packaged crate can
    // still run the bytecode and input checks without a Lean toolchain.
    if let Some(path) = std::env::var_os("SHIKAKU_LEASE_FILE") {
        assert_eq!(std::fs::read(path).unwrap(), PROGRAM);
    }
    let p = Program::validate(&PROGRAM).unwrap();
    assert_eq!(p.instruction_count(), 3);
    assert_eq!(
        p.requirements(),
        Requirements {
            flags: 0,
            words: 2,
            ids: 0,
            stack_depth: 2,
        }
    );

    // Equal endpoints distinguish <= from <. Comparing zero with the
    // maximum word in both orders detects swapped or signed operands.
    let run = |words: &[u64], budget| {
        let facts = Facts {
            words,
            ..Facts::default()
        };
        p.evaluate(facts, budget)
    };
    for (x, y) in [(0, 0), (0, u64::MAX), (u64::MAX, 0), (u64::MAX, u64::MAX)] {
        assert_eq!(run(&[x, y], 3), Ok(x <= y));
    }

    // Erasure saves the ID loads, not the second timestamp or comparison.
    assert_eq!(run(&[42], 3), Err(Error::MissingInput));
    assert_eq!(run(&[42, 42], 2), Err(Error::BudgetExceeded));
}
