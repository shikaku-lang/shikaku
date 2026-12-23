//! Prove the safety of a single VM transition independently of the
//! length of the program. The same checks apply after any valid prefix.

use super::*;

// Every operand can have any of the three tags and any payload.
impl kani::Arbitrary for Value {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Flag(kani::any()),
            1 => Self::Word(kani::any()),
            _ => Self::Id(kani::any()),
        }
    }
}

fn arbitrary_stack(len: usize) -> Stack {
    // No instruction can observe more than three live values. All
    // other slots are either overwritten or inaccessible in this step.
    let mut stack = Stack {
        slots: [Value::Flag(false); MAX_STACK_DEPTH],
        len,
    };
    for offset in 1..=3 {
        if let Some(index) = len.checked_sub(offset) {
            stack.slots[index] = kani::any();
        }
    }
    stack
}

// A u8 operand can see at most the first 256 elements of each slice.
// Include every shorter length, so even a missing last slot is possible.
fn prefix<T>(table: &[T; 256]) -> &[T] {
    let len: usize = kani::any_where(|n| *n <= 256);
    &table[..len]
}

fn transition(len: usize) {
    let mut stack = arbitrary_stack(len);
    let op = kani::any();
    let operand = kani::any();

    // Both callers use the same step. Either the validation counters
    // or any one requested fact can be supplied at this point.
    let result = if kani::any() {
        let mut shape = Requirements {
            flags: kani::any(),
            words: kani::any(),
            ids: kani::any(),
            stack_depth: kani::any(),
        };
        step(&mut stack, &mut shape, op, operand)
    } else {
        // A load reads a single table element, so its value can be
        // arbitrary without giving each unread slot a distinct variable.
        let mut flags = [false; 256];
        let mut words = [0; 256];
        let mut ids = [[0; 16]; 256];
        let index = usize::from(operand);
        flags[index] = kani::any();
        words[index] = kani::any();
        ids[index] = kani::any();
        let mut facts = Facts {
            flags: prefix(&flags),
            words: prefix(&words),
            ids: prefix(&ids),
        };

        step(&mut stack, &mut facts, op, operand)
    };

    // Every depth admits at least one successful transition (push a
    // literal, or negate the top flag on a full stack) and one failure.
    assert!(stack.len <= MAX_STACK_DEPTH);
    kani::cover!(result.is_ok(), "successful step");
    kani::cover!(result == Err(Error::MissingInput), "absent fact");
}

// Specializing the depth keeps symbolic indexing out of the solver.
// Generate every depth from zero through the full stack, inclusive.
macro_rules! depths {
    ($($harness:ident),+ $(,)?) => {
        const _: () = assert!([$(stringify!($harness)),+].len() == MAX_STACK_DEPTH + 1);
        depths!(@next 0; $($harness),+);
    };
    (@next $n:expr; $first:ident $(, $rest:ident)*) => {
        #[kani::proof]
        fn $first() { transition($n); }
        depths!(@next $n + 1; $($rest),*);
    };
    (@next $n:expr;) => {};
}

depths!(
    step_00, step_01, step_02, step_03, step_04, step_05, step_06, step_07, step_08, step_09,
    step_10, step_11, step_12, step_13, step_14, step_15, step_16, step_17, step_18, step_19,
    step_20, step_21, step_22, step_23, step_24, step_25, step_26, step_27, step_28, step_29,
    step_30, step_31, step_32,
);

#[kani::proof]
fn final_result() {
    let result = finish(arbitrary_stack(kani::any_where(|n| *n <= MAX_STACK_DEPTH)));
    kani::cover!(result == Ok(true), "allow");
    kani::cover!(result == Ok(false), "deny");
    kani::cover!(result.is_err(), "invalid result");
}
