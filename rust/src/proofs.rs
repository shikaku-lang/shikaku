//! Prove the safety of a single VM transition independently of the
//! length of the program. The same checks apply after any valid prefix.

use super::*;

// Even a scalar step can start with a byte slot on its stack when
// running a marker 02 program. Include all four tags and payloads.
impl kani::Arbitrary for Value {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Flag(kani::any()),
            1 => Self::Word(kani::any()),
            2 => Self::Id(kani::any()),
            _ => Self::Bytes(kani::any()),
        }
    }
}

pub(super) fn arbitrary_stack(len: usize) -> Stack {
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

    // Only a wide literal can inspect the suffix. Supply every prefix
    // of eight arbitrary payload bytes, with two more bytes to exercise
    // returning the next pair instead of treating it as part of the word.
    let suffix: [u8; 10] = kani::any();
    let len: usize = kani::any_where(|n| *n <= suffix.len());
    let rest = &suffix[..len];

    // Both callers use the same step. Either the validation counters
    // or any one requested fact can be supplied at this point.
    let result = if kani::any() {
        let mut shape = Requirements {
            flags: kani::any(),
            words: kani::any(),
            ids: kani::any(),
            stack_depth: kani::any(),
        };
        step(&mut stack, &mut shape, op, operand, rest)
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

        step(&mut stack, &mut facts, op, operand, rest)
    };

    // Every depth admits at least one successful transition (push a
    // literal, or negate the top flag on a full stack) and one failure.
    assert!(stack.len <= MAX_STACK_DEPTH);
    if let Ok(tail) = result {
        let consumed = if op == 14 { 8 } else { 0 };
        assert!(tail.len() + consumed == rest.len());
    }
    kani::cover!(result.is_ok(), "successful step");
    kani::cover!(result == Err(Error::MissingInput), "absent fact");
}

// Isolate the wire boundary: every payload must be readable in full,
// have no short spelling, and leave the next instruction untouched.
// Stack setup visits three slots. Comparing the returned tail with
// the expected suffix visits at most two bytes. Four unwindings
// include loop exit in both cases.
#[kani::proof]
#[kani::unwind(4)]
fn wide_literal() {
    let n: u64 = kani::any();
    let mut suffix = [0; 10];
    suffix[..8].copy_from_slice(&n.to_le_bytes());
    suffix[8..].copy_from_slice(&[15, 1]);
    let len: usize = kani::any_where(|n| *n <= suffix.len());
    let mut stack = arbitrary_stack(0);
    let result = step(
        &mut stack,
        &mut Requirements::default(),
        14,
        0,
        &suffix[..len],
    );
    if len < 8 {
        assert!(matches!(result, Err(Error::TruncatedInstruction)));
    } else if n <= 255 {
        assert!(matches!(result, Err(Error::InvalidOperand)));
    } else {
        let tail = result.unwrap();
        assert!(tail == &suffix[8..len]);
        assert!(stack.word() == Ok(n));
        assert!(stack.len == 0);
    }
    kani::cover!(len < 8, "short payload");
    kani::cover!(len == 8 && result.is_ok(), "full payload");
    kani::cover!(len == 10 && result.is_ok(), "following pair");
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
