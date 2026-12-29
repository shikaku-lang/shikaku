//! What can one byte operation do to the stack or the pair budget?
//! Exercise the same [step](../bytes.rs) as validation and evaluation.
//! The stack check varies the input tags and depth. The arithmetic check
//! varies all 64 bits of each bound. Only the content check uses a small
//! model of the borrowed values, with up to two bytes per input.

use super::*;
use crate::{MAX_STACK_DEPTH, proofs::arbitrary_stack};

// Start at any legal depth with arbitrary live operands. An empty
// view at slot zero is enough to distinguish a valid index from a
// missing one. Check nonempty contents separately below. Four unwindings
// cover initialization of up to three live slots and the loop exit.
#[kani::proof]
#[kani::unwind(4)]
fn byte_stack() {
    let depth = kani::any_where(|n| *n <= MAX_STACK_DEPTH);
    let mut stack = arbitrary_stack(depth);
    let op = kani::any_where(|n| (16..=18).contains(n));
    let mut source = Source::Evaluate {
        views: &[&[]],
        locals: &[],
    };
    let arg = kani::any();
    let result = source
        .step(&mut stack, op, arg)
        .and_then(|v| stack.push(v).map_err(Error::Vm));

    // The shared loop pushes one result after a successful operation.
    // Load, length, and equality pop zero, one, and two slots respectively.
    assert!(stack.len <= MAX_STACK_DEPTH);
    if op != 16 && arg != 0 {
        assert!(result == Err(Error::Vm(VmError::InvalidOperand)));
    }
    if result.is_ok() {
        assert!(stack.len + usize::from(op - 16) == depth + 1);
    }
    kani::cover!(result.is_ok(), "successful byte step");
    kani::cover!(result == Err(Error::Vm(VmError::StackOverflow)), "overflow");
    kani::cover!(
        result == Err(Error::Vm(VmError::StackUnderflow)),
        "underflow"
    );
    kani::cover!(
        result == Err(Error::Vm(VmError::TypeMismatch)),
        "wrong sort"
    );
    kani::cover!(
        result == Err(Error::Vm(VmError::MissingInput)),
        "missing view"
    );
}

// Use two sorted descriptors at opposite ends of the slot space.
// Each lookup visits at most two rows. Copying an eight-byte bound
// may require eight iterations plus the loop exit.
#[kani::proof]
#[kani::unwind(9)]
fn byte_charge() {
    let (a, b, used): (u64, u64, u64) = kani::any();
    let mut rows = [0; 20];
    rows[1] = u8::from(kani::any::<bool>());
    rows[2..10].copy_from_slice(&a.to_le_bytes());
    rows[10] = 255;
    rows[11] = u8::from(kani::any::<bool>());
    rows[12..20].copy_from_slice(&b.to_le_bytes());

    // Both contract kinds expose the same maximum. Widen the operands
    // to model the exact sum of the previous charge and the smaller
    // maximum, which together need at most 65 bits.
    let mut pairs = used;
    let mut source = Source::Validate {
        rows: &rows,
        pairs: &mut pairs,
        locals: &[],
    };
    let mut stack = arbitrary_stack(0);
    stack.push(Value::Bytes(0)).unwrap();
    stack.push(Value::Bytes(255)).unwrap();
    let result = source.step(&mut stack, 18, 0);
    let total = u128::from(used) + u128::from(if a < b { a } else { b });
    if total <= u128::from(u64::MAX) {
        assert!(matches!(result, Ok(Value::Flag(_))));
        assert!(u128::from(pairs) == total);
    } else {
        assert!(matches!(result, Err(Error::PairOverflow)));
        assert!(pairs == used);
    }
    kani::cover!(result.is_ok() && pairs == u64::MAX, "exactly full");
    kani::cover!(result.is_err(), "charge overflows");
}

// Compare every prefix of two arbitrary two-byte buffers. The
// reference test only inspects positions inside both prefixes. The
// stack setup again needs at most four unwindings, enough also for
// comparing up to two bytes and leaving the comparison loop.
#[kani::proof]
#[kani::unwind(4)]
fn byte_views() {
    let (a, b): ([u8; 2], [u8; 2]) = kani::any();
    let m = kani::any_where(|n| *n <= a.len());
    let n = kani::any_where(|n| *n <= b.len());
    let views = [&a[..m], &b[..n]];
    let mut source = Source::Evaluate {
        views: &views,
        locals: &[],
    };
    let mut stack = arbitrary_stack(0);

    // A length query consumes one reference. Push both references
    // for equality, which consumes both without changing either view.
    let left = source.step(&mut stack, 16, 0).unwrap();
    let right = source.step(&mut stack, 16, 1).unwrap();
    stack.push(left).unwrap();
    assert!(matches!(source.step(&mut stack, 17, 0), Ok(Value::Word(k)) if k == m as u64));
    stack.push(left).unwrap();
    stack.push(right).unwrap();
    let result = source.step(&mut stack, 18, 0);
    let same = m == n && (m == 0 || a[0] == b[0]) && (m < 2 || a[1] == b[1]);
    assert!(matches!(result, Ok(Value::Flag(value)) if value == same));
    assert!(stack.len == 0);
    kani::cover!(same && m == 2, "full match");
    kani::cover!(m == 1 && n == 2 && a[0] == b[0], "trailing byte");
    kani::cover!(
        m == 2 && n == 2 && a[0] == b[0] && !same,
        "second byte differs"
    );
}
