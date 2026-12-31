//! How few bitwise updates compute a three-input truth table?
//!
//! Number each row by `x + 2*y + 4*z` for bits x, y, z. Bit i of a mask
//! gives the desired result on row i. For example, signed addition
//! overflows when the operands have the same sign and the wrapped sum
//! has the opposite sign. Given those three sign bits, only rows 3 and 4
//! overflow, so the mask is `(1 << 3) | (1 << 4) = 0x18`.
//!
//! ```
//! use superoptimize_core::boolean::{synthesize, Gate, Input, Update};
//!
//! let program = synthesize(0x18).unwrap();
//! assert_eq!(program.len(), 3);
//! assert_eq!(program.step(0), Some(Update::X(Gate::Xor, Input::Z)));
//! assert_eq!(program.step(1), Some(Update::Y(Gate::Xor, Input::Z)));
//! assert_eq!(program.step(2), Some(Update::X(Gate::And, Input::Y)));
//! ```
//!
//! Supply a public function mask at code generation time. The table
//! lookup depends on this mask. It never needs the runtime operands.
//! The result minimizes logical updates under the register contract
//! below. Machine code size, timing, and disclosure require separate
//! checks after lowering to the target.

/// A bitwise gate applied independently at every bit position.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    /// Both bits are set.
    And,
    /// At least one bit is set.
    Or,
    /// Exactly one bit is set.
    Xor,
}

/// The current value of a logical register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    /// Initially x. Holds the answer on exit.
    X,
    /// Initially y. May be discarded on exit.
    Y,
    /// Initially z. Preserved throughout the program.
    Z,
}

/// Combine the old destination with the source, then write the result.
/// The source can be the destination itself. There is no write to Z.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Update {
    /// Update X.
    X(Gate, Input),
    /// Update Y.
    Y(Gate, Input),
}

/// A sequence of zero to five updates. Read the final result from X.
///
/// Three bits store the length. Each update has 3 gates, 2 destinations,
/// and 3 sources, so five bits suffice for its 18 possible values.
/// Five updates and the length occupy 28 of the 32 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Program(u32);

impl Program {
    /// Number of register updates.
    pub const fn len(self) -> usize {
        (self.0.to_le_bytes()[0] & 7) as usize
    }

    /// An empty program yields the original X.
    pub const fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// Decode the zero-based update at `index`, or return `None` past
    /// the end. Execute the updates in increasing index order.
    pub const fn step(self, index: usize) -> Option<Update> {
        if index >= self.len() {
            return None;
        }

        // Codes start above the length and run from low to high bits.
        // Each group of six belongs to one gate, with three sources
        // for destination X followed by three for destination Y.
        let code = (self.0 >> (3 + 5 * index)) & 31;
        let gate = match code / 6 {
            0 => Gate::And,
            1 => Gate::Or,
            2 => Gate::Xor,
            _ => return None,
        };
        let src = match code % 3 {
            0 => Input::X,
            1 => Input::Y,
            _ => Input::Z,
        };
        Some(if code % 6 < 3 {
            Update::X(gate, src)
        } else {
            Update::Y(gate, src)
        })
    }

    // Validate the exact word the public decoder reads. Reject unused
    // high bits too, so each instruction sequence has just one encoding.
    const fn valid_for(self, mask: u8) -> bool {
        if self.len() > 5 || self.0 >> (3 + 5 * self.len()) != 0 {
            return false;
        }

        // The three columns of the truth table alternate every one,
        // two, and four rows. The gates never mix bit positions, so a
        // byte computes all rows at once, including aliased operands.
        let mut regs = [0xaa_u8, 0xcc, 0xf0];
        let mut i = 0;
        while i < self.len() {
            let (dst, gate, src) = match self.step(i) {
                Some(Update::X(gate, src)) => (0, gate, src),
                Some(Update::Y(gate, src)) => (1, gate, src),
                None => return false,
            };
            let rhs = match src {
                Input::X => regs[0],
                Input::Y => regs[1],
                Input::Z => regs[2],
            };
            regs[dst] = match gate {
                Gate::And => regs[dst] & rhs,
                Gate::Or => regs[dst] | rhs,
                Gate::Xor => regs[dst] ^ rhs,
            };
            i += 1;
        }
        regs[0] == mask
    }
}

const PROGRAMS: [u32; 128] = include!("boolean/table.rs");

// Check every reachable mask when the crate builds. Use the same
// lookup as callers so a swapped index fails even with valid data.
const _: () = {
    let mut mask = 0_u8;
    loop {
        match synthesize(mask) {
            Some(program) => assert!(program.valid_for(mask)),
            None => panic!("missing Boolean program"),
        }
        if mask == 0xfe {
            break;
        }
        mask += 2;
    }
};

/// Find a shortest program whose final X has truth table `mask`.
///
/// Every gate maps zero inputs to zero, so any mask with bit zero set
/// is impossible and returns `None`. Every other mask has a witness,
/// indexed by its seven remaining bits in a 512-byte table.
pub const fn synthesize(mask: u8) -> Option<Program> {
    if mask & 1 != 0 {
        return None;
    }
    Some(Program(PROGRAMS[(mask >> 1) as usize]))
}

#[cfg(test)]
mod tests {
    use super::*;

    // Evaluate a single row on booleans, independently of the packed
    // truth-table arithmetic used by the generator and const checks.
    fn run(program: Program, mut x: bool, mut y: bool, z: bool) -> bool {
        for i in 0..program.len() {
            let source = |src| match src {
                Input::X => x,
                Input::Y => y,
                Input::Z => z,
            };
            let apply = |lhs, gate, src| match gate {
                Gate::And => lhs && source(src),
                Gate::Or => lhs || source(src),
                Gate::Xor => lhs != source(src),
            };
            match program.step(i).unwrap() {
                Update::X(g, s) => x = apply(x, g, s),
                Update::Y(g, s) => y = apply(y, g, s),
            }
        }
        x
    }

    #[test]
    fn all_masks_and_input_rows() {
        assert_eq!(size_of_val(&PROGRAMS), 512);
        let mut lengths = [0; 6];
        for mask in 0..=u8::MAX {
            let Some(p) = synthesize(mask) else {
                assert_eq!(mask & 1, 1);
                continue;
            };
            assert_eq!(mask & 1, 0);
            assert_eq!(p.is_empty(), mask == 0xaa);
            assert_eq!(p.step(p.len()), None);
            assert_eq!(p.step(usize::MAX), None);
            lengths[p.len()] += 1;
            for row in 0..8 {
                let result = run(p, row & 1 != 0, row & 2 != 0, row & 4 != 0);
                assert_eq!(result, mask & (1 << row) != 0, "mask {mask:#x}, row {row}");
            }
        }
        assert_eq!(lengths, [1, 7, 27, 66, 25, 2]);
    }

    #[test]
    fn reject_invalid_length_code_padding_and_binding() {
        assert!(Program(0).valid_for(0xaa));
        assert!(!Program(6).valid_for(0xaa));
        assert!(!Program(1 | (18 << 3)).valid_for(0xaa));
        assert!(!Program(1 << 31).valid_for(0xaa));
        assert!(!synthesize(0x18).unwrap().valid_for(0x42));
    }
}
