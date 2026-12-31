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
//! Already computed some of the inputs? [`synthesize_from`] finds a
//! shortest way to finish from the available registers. If you know
//! which rows matter directly, use [`synthesize_with_care`].
//!
//! Supply public truth tables at code generation time. Search and
//! lookup depend on them. They never need the runtime operands.
//! The result minimizes logical updates under the register contract
//! below. Machine code size, timing, and disclosure require separate
//! checks after lowering to the target.

/// Truth tables of the original bits x, y, and z. In row order
/// `x + 2*y + 4*z` they alternate every one, two, and four rows.
/// Bitwise expressions over these columns describe all eight inputs.
pub const INPUTS: [u8; 3] = [0xaa, 0xcc, 0xf0];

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

    /// Check the result on all eight original rows without repeating
    /// the search. Supply the same register columns as [`synthesize_from`].
    /// This checks the answer, independently of the cost or how a
    /// caller derived its care mask.
    pub const fn computes(self, target: u8, mut inputs: [u8; 3]) -> bool {
        // Reject unused high bits too, so each sequence has one encoding.
        if self.len() > 5 || self.0 >> (3 + 5 * self.len()) != 0 {
            return false;
        }

        // Gates never mix bit positions. Operating on whole columns
        // simulates all eight rows at once, even with aliased operands.
        let mut i = 0;
        while i < self.len() {
            let (dst, gate, src) = match self.step(i) {
                Some(Update::X(gate, src)) => (0, gate, src),
                Some(Update::Y(gate, src)) => (1, gate, src),
                None => return false,
            };
            let rhs = match src {
                Input::X => inputs[0],
                Input::Y => inputs[1],
                Input::Z => inputs[2],
            };
            inputs[dst] = match gate {
                Gate::And => inputs[dst] & rhs,
                Gate::Or => inputs[dst] | rhs,
                Gate::Xor => inputs[dst] ^ rhs,
            };
            i += 1;
        }
        inputs[0] == target
    }
}

const PROGRAMS: [u32; 128] = include!("boolean/table.rs");

// Check every reachable mask when the crate builds. Use the same
// lookup as callers so a swapped index fails even with valid data.
const _: () = {
    let mut mask = 0_u8;
    loop {
        match synthesize(mask) {
            Some(program) => assert!(program.computes(mask, INPUTS)),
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

/// Find a shortest program for an incompletely specified truth table.
///
/// Set bit `i` of `care` if row `i` must agree with `target`. The caller
/// must establish that every omitted row is unreachable or its result
/// unobservable. Prefer [`synthesize_from`] when earlier computations
/// constrain the inputs. Both masks must be public at synthesis time.
///
/// Every program produces a complete table, even on omitted rows.
/// Compare the shortest program for each possible completion, keeping
/// the lowest numeric table on ties. No solution exists exactly when
/// row zero must return one. With no required rows, returning X is free.
///
/// ```
/// use superoptimize_core::boolean::{INPUTS, synthesize, synthesize_with_care};
///
/// // If X and Y cannot both be set, X | Y and X ^ Y agree.
/// // Omit rows 3 and 7, where both would be set.
/// let [x, y, _] = INPUTS;
/// let care = !(x & y);
/// assert_eq!(synthesize_with_care(x | y, care), synthesize(x ^ y));
/// ```
pub const fn synthesize_with_care(target: u8, care: u8) -> Option<Program> {
    if care == u8::MAX {
        return synthesize(target);
    }

    // Only even tables preserve zero. XOR marks the rows where the
    // completion differs from the request. Read an entry only when
    // none of those differences matter.
    let mut best: Option<Program> = None;
    let mut mask = 0_u8;
    loop {
        if (mask ^ target) & care == 0 {
            let candidate = Program(PROGRAMS[(mask >> 1) as usize]);
            match best {
                Some(previous) if previous.len() <= candidate.len() => {}
                _ => best = Some(candidate),
            }
        }
        if mask == 0xfe {
            return best;
        }
        mask += 2;
    }
}

/// Find a shortest suffix after a fixed computation on three bits.
///
/// For each original input row `i`, bit `i` of `target` is the required
/// answer. Bit `i` of each column in `inputs` gives the value now in X,
/// Y, and Z respectively. Supply public truth tables describing **all**
/// original inputs, including both values of each secret bit.
///
/// Returns `None` if the same register triple needs two different answers
/// or if the all-zero triple needs to produce one. The length excludes
/// the cost of computing the supplied columns.
///
/// ```
/// use superoptimize_core::boolean::{INPUTS, synthesize_from};
///
/// let [x, y, z] = INPUTS;
/// let select = (x & !z) | (y & z);
/// // Clearing X where Z is zero loses the bit we promised to return.
/// assert_eq!(synthesize_from(select, [x & z, y, z]), None);
/// // Clear it where Z is one instead. The suffix only needs two updates.
/// let live = [x & !z, z, y];
/// let suffix = synthesize_from(select, live).unwrap();
/// assert_eq!(suffix.len(), 2);
/// assert!(suffix.computes(select, live));
/// ```
pub const fn synthesize_from(target: u8, inputs: [u8; 3]) -> Option<Program> {
    // Group the original rows by the state visible to the suffix.
    // A bit in zeros or ones records a demand on that *new* row.
    let [x, y, z] = inputs;
    let mut zeros = 0_u8;
    let mut ones = 0_u8;
    let mut i = 0;
    while i < 8 {
        let row = ((x >> i) & 1) | (((y >> i) & 1) << 1) | (((z >> i) & 1) << 2);
        if target & (1 << i) == 0 {
            zeros |= 1 << row;
        } else {
            ones |= 1 << row;
        }
        i += 1;
    }

    // Equal states stay equal under every subsequent update. Only
    // states with neither demand are free to take either answer.
    if ones & zeros != 0 {
        return None;
    }
    synthesize_with_care(ones, ones | zeros)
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
    fn every_target_and_care_mask() {
        // Reconstruct each completion from the instructions on single
        // bits. Compare every encoding, including arbitrary answers on
        // the ignored rows of each of the 3^8 partial specifications.
        let completions = PROGRAMS.map(|word| {
            let p = Program(word);
            let mut output = 0_u8;
            for i in 0..8 {
                if run(p, i & 1 != 0, i & 2 != 0, i & 4 != 0) {
                    output |= 1 << i;
                }
            }
            (output, p)
        });
        for target in 0..=u8::MAX {
            for care in 0..=u8::MAX {
                let expected = completions
                    .iter()
                    .filter(|(out, _)| out & care == target & care)
                    .min_by_key(|(out, p)| (p.len(), *out))
                    .map(|&(_, p)| p);
                assert_eq!(synthesize_with_care(target, care), expected);
            }
        }
    }

    #[test]
    fn suffixes_agree_with_direct_execution() {
        let [x, y, z] = INPUTS;
        // Include a permutation, a reversible prefix, both ways of
        // masking a selector, aliased inputs, and a constant. Supplying
        // a one even on row zero can make an otherwise impossible
        // target feasible.
        for live in [
            INPUTS,
            [y, z, x],
            [x ^ y, y, z],
            [x & y, x | y, z],
            [x & !z, z, y],
            [x & z, z, y],
            [x, x, z],
            [x, y, 0xff],
        ] {
            for target in 0..=u8::MAX {
                // Try all witnesses on the original rows. No grouping
                // by live state or explicit care mask is needed here.
                let expected = PROGRAMS
                    .iter()
                    .map(|&word| Program(word))
                    .filter(|p| p.computes(target, live))
                    .min_by_key(|p| p.len());
                assert_eq!(synthesize_from(target, live), expected);
            }
        }
    }

    #[test]
    fn reject_invalid_length_code_padding_and_binding() {
        assert!(Program(0).computes(0xaa, INPUTS));
        assert!(!Program(6).computes(0xaa, INPUTS));
        assert!(!Program(1 | (18 << 3)).computes(0xaa, INPUTS));
        assert!(!Program(1 << 31).computes(0xaa, INPUTS));
        assert!(!synthesize(0x18).unwrap().computes(0x42, INPUTS));
    }
}
