//! How do we check a winner without repeating the search?
//!
//! For a secret RV32IMAC subtraction the host proposes XOR. The search
//! finds it by tightening a cost bound after each success. The constant
//! checker instead fixes the bound at the proposed cost and looks for
//! any admissible challenger that would win. Both paths call the same
//! generated Rust predicates on the same public measurements.

use crate::{Goal, Operation, Recipe, Request, Target, checker, policy};

#[cfg(test)]
mod measurements;

/// A fixed trace has input-independent control flow and memory addresses.
/// Treat Arm and pi32v2 predication as observations too. For binary
/// operations every input-dependent trace here depends on both arguments.
#[derive(Clone, Copy)]
enum Trace {
    Unknown,
    Fixed,
    Input,
}

#[derive(Clone, Copy)]
struct Cost {
    bytes: u8,
    instructions: u8,
    trace: Trace,
}

use Trace::{Fixed, Input, Unknown};

const fn cost(bytes: u8, instructions: u8, trace: Trace) -> Cost {
    Cost {
        bytes,
        instructions,
        trace,
    }
}

struct Profile {
    arch: Target,
    magnitude: Saturation,
    negation: Saturation,
    sum: &'static [(Recipe, Cost)],
    difference: &'static [(Recipe, Cost)],
    scale: &'static [(Recipe, Cost)],
    product15: &'static [(Recipe, Cost)],
    product31: &'static [(Recipe, Cost)],
    shift: Cost,
}

/// Magnitude and negation admit the same choices, but their
/// correction masks and measured costs differ.
struct Saturation {
    original: Cost,
    xor: Cost,
    add: Cost,
}

// Whole-function bytes and static instruction counts, including returns.
// See tests/superoptimize/probes for the inputs and compiler settings.
// Shift costs use the rescaling probe as a proxy for all immediate counts.
// Signed products try the mask first on a tie. Count instructions
// at each call site but leave helpers outside the trace model. Thumbv6-M
// can avoid __aeabi_lmul with two small products. On RV32I even a word
// multiply calls a helper. Use seven signed averages and a final sum
// to get a fixed trace there. Signed coefficients use 31 rounds and
// a final difference on both helper targets. Count the loop body once.
const PROFILES: &[Profile] = &[
    Profile {
        arch: Target::X86,
        product15: &[
            (Recipe::Xor, cost(24, 8, Fixed)),
            (Recipe::Original, cost(33, 9, Fixed)),
        ],
        product31: &[
            (Recipe::Xor, cost(20, 7, Fixed)),
            (Recipe::Original, cost(32, 9, Fixed)),
        ],
        difference: &[
            (Recipe::Original, cost(27, 9, Fixed)),
            (Recipe::Xor, cost(39, 15, Fixed)),
            (Recipe::Blend, cost(34, 14, Fixed)),
        ],
        magnitude: Saturation {
            original: cost(30, 12, Input),
            xor: cost(19, 8, Fixed),
            add: cost(19, 8, Fixed),
        },
        negation: Saturation {
            original: cost(25, 9, Fixed),
            xor: cost(16, 7, Fixed),
            add: cost(16, 7, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(26, 8, Fixed)),
            (Recipe::Xor, cost(38, 14, Fixed)),
            (Recipe::Blend, cost(33, 13, Fixed)),
        ],
        scale: &[
            (Recipe::Original, cost(62, 20, Fixed)),
            (Recipe::Xor, cost(36, 12, Fixed)),
        ],
        shift: cost(8, 3, Fixed),
    },
    Profile {
        arch: Target::X86_64,
        product15: &[
            (Recipe::Xor, cost(30, 10, Fixed)),
            (Recipe::Original, cost(32, 8, Fixed)),
        ],
        product31: &[
            (Recipe::Xor, cost(29, 10, Fixed)),
            (Recipe::Original, cost(31, 8, Fixed)),
        ],
        difference: &[
            (Recipe::Original, cost(18, 7, Fixed)),
            (Recipe::Xor, cost(30, 13, Fixed)),
            (Recipe::Blend, cost(24, 10, Fixed)),
        ],
        magnitude: Saturation {
            original: cost(28, 12, Input),
            xor: cost(15, 7, Fixed),
            add: cost(15, 7, Fixed),
        },
        negation: Saturation {
            original: cost(20, 8, Fixed),
            xor: cost(12, 6, Fixed),
            add: cost(12, 6, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(17, 6, Fixed)),
            (Recipe::Xor, cost(29, 12, Fixed)),
            (Recipe::Blend, cost(23, 9, Fixed)),
        ],
        scale: &[
            (Recipe::Original, cost(50, 11, Fixed)),
            (Recipe::Xor, cost(41, 14, Fixed)),
        ],
        shift: cost(6, 3, Fixed),
    },
    Profile {
        arch: Target::Arm,
        product15: &[
            (Recipe::Xor, cost(40, 10, Fixed)),
            (Recipe::Original, cost(48, 12, Input)),
        ],
        product31: &[
            (Recipe::Xor, cost(32, 8, Fixed)),
            (Recipe::Original, cost(44, 11, Input)),
        ],
        difference: &[
            (Recipe::Original, cost(16, 4, Fixed)),
            (Recipe::Xor, cost(40, 10, Input)),
            (Recipe::Blend, cost(40, 10, Input)),
        ],
        magnitude: Saturation {
            original: cost(28, 7, Input),
            xor: cost(24, 6, Input),
            add: cost(24, 6, Input),
        },
        negation: Saturation {
            original: cost(20, 5, Fixed),
            xor: cost(24, 6, Fixed),
            add: cost(24, 6, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(16, 4, Fixed)),
            (Recipe::Xor, cost(40, 10, Input)),
            (Recipe::Blend, cost(40, 10, Input)),
        ],
        scale: &[
            (Recipe::Original, cost(64, 16, Input)),
            (Recipe::Xor, cost(56, 14, Fixed)),
        ],
        shift: cost(16, 4, Fixed),
    },
    Profile {
        arch: Target::Aarch64,
        product15: &[
            (Recipe::Xor, cost(28, 7, Fixed)),
            (Recipe::Original, cost(28, 7, Fixed)),
        ],
        product31: &[
            (Recipe::Xor, cost(24, 6, Fixed)),
            (Recipe::Original, cost(24, 6, Fixed)),
        ],
        difference: &[
            (Recipe::Original, cost(20, 5, Fixed)),
            (Recipe::Xor, cost(36, 9, Fixed)),
            (Recipe::Blend, cost(32, 8, Fixed)),
        ],
        magnitude: Saturation {
            original: cost(24, 6, Fixed),
            xor: cost(16, 4, Fixed),
            add: cost(16, 4, Fixed),
        },
        negation: Saturation {
            original: cost(16, 4, Fixed),
            xor: cost(16, 4, Fixed),
            add: cost(20, 5, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(20, 5, Fixed)),
            (Recipe::Xor, cost(36, 9, Fixed)),
            (Recipe::Blend, cost(32, 8, Fixed)),
        ],
        scale: &[
            (Recipe::Original, cost(40, 10, Fixed)),
            (Recipe::Xor, cost(44, 11, Fixed)),
        ],
        shift: cost(8, 2, Fixed),
    },
    Profile {
        arch: Target::Thumbv6m,
        product15: &[
            (Recipe::Xor, cost(32, 15, Unknown)),
            (Recipe::Original, cost(44, 18, Unknown)),
            (Recipe::Halve, cost(90, 45, Fixed)),
        ],
        product31: &[
            (Recipe::Xor, cost(32, 15, Unknown)),
            (Recipe::Original, cost(44, 19, Unknown)),
            (Recipe::Halve, cost(88, 44, Fixed)),
        ],
        difference: &[
            (Recipe::Original, cost(18, 9, Input)),
            (Recipe::Xor, cost(30, 15, Fixed)),
            (Recipe::Blend, cost(44, 19, Input)),
        ],
        magnitude: Saturation {
            original: cost(36, 15, Input),
            xor: cost(16, 8, Fixed),
            add: cost(16, 8, Fixed),
        },
        negation: Saturation {
            original: cost(24, 9, Input),
            xor: cost(14, 7, Fixed),
            add: cost(14, 7, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(18, 9, Input)),
            (Recipe::Xor, cost(30, 15, Fixed)),
            (Recipe::Blend, cost(44, 19, Input)),
        ],
        scale: &[
            (Recipe::Original, cost(76, 34, Unknown)),
            (Recipe::Xor, cost(42, 20, Unknown)),
            (Recipe::Split, cost(52, 26, Fixed)),
        ],
        shift: cost(8, 4, Fixed),
    },
    Profile {
        arch: Target::Thumbv7m,
        product15: &[
            (Recipe::Xor, cost(28, 10, Fixed)),
            (Recipe::Original, cost(34, 13, Input)),
        ],
        product31: &[
            (Recipe::Xor, cost(24, 8, Fixed)),
            (Recipe::Original, cost(32, 12, Input)),
        ],
        difference: &[
            (Recipe::Original, cost(18, 7, Input)),
            (Recipe::Xor, cost(28, 11, Input)),
            (Recipe::Blend, cost(28, 11, Input)),
            (Recipe::Wide, cost(30, 11, Fixed)),
        ],
        magnitude: Saturation {
            original: cost(24, 11, Input),
            xor: cost(16, 7, Input),
            add: cost(16, 7, Input),
        },
        negation: Saturation {
            original: cost(20, 9, Input),
            xor: cost(14, 6, Fixed),
            add: cost(14, 6, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(18, 7, Input)),
            (Recipe::Xor, cost(26, 11, Input)),
            (Recipe::Blend, cost(26, 11, Input)),
            (Recipe::Wide, cost(30, 11, Fixed)),
        ],
        scale: &[
            (Recipe::Original, cost(52, 18, Input)),
            (Recipe::Xor, cost(40, 14, Fixed)),
        ],
        shift: cost(8, 4, Fixed),
    },
    Profile {
        arch: Target::Thumbv7em,
        product15: &[
            (Recipe::Xor, cost(28, 10, Fixed)),
            (Recipe::Original, cost(34, 13, Input)),
        ],
        product31: &[
            (Recipe::Xor, cost(24, 8, Fixed)),
            (Recipe::Original, cost(32, 12, Input)),
        ],
        difference: &[
            (Recipe::Original, cost(10, 4, Fixed)),
            (Recipe::Xor, cost(28, 11, Input)),
            (Recipe::Blend, cost(28, 11, Input)),
        ],
        magnitude: Saturation {
            original: cost(16, 7, Input),
            xor: cost(16, 7, Input),
            add: cost(16, 7, Input),
        },
        negation: Saturation {
            original: cost(12, 5, Fixed),
            xor: cost(14, 6, Fixed),
            add: cost(14, 6, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(10, 4, Fixed)),
            (Recipe::Xor, cost(26, 11, Input)),
            (Recipe::Blend, cost(26, 11, Input)),
        ],
        scale: &[
            (Recipe::Original, cost(52, 18, Input)),
            (Recipe::Xor, cost(40, 14, Fixed)),
        ],
        shift: cost(8, 4, Fixed),
    },
    Profile {
        arch: Target::Rv32i,
        product15: &[
            (Recipe::Xor, cost(76, 19, Unknown)),
            (Recipe::Original, cost(100, 25, Unknown)),
            (Recipe::Halve, cost(120, 30, Fixed)),
        ],
        product31: &[
            (Recipe::Xor, cost(72, 18, Unknown)),
            (Recipe::Original, cost(100, 25, Unknown)),
            (Recipe::Halve, cost(116, 29, Fixed)),
        ],
        difference: &[
            (Recipe::Original, cost(36, 9, Input)),
            (Recipe::Xor, cost(48, 12, Fixed)),
            (Recipe::Blend, cost(40, 10, Input)),
        ],
        magnitude: Saturation {
            original: cost(44, 11, Input),
            xor: cost(24, 6, Fixed),
            add: cost(24, 6, Fixed),
        },
        negation: Saturation {
            original: cost(32, 8, Input),
            xor: cost(20, 5, Fixed),
            add: cost(20, 5, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(36, 9, Input)),
            (Recipe::Xor, cost(48, 12, Fixed)),
            (Recipe::Blend, cost(40, 10, Input)),
        ],
        scale: &[
            (Recipe::Original, cost(140, 35, Unknown)),
            (Recipe::Xor, cost(88, 22, Unknown)),
            (Recipe::Halve, cost(244, 61, Fixed)),
        ],
        shift: cost(8, 2, Fixed),
    },
    Profile {
        arch: Target::Rv32imac,
        product15: &[
            (Recipe::Xor, cost(26, 10, Fixed)),
            (Recipe::Original, cost(50, 16, Input)),
        ],
        product31: &[
            (Recipe::Xor, cost(24, 9, Fixed)),
            (Recipe::Original, cost(50, 16, Input)),
        ],
        difference: &[
            (Recipe::Original, cost(26, 9, Input)),
            (Recipe::Xor, cost(30, 12, Fixed)),
            (Recipe::Blend, cost(24, 10, Input)),
        ],
        magnitude: Saturation {
            original: cost(36, 11, Input),
            xor: cost(16, 6, Fixed),
            add: cost(16, 6, Fixed),
        },
        negation: Saturation {
            original: cost(26, 8, Input),
            xor: cost(12, 5, Fixed),
            add: cost(14, 5, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(24, 9, Input)),
            (Recipe::Xor, cost(30, 12, Fixed)),
            (Recipe::Blend, cost(24, 10, Input)),
        ],
        scale: &[
            (Recipe::Original, cost(74, 27, Input)),
            (Recipe::Xor, cost(38, 14, Fixed)),
        ],
        shift: cost(4, 2, Fixed),
    },
    Profile {
        arch: Target::Rv64gc,
        product15: &[
            (Recipe::Xor, cost(20, 7, Fixed)),
            (Recipe::Original, cost(20, 7, Input)),
        ],
        product31: &[
            (Recipe::Xor, cost(22, 8, Fixed)),
            (Recipe::Original, cost(20, 7, Input)),
        ],
        difference: &[
            (Recipe::Original, cost(22, 8, Input)),
            (Recipe::Xor, cost(32, 12, Fixed)),
            (Recipe::Blend, cost(26, 10, Input)),
        ],
        magnitude: Saturation {
            original: cost(32, 10, Input),
            xor: cost(16, 6, Fixed),
            add: cost(16, 6, Fixed),
        },
        negation: Saturation {
            original: cost(20, 6, Input),
            xor: cost(14, 5, Fixed),
            add: cost(16, 5, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(22, 8, Input)),
            (Recipe::Xor, cost(32, 12, Fixed)),
            (Recipe::Blend, cost(26, 10, Input)),
        ],
        scale: &[
            (Recipe::Original, cost(36, 12, Input)),
            (Recipe::Xor, cost(30, 11, Fixed)),
        ],
        shift: cost(4, 2, Fixed),
    },
    Profile {
        arch: Target::Pi32v2,
        product15: &[
            (Recipe::Xor, cost(18, 7, Fixed)),
            (Recipe::Original, cost(44, 15, Input)),
        ],
        product31: &[
            (Recipe::Xor, cost(16, 6, Fixed)),
            (Recipe::Original, cost(42, 14, Input)),
        ],
        difference: &[
            (Recipe::Original, cost(28, 12, Input)),
            (Recipe::Xor, cost(22, 11, Fixed)),
            (Recipe::Blend, cost(20, 9, Input)),
        ],
        magnitude: Saturation {
            original: cost(40, 14, Unknown),
            xor: cost(14, 5, Unknown),
            add: cost(14, 5, Unknown),
        },
        negation: Saturation {
            original: cost(34, 12, Input),
            xor: cost(12, 5, Fixed),
            add: cost(12, 5, Fixed),
        },
        sum: &[
            (Recipe::Original, cost(34, 15, Input)),
            (Recipe::Xor, cost(22, 11, Fixed)),
            (Recipe::Blend, cost(20, 9, Input)),
        ],
        scale: &[
            (Recipe::Original, cost(82, 27, Input)),
            (Recipe::Xor, cost(26, 10, Fixed)),
        ],
        shift: cost(4, 2, Unknown),
    },
];

// The fieldless Target discriminant indexes this table. If someone
// reorders profiles, reject the mismatch when compiling the library.
const _: () = {
    assert!(PROFILES.len() == Target::Pi32v2 as usize + 1);
    let mut i = 0;
    while i < PROFILES.len() {
        assert!(PROFILES[i].arch as usize == i);
        i += 1;
    }
};

/// Enumerate all measured targets. A cross compiler can search each
/// profile before its caller selects one with Rust's target configuration.
pub fn targets() -> impl Iterator<Item = Target> {
    PROFILES.iter().map(|profile| profile.arch)
}

impl Saturation {
    // Preserve the original tie order, including XOR before ADD.
    const fn recipes(&self) -> [(Recipe, Cost); 3] {
        [
            (Recipe::Xor, self.xor),
            (Recipe::Add, self.add),
            (Recipe::Original, self.original),
        ]
    }
}

/// Search the measured implementations without allocating. Shikaku
/// compiles the policies to Rust ahead of time, so the optimizer
/// needs no interpreter state.
pub struct Optimizer {
    _private: (),
}

impl Optimizer {
    /// Create a stateless optimizer. This always succeeds. Both public
    /// methods retain their original `Result` types for existing callers.
    pub fn new() -> Result<Self, shikaku::Error> {
        Ok(Self { _private: () })
    }

    /// Find the first cheapest admissible implementation. An invalid source
    /// shift or a profile without an admitted recipe gives `Ok(None)`.
    /// Evaluating either generated predicate is infallible.
    pub fn search(
        &self,
        target: Target,
        request: Request,
    ) -> Result<Option<Recipe>, shikaku::Error> {
        let profile = &PROFILES[target as usize];
        let candidates = match request.operation {
            Operation::Magnitude => &profile.magnitude.recipes()[..],
            Operation::Negation => &profile.negation.recipes()[..],
            Operation::Sum => profile.sum,
            Operation::Difference => profile.difference,
            Operation::Scale => profile.scale,
            Operation::Product15 => profile.product15,
            Operation::Product31 => profile.product31,
            Operation::Shift { first, second } => {
                if !valid_shifts(first, second) {
                    return Ok(None);
                }
                let Some(count) = witness(first, second) else {
                    return Ok(None);
                };
                return Ok(self.best(request, &[(Recipe::Shift(count), profile.shift)]));
            }
        };
        Ok(self.best(request, candidates))
    }

    /// Tighten an inclusive bound after each success. Costs are positive,
    /// so subtracting one admits only strict improvements. The first of
    /// several equal minima wins, independent of the order of evaluation
    /// of any runtime argument.
    fn best(&self, request: Request, candidates: &[(Recipe, Cost)]) -> Option<Recipe> {
        let mut limit = u64::MAX;
        let mut winner = None;
        for &(recipe, cost) in candidates {
            let inputs = request.inputs(cost, limit);
            if inputs.fits() {
                winner = Some(recipe);
                let score = if inputs.r.speed {
                    inputs.c.instructions
                } else {
                    inputs.c.bytes
                };
                let Some(next) = score.checked_sub(1) else {
                    break;
                };
                limit = next;
            }
        }
        winner
    }
}

// Test each decoded count in encoding order. Field zero means 32
// effective shifts, so sign fill is the first candidate we try.
fn witness(first: u8, second: u8) -> Option<u8> {
    core::iter::once(32)
        .chain(1..32)
        .find(|&count| shift_inputs(first, second, count).replaces())
}

// Rust uses nonzero counts less than the word width. The replacement
// is a machine count, with an extra value for shifting out the sign bit.
const fn valid_shifts(first: u8, second: u8) -> bool {
    first > 0 && first < 32 && second > 0 && second < 32
}

const fn shift_inputs(first: u8, second: u8, count: u8) -> checker::Inputs {
    // The expression reads and writes logical r0 throughout.
    const fn shift(count: u8) -> checker::Shift {
        checker::Shift {
            src: 0,
            dst: 0,
            count: count as u64,
        }
    }
    checker::Inputs {
        a: shift(first),
        b: shift(second),
        c: shift(count),
    }
}

impl Request {
    /// Check a certificate against the entire profile, including recipes
    /// rejected during search. The proposed recipe supplies no costs or
    /// trace claims. The check uses generated Rust predicates and works
    /// in a constant expression without running the VM.
    ///
    /// This checks eligibility and minimality within the measured choices.
    /// It does not inspect the caller's final machine code.
    pub const fn verify(self, target: Target, recipe: Recipe) -> bool {
        let profile = &PROFILES[target as usize];
        match self.operation {
            Operation::Magnitude => self.minimum(recipe, &profile.magnitude.recipes()),
            Operation::Negation => self.minimum(recipe, &profile.negation.recipes()),
            Operation::Sum => self.minimum(recipe, profile.sum),
            Operation::Difference => self.minimum(recipe, profile.difference),
            Operation::Scale => self.minimum(recipe, profile.scale),
            Operation::Product15 => self.minimum(recipe, profile.product15),
            Operation::Product31 => self.minimum(recipe, profile.product31),
            Operation::Shift { .. } => {
                // Every immediate has the same modeled cost. Only the
                // count preserving both the word and carry is eligible.
                let Recipe::Shift(count) = recipe else {
                    return false;
                };
                self.verify_shift(count) && self.inputs(profile.shift, u64::MAX).fits()
            }
        }
    }

    /// Check only the shift identity, including the modeled carry bit.
    /// This works even without a target profile. It makes no cost or
    /// disclosure claim and returns false for all other operations.
    pub const fn verify_shift(self, count: u8) -> bool {
        let Operation::Shift { first, second } = self.operation else {
            return false;
        };
        valid_shifts(first, second)
            && count > 0
            && count <= 32
            && shift_inputs(first, second, count).replaces()
    }

    // Search and certificate checking use the same named fields. Both
    // integer casts widen the measurements to the policy's 64-bit words.
    const fn inputs(self, cost: Cost, limit: u64) -> policy::Inputs {
        policy::Inputs {
            c: policy::Cost {
                bytes: cost.bytes as u64,
                instructions: cost.instructions as u64,
                known: !matches!(cost.trace, Unknown),
                observes_input: matches!(cost.trace, Input),
            },
            r: policy::Request {
                speed: matches!(self.goal, Goal::Speed),
                constant_time: self.constant_time,
                public_input: self.public_input,
                limit,
            },
        }
    }

    // Find the named entry first. A different operation may support
    // this recipe even if the current operation does not.
    const fn minimum(self, recipe: Recipe, candidates: &[(Recipe, Cost)]) -> bool {
        let mut index = 0;
        while index < candidates.len() && !recipe.same(candidates[index].0) {
            index += 1;
        }
        if index == candidates.len() {
            return false;
        }
        let winner = candidates[index].1;
        let limit = self.score(winner) as u64;
        if !self.inputs(winner, limit).fits() {
            return false;
        }

        // Use one fixed bound throughout. An earlier challenger wins
        // a tie. A later one must strictly improve on the proposal.
        let mut i = 0;
        while i < candidates.len() {
            let other = candidates[i].1;
            if self.inputs(other, limit).fits()
                && (i < index || self.score(other) < self.score(winner))
            {
                return false;
            }
            i += 1;
        }
        true
    }

    const fn score(self, cost: Cost) -> u8 {
        match self.goal {
            Goal::Size => cost.bytes,
            Goal::Speed => cost.instructions,
        }
    }
}

impl Recipe {
    // Derived PartialEq cannot be called during Rust 1.85 constant evaluation.
    const fn same(self, other: Recipe) -> bool {
        use Recipe::*;
        match (self, other) {
            (Original, Original)
            | (Xor, Xor)
            | (Add, Add)
            | (Blend, Blend)
            | (Split, Split)
            | (Wide, Wide)
            | (Halve, Halve) => true,
            (Shift(x), Shift(y)) => x == y,
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checker::{Inputs, Shift};

    // Check the scan against the expected winner, then offer the const
    // checker every possible recipe. Missing entries, worse costs, later
    // ties and inadmissible traces must fail even when no winner exists.
    fn check(optimizer: &Optimizer, target: Target, request: Request, expected: Option<Recipe>) {
        assert_eq!(
            optimizer.search(target, request),
            Ok(expected),
            "{target:?} {request:?}"
        );
        // The proved scan keeps the first eligible tie. Check the table
        // order independently against both costs. For example, RV32IMAC
        // negation needs five instructions either way, but XOR occupies
        // 12 bytes and ADD occupies 14. Shift has just one candidate.
        let p = &PROFILES[target as usize];
        let entries = match request.operation {
            Operation::Magnitude => &p.magnitude.recipes()[..],
            Operation::Negation => &p.negation.recipes()[..],
            Operation::Sum => p.sum,
            Operation::Difference => p.difference,
            Operation::Scale => p.scale,
            Operation::Product15 => p.product15,
            Operation::Product31 => p.product31,
            Operation::Shift { .. } => &[],
        };
        if !entries.is_empty() {
            let best = entries
                .iter()
                .filter(|(_, c)| request.inputs(*c, u64::MAX).fits())
                .min_by_key(|(_, c)| match request.goal {
                    Goal::Speed => (c.instructions, c.bytes),
                    Goal::Size => (c.bytes, c.instructions),
                })
                .map(|&(recipe, _)| recipe);
            assert_eq!(best, expected, "{target:?} {request:?}");
        }

        let recipes = [
            Recipe::Original,
            Recipe::Xor,
            Recipe::Add,
            Recipe::Blend,
            Recipe::Split,
            Recipe::Wide,
            Recipe::Halve,
        ];
        for recipe in recipes.into_iter().chain((0..=u8::MAX).map(Recipe::Shift)) {
            assert_eq!(
                request.verify(target, recipe),
                Some(recipe) == expected,
                "{target:?} {request:?} {recipe:?}"
            );
        }
    }

    #[test]
    fn every_profile_admits_only_its_first_eligible_minimum() {
        let optimizer = Optimizer::new().unwrap();
        assert_eq!(targets().count(), 11);
        for target in targets() {
            for goal in [Goal::Size, Goal::Speed] {
                for (constant_time, public_input) in
                    [(false, false), (false, true), (true, false), (true, true)]
                {
                    let compare = |operation, expected| {
                        let request = Request {
                            operation,
                            goal,
                            constant_time,
                            public_input,
                        };
                        check(&optimizer, target, request, expected);
                    };
                    let secret = constant_time && !public_input;
                    let sum = match target {
                        Target::Thumbv7m if secret => Recipe::Wide,
                        Target::Thumbv6m
                        | Target::Rv32i
                        | Target::Rv32imac
                        | Target::Rv64gc
                        | Target::Pi32v2
                            if secret =>
                        {
                            Recipe::Xor
                        }
                        Target::Pi32v2 => Recipe::Blend,
                        _ => Recipe::Original,
                    };
                    let scale = match target {
                        Target::X86_64 if matches!(goal, Goal::Speed) => Recipe::Original,
                        Target::Aarch64 => Recipe::Original,
                        // Even public input cannot authorize a helper
                        // whose trace the profile does not model.
                        Target::Thumbv6m if constant_time => Recipe::Split,
                        Target::Rv32i if constant_time => Recipe::Halve,
                        _ => Recipe::Xor,
                    };
                    compare(Operation::Sum, Some(sum));
                    // On RV32IMAC the blend saves two bytes but adds an
                    // instruction and branches on the overflow predicate.
                    let difference = match target {
                        Target::Rv32imac if goal == Goal::Size && !secret => Recipe::Blend,
                        _ => sum,
                    };
                    compare(Operation::Difference, Some(difference));
                    compare(Operation::Scale, Some(scale));

                    for op in [Operation::Product15, Operation::Product31] {
                        let winner = match target {
                            Target::Thumbv6m | Target::Rv32i if constant_time => Recipe::Halve,
                            Target::X86_64 if goal == Goal::Speed => Recipe::Original,
                            Target::Rv64gc if op == Operation::Product31 && !secret => {
                                Recipe::Original
                            }
                            _ => Recipe::Xor,
                        };
                        compare(op, Some(winner));
                    }

                    // Armv7-A and Armv7E-M have a shorter saturating subtraction.
                    // Every other profile chooses XOR, including ties with ADD.
                    let negation = match target {
                        Target::Arm | Target::Thumbv7em => Recipe::Original,
                        _ => Recipe::Xor,
                    };
                    compare(Operation::Negation, Some(negation));

                    // pi32v2 has no trace model for magnitude or shifts.
                    // The three Arm profiles predicate the magnitude.
                    let magnitude = match target {
                        Target::Pi32v2 if constant_time => None,
                        Target::Arm | Target::Thumbv7m | Target::Thumbv7em if secret => None,
                        _ => Some(Recipe::Xor),
                    };
                    compare(Operation::Magnitude, magnitude);
                    let known = !constant_time || target != Target::Pi32v2;
                    compare(
                        Operation::Shift {
                            first: 15,
                            second: 8,
                        },
                        known.then_some(Recipe::Shift(23)),
                    );
                    compare(
                        Operation::Shift {
                            first: 31,
                            second: 1,
                        },
                        known.then_some(Recipe::Shift(32)),
                    );
                }
            }
        }
    }

    #[test]
    fn disclosure_and_cost_bounds_match_the_written_policy() {
        // Exercise every assignment of the five flags. Place one cost
        // on each side of the limit, including equality at both ends.
        for mask in 0..32_u8 {
            let [speed, ct, public, known, observes] = [1, 2, 4, 8, 16].map(|bit| mask & bit != 0);
            for limit in 1..=4 {
                let inputs = policy::Inputs {
                    c: policy::Cost {
                        bytes: 4,
                        instructions: 2,
                        known,
                        observes_input: observes,
                    },
                    r: policy::Request {
                        speed,
                        constant_time: ct,
                        public_input: public,
                        limit,
                    },
                };
                let cost = if speed { 2 } else { 4 };
                let admitted = !ct || (known && (public || !observes));
                assert_eq!(inputs.fits(), admitted && cost <= limit);
            }
        }
    }

    #[test]
    fn rv32imac_subtraction_labels_match_the_branch_proof() {
        // Check both inputs to the policy, including the losing recipe.
        // The Lean model in riscv/Disclosure.lean observes the direction
        // of the blend's BGE. Either operand can change that direction.
        // The XOR correction has no conditional branch.
        let candidates = PROFILES[Target::Rv32imac as usize].difference;
        let request = Request {
            operation: Operation::Difference,
            goal: Goal::Size,
            constant_time: true,
            public_input: false,
        };
        for (recipe, observes) in [(Recipe::Blend, true), (Recipe::Xor, false)] {
            let &(_, cost) = candidates.iter().find(|(r, _)| *r == recipe).unwrap();
            let facts = request.inputs(cost, u64::MAX);
            assert!(facts.c.known);
            assert_eq!(facts.c.observes_input, observes);
            assert_eq!(facts.fits(), !observes);
        }
    }

    #[test]
    fn public_inputs_change_the_cheapest_admissible_recipe() {
        let optimizer = Optimizer::new().unwrap();
        let candidates = [
            (Recipe::Original, cost(1, 1, Unknown)),
            (Recipe::Add, cost(2, 2, Input)),
            (Recipe::Xor, cost(4, 3, Fixed)),
        ];
        let secret = Request {
            operation: Operation::Negation,
            goal: Goal::Size,
            constant_time: true,
            public_input: false,
        };
        let public = Request {
            public_input: true,
            ..secret
        };
        assert_eq!(optimizer.best(secret, &candidates), Some(Recipe::Xor));
        assert_eq!(optimizer.best(public, &candidates), Some(Recipe::Add));
        assert_eq!(optimizer.best(secret, &candidates[..2]), None);
        assert_eq!(optimizer.best(public, &candidates[..1]), None);
    }

    #[test]
    fn objectives_can_disagree_and_ties_are_stable() {
        let optimizer = Optimizer::new().unwrap();
        let candidates = [
            (Recipe::Original, cost(6, 2, Unknown)),
            (Recipe::Xor, cost(4, 3, Fixed)),
            (Recipe::Add, cost(4, 3, Fixed)),
        ];
        for (goal, winner) in [(Goal::Size, Recipe::Xor), (Goal::Speed, Recipe::Original)] {
            let request = Request {
                operation: Operation::Magnitude,
                goal,
                constant_time: false,
                public_input: false,
            };
            assert_eq!(optimizer.best(request, &candidates), Some(winner));
            assert!(request.minimum(winner, &candidates));
            assert!(!request.minimum(Recipe::Add, &candidates));
            assert!(!request.minimum(winner, &[]));
        }
    }

    #[test]
    fn rust_shift_sources_have_a_stricter_range_than_decoded_counts() {
        let optimizer = Optimizer::new().unwrap();
        let shift = |first, second| Request {
            operation: Operation::Shift { first, second },
            goal: Goal::Size,
            constant_time: false,
            public_input: false,
        };
        for invalid in [0, 32, 33, u8::MAX] {
            for request in [shift(invalid, 1), shift(1, invalid)] {
                check(&optimizer, Target::Pi32v2, request, None);
                for count in 0..=u8::MAX {
                    assert!(!request.verify_shift(count));
                }
            }
        }

        // Changing just the candidate shifts the same sign into the
        // result word but leaves the wrong bit in the carry flag.
        let request = shift(31, 1);
        assert!(request.verify_shift(32));
        assert!(!request.verify_shift(31));
        assert!(
            !Request {
                operation: Operation::Sum,
                ..request
            }
            .verify_shift(32)
        );
    }

    fn pair(a: u8, b: u8, c: u8) -> Inputs {
        Inputs {
            a: Shift {
                src: 0,
                dst: 3,
                count: a.into(),
            },
            b: Shift {
                src: 3,
                dst: 3,
                count: b.into(),
            },
            c: Shift {
                src: 0,
                dst: 3,
                count: c.into(),
            },
        }
    }

    #[test]
    fn one_accepted_count_for_every_decoded_pair() {
        for a in 1..=32 {
            for b in 1..=32 {
                let expected = (a + b).min(32);
                assert_eq!(witness(a, b), Some(expected));
                for c in 1..=32 {
                    assert_eq!(pair(a, b, c).replaces(), c == expected);
                }
            }
        }
    }

    #[test]
    fn wrong_register_bindings_are_rejected() {
        let mut source = pair(7, 1, 8);
        source.b.src = 0;
        assert!(!source.replaces());
        let mut live = pair(7, 1, 8);
        live.b.dst = 4;
        assert!(!live.replaces());
        let mut input = pair(7, 1, 8);
        input.c.src = 1;
        assert!(!input.replaces());
        let mut output = pair(7, 1, 8);
        output.c.dst = 4;
        assert!(!output.replaces());
    }
}
