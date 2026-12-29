//! Minimize a cost over equivalent recipes. The host provides measurements,
//! and the Shikaku VM checks each proposed improvement against the request.
//! No runtime value enters the search.

use crate::{Goal, Options, policy};
use shikaku::{Facts, Program};
use syn::{Meta, Stmt, parse_quote};

#[derive(Clone, Copy)]
pub(super) enum Operation {
    Magnitude,
    Negation,
    Shift(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Recipe {
    Original,
    Xor,
    Add,
    Shift(u8),
}

/// A fixed trace has input-independent control flow and memory addresses.
/// Treat Thumb IT predication conservatively as an observation, too.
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
    arch: Arch,
    magnitude: Saturation,
    negation: Saturation,
    shift: Cost,
}

/// Both saturating operations admit the same choices, but their
/// correction masks and measured costs differ.
struct Saturation {
    original: Cost,
    xor: Cost,
    add: Cost,
}

#[derive(Clone, Copy)]
enum Arch {
    X86_64,
    Aarch64,
    Thumbv6m,
    Thumbv7em,
    Rv32imac,
    Rv64gc,
    Pi32v2,
}

impl Arch {
    // Expand cfg on the consumer. cfg! in the proc macro describes the
    // build host, even when the application is being cross-compiled.
    fn selector(self) -> Meta {
        match self {
            Self::X86_64 => parse_quote!(target_arch = "x86_64"),
            Self::Aarch64 => parse_quote!(all(target_arch = "aarch64", target_endian = "little")),
            Self::Thumbv6m => parse_quote!(all(
                target_arch = "arm",
                target_os = "none",
                target_endian = "little",
                target_abi = "eabi",
                not(target_has_atomic = "32")
            )),
            Self::Thumbv7em => parse_quote!(all(
                target_arch = "arm",
                target_os = "none",
                target_endian = "little",
                target_abi = "eabihf",
                not(target_has_atomic = "64"),
                target_has_atomic = "32"
            )),
            Self::Rv32imac => parse_quote!(all(
                target_arch = "riscv32",
                target_os = "none",
                target_endian = "little",
                not(any(target_feature = "d", target_feature = "f")),
                target_feature = "a",
                target_feature = "m",
                target_feature = "c"
            )),
            Self::Rv64gc => parse_quote!(all(
                target_arch = "riscv64",
                target_os = "none",
                target_endian = "little",
                target_feature = "a",
                target_feature = "m",
                target_feature = "c",
                target_feature = "d",
                target_feature = "f"
            )),
            Self::Pi32v2 => parse_quote!(target_arch = "pi32v2"),
        }
    }
}

// Whole-function bytes and static instruction counts, including returns.
// See tests/superoptimize/probes for the inputs and compiler settings.
// Shift costs use the rescaling probe as a proxy for all immediate counts.
const PROFILES: &[Profile] = &[
    Profile {
        arch: Arch::X86_64,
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
        shift: cost(6, 3, Fixed),
    },
    Profile {
        arch: Arch::Aarch64,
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
        shift: cost(8, 2, Fixed),
    },
    Profile {
        arch: Arch::Thumbv6m,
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
        shift: cost(8, 4, Fixed),
    },
    Profile {
        arch: Arch::Thumbv7em,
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
        shift: cost(8, 4, Fixed),
    },
    Profile {
        arch: Arch::Rv32imac,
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
        shift: cost(4, 2, Fixed),
    },
    Profile {
        arch: Arch::Rv64gc,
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
        shift: cost(4, 2, Fixed),
    },
    Profile {
        arch: Arch::Pi32v2,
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
        shift: cost(4, 2, Unknown),
    },
];

/// Tighten an inclusive bound after each success. Costs are positive,
/// so subtracting one admits only strict improvements. The first of
/// several equal minima wins, independent of the order of evaluation
/// of any runtime argument.
fn best(
    vm: &Program<'_>,
    options: Options,
    public: bool,
    candidates: &[(Recipe, Cost)],
) -> Result<Option<Recipe>, shikaku::Error> {
    let speed = matches!(options.goal, Goal::Speed);
    let mut limit = u64::MAX;
    let mut winner = None;
    for &(recipe, cost) in candidates {
        let inputs = policy::Inputs {
            c: policy::Cost {
                bytes: cost.bytes.into(),
                instructions: cost.instructions.into(),
                known: !matches!(cost.trace, Unknown),
                observes_input: matches!(cost.trace, Input),
            },
            r: policy::Request {
                speed,
                constant_time: options.constant_time,
                public_input: public,
                limit,
            },
        };
        let (flags, words, ids) = inputs.pack();
        let facts = Facts {
            flags: &flags,
            words: &words,
            ids: &ids,
        };
        let fits = vm.evaluate(facts, vm.instruction_count())?;
        #[cfg(test)]
        assert_eq!(fits, inputs.allowed());
        if fits {
            winner = Some(recipe);
            let score = if speed {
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
    Ok(winner)
}

/// The build host can compare all profiles, but only the caller knows
/// its target. Emit cfg branches only for exceptions to the first choice.
pub(super) struct Selection {
    pub default: Recipe,
    pub alternatives: Vec<(Meta, Recipe)>,
    pub guards: Vec<Stmt>,
}

impl Profile {
    fn choose(
        &self,
        vm: &Program<'_>,
        options: Options,
        public: bool,
        op: Operation,
    ) -> Result<Option<Recipe>, shikaku::Error> {
        let costs = match op {
            Operation::Magnitude => &self.magnitude,
            Operation::Negation => &self.negation,
            Operation::Shift(count) => {
                return best(vm, options, public, &[(Recipe::Shift(count), self.shift)]);
            }
        };
        let candidates = [
            (Recipe::Xor, costs.xor),
            (Recipe::Add, costs.add),
            (Recipe::Original, costs.original),
        ];
        best(vm, options, public, &candidates)
    }
}

/// Unmodeled targets can use the first portable recipe for an ordinary
/// request. A constant-time request also requires an admitted profile.
pub(super) fn select(
    options: Options,
    public: bool,
    op: Operation,
    site: &syn::Ident,
) -> syn::Result<Selection> {
    let error = |msg| syn::Error::new(site.span(), msg);
    let vm =
        Program::validate(policy::PROGRAM).map_err(|_| error("invalid Shikaku cost policy"))?;
    let mut default = None;
    let mut alternatives = Vec::new();
    let mut selectors = Vec::new();
    let mut guards = Vec::new();
    let mut custom = Vec::new();
    for profile in PROFILES {
        let Some(recipe) = profile
            .choose(&vm, options, public, op)
            .map_err(|_| error("could not evaluate Shikaku cost policy"))?
        else {
            continue;
        };
        if *default.get_or_insert(recipe) != recipe {
            alternatives.push((profile.arch.selector(), recipe));
        }
        if !options.constant_time {
            continue;
        }
        let selector = profile.arch.selector();
        // On Rust 1.85, bare-metal Armv4T and Armv5TE have the same
        // cfg as Thumbv6-M. Only the latter provides 32-bit atomic loads
        // and stores. Require the type without emitting any operations.
        if matches!(profile.arch, Arch::Thumbv6m) {
            guards.push(parse_quote! {
                #[cfg(#selector)]
                const _: usize = ::core::mem::size_of::<::core::sync::atomic::AtomicU32>();
            });
        }
        // The upstream compiler does not recognize pi32v2 in check-cfg.
        // Test custom targets only after ruling out built-in families.
        if matches!(profile.arch, Arch::Pi32v2) {
            custom.push(selector);
        } else {
            selectors.push(selector);
        }
    }
    let default = default.ok_or_else(|| error("no admissible recipe"))?;
    if options.constant_time {
        guards.push(parse_quote! {
            #[cfg(not(any(#(#selectors),*)))]
            #[allow(unexpected_cfgs)]
            {
                #[cfg(not(any(#(#custom),*)))]
                ::core::compile_error!("no constant_time recipe for this target and input policy");
            }
        });
    }
    Ok(Selection {
        default,
        alternatives,
        guards,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negation_respects_native_saturating_subtraction() {
        let vm = Program::validate(policy::PROGRAM).unwrap();
        for profile in PROFILES {
            // Thumbv7E-M has a shorter saturating subtraction. Every
            // other profile chooses XOR, including ties with ADD.
            let expected = match profile.arch {
                Arch::Thumbv7em => Recipe::Original,
                _ => Recipe::Xor,
            };
            for goal in [Goal::Size, Goal::Speed] {
                for (constant_time, public) in [(false, false), (true, false), (true, true)] {
                    let options = Options {
                        goal,
                        constant_time,
                    };
                    assert_eq!(
                        profile.choose(&vm, options, public, Operation::Negation),
                        Ok(Some(expected))
                    );
                    if constant_time && matches!(profile.arch, Arch::Pi32v2) {
                        assert_eq!(
                            profile.choose(&vm, options, public, Operation::Magnitude),
                            Ok(None)
                        );
                        assert_eq!(
                            profile.choose(&vm, options, public, Operation::Shift(23)),
                            Ok(None)
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn disclosure_and_cost_bounds_match_the_written_policy() {
        let vm = Program::validate(policy::PROGRAM).unwrap();
        // Exercise every assignment of the five flags. Place one cost
        // on each side of the limit, including equality at both ends.
        for mask in 0..32_u8 {
            let [speed, ct, public, known, observes] = [1, 2, 4, 8, 16].map(|bit| mask & bit != 0);
            for limit in 1..=4 {
                let flags = [speed, ct, public, known, observes];
                let words = [4, 2, limit];
                let facts = Facts {
                    flags: &flags,
                    words: &words,
                    ..Facts::default()
                };
                let cost = if speed { 2 } else { 4 };
                let admitted = !ct || (known && (public || !observes));
                assert_eq!(
                    vm.evaluate(facts, vm.instruction_count()),
                    Ok(admitted && cost <= limit)
                );
            }
        }
    }

    #[test]
    fn public_inputs_change_the_cheapest_admissible_recipe() {
        let vm = Program::validate(policy::PROGRAM).unwrap();
        let candidates = [
            (Recipe::Original, cost(1, 1, Unknown)),
            (Recipe::Add, cost(2, 2, Input)),
            (Recipe::Xor, cost(4, 3, Fixed)),
        ];
        let ct = Options {
            goal: Goal::Size,
            constant_time: true,
        };
        assert_eq!(best(&vm, ct, false, &candidates), Ok(Some(Recipe::Xor)));
        assert_eq!(best(&vm, ct, true, &candidates), Ok(Some(Recipe::Add)));
        assert_eq!(best(&vm, ct, false, &candidates[..2]), Ok(None));
        assert_eq!(best(&vm, ct, true, &candidates[..1]), Ok(None));
    }

    #[test]
    fn objectives_can_disagree_and_ties_are_stable() {
        let vm = Program::validate(policy::PROGRAM).unwrap();
        let candidates = [
            (Recipe::Original, cost(6, 2, Unknown)),
            (Recipe::Xor, cost(4, 3, Fixed)),
            (Recipe::Add, cost(4, 3, Fixed)),
        ];
        for (goal, winner) in [(Goal::Size, Recipe::Xor), (Goal::Speed, Recipe::Original)] {
            let options = Options {
                goal,
                constant_time: false,
            };
            assert_eq!(best(&vm, options, false, &candidates), Ok(Some(winner)));
        }
    }
}
