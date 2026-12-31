//! Can the same caller select and check an implementation with the
//! attribute disabled? Exercise the public API through the facade so a
//! dependency enabling `derive` cannot change this program's meaning.

use superoptimize::{Error, Goal, Operation, Optimizer, Recipe, Request, Target, targets};

const SECRET: Request = Request {
    operation: Operation::Sum,
    goal: Goal::Speed,
    constant_time: true,
    public_input: false,
};
const PUBLIC: Request = Request {
    public_input: true,
    ..SECRET
};

// The shorter pi32v2 blend has input-dependent predication. Changing
// only the disclosure policy must invalidate each old certificate.
const _: () = {
    assert!(SECRET.verify(Target::Pi32v2, Recipe::Xor));
    assert!(!SECRET.verify(Target::Pi32v2, Recipe::Blend));
    assert!(PUBLIC.verify(Target::Pi32v2, Recipe::Blend));
    assert!(!PUBLIC.verify(Target::Pi32v2, Recipe::Xor));
};

// The same synthesized comparison drives two different corrections.
// The RV32IMAC branch saves two bytes, costs one more instruction,
// and observes both inputs. Only one combination admits it as best.
const _: () = {
    let short = Request {
        operation: Operation::Difference,
        goal: Goal::Size,
        ..PUBLIC
    };
    let fast = Request {
        goal: Goal::Speed,
        ..short
    };
    let hidden = Request {
        public_input: false,
        ..short
    };
    assert!(short.verify(Target::Rv32imac, Recipe::Blend));
    assert!(!fast.verify(Target::Rv32imac, Recipe::Blend));
    assert!(fast.verify(Target::Rv32imac, Recipe::Original));
    assert!(!hidden.verify(Target::Rv32imac, Recipe::Blend));
    assert!(hidden.verify(Target::Rv32imac, Recipe::Xor));
};

#[test]
fn same_search_with_or_without_derive() {
    // Compiling the predicates ahead of time removes interpreter state.
    // Callers can still share an optimizer and use the same error type.
    fn shared<T: Send + Sync>() {}
    shared::<Optimizer>();
    let new: fn() -> Result<Optimizer, Error> = Optimizer::new;
    let search: fn(&Optimizer, Target, Request) -> Result<Option<Recipe>, Error> =
        Optimizer::search;
    let optimizer = new().unwrap();
    let check: fn(Request, Target, Recipe) -> bool = Request::verify;
    for target in targets() {
        for request in [SECRET, PUBLIC] {
            let winner = search(&optimizer, target, request).unwrap().unwrap();
            assert!(check(request, target, winner));
        }
    }
}

#[test]
fn finish_a_full_adder_with_or_without_derive() {
    use superoptimize::boolean::{
        INPUTS, Program, synthesize, synthesize_from, synthesize_with_care,
    };

    // A carry out requires at least two set bits among the operands
    // and the carry in. A half adder already gives us x & y (generate)
    // and x ^ y (propagate). The two can never be set together.
    const SUFFIX: Program = {
        let [x, y, carry_in] = INPUTS;
        let carry_out = (x & y) | (x & carry_in) | (y & carry_in);
        let live = [x & y, x ^ y, carry_in];
        let suffix = synthesize_from(carry_out, live).unwrap();
        assert!(suffix.computes(carry_out, live));
        assert!(synthesize(carry_out).unwrap().len() == 4);
        suffix
    };

    // Generate a carry or propagate the incoming one. Supplying the
    // invariant directly must give the same two-update implementation.
    let [generate, propagate, carry_in] = INPUTS;
    let care = !(generate & propagate);
    let wanted = generate | (propagate & carry_in);
    assert_eq!(synthesize_with_care(wanted, care), Some(SUFFIX));
    assert_eq!(SUFFIX.len(), 2);
}

// With the attribute enabled, compare the arithmetic selected for the
// actual caller with the original saturating operation at both limits.
#[cfg(all(feature = "derive", superoptimize_measured))]
#[test]
fn caller_names_cannot_replace_the_checker() {
    use superoptimize::superoptimize;

    #[superoptimize(speed, constant_time)]
    const fn add(api: i32, #[public] rust: i32) -> i32 {
        api.saturating_add(rust)
    }

    const SUM: i32 = add(i32::MAX, 1);
    assert_eq!(SUM, i32::MAX);
    assert_eq!(add(i32::MIN, -1), i32::MIN);
}
