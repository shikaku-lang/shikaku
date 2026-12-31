//! Lower a truth table to Rust at macro expansion time. The bits of
//! the mask describe a function of X, Y, Z in row order x + 2*y + 4*z.
//! Only the host uses the table. No runtime operand selects an entry.

use quote::{ToTokens, quote};
use superoptimize_core::boolean::{
    Gate, INPUTS, Input, Program, Update, synthesize, synthesize_from,
};
use syn::Ident;

// For addition the signs differ from the result on rows 3 and 4.
// For subtraction, rows 1 and 6 have x != y and x != z.
const ADD: u8 = 0x18;
const SUBTRACT: u8 = 0x42;

// Both selection recipes must give the same answer on every original
// row. The blend has already cleared the bits the endpoint replaces.
// Compute its suffix once, while building the macro. Replaying it on
// the original columns checks the answer without deriving a care mask.
const WORD: u8 = INPUTS[0];
const LIMIT: u8 = INPUTS[1];
const MASK: u8 = INPUTS[2];
const SELECT: u8 = (WORD & !MASK) | (LIMIT & MASK);
const BLEND_INPUTS: [u8; 3] = [WORD & !MASK, MASK, LIMIT];
const BLEND: Program = synthesize_from(SELECT, BLEND_INPUTS).expect("lost a required selector bit");
const _: () = assert!(BLEND.computes(SELECT, BLEND_INPUTS));

fn expression(program: Program, inputs: [Vec<impl ToTokens>; 3]) -> impl ToTokens {
    // Track the last write to each register. Since every gate commutes,
    // put the older value first and keep the destination first on ties.
    // For x - y this lets LLVM overwrite y before the last read of x.
    // Represent each value as a nonempty XOR of terms. Keeping a chain
    // flat emits (word ^ sign) ^ MIN instead of word ^ (sign ^ MIN).
    // Grouping the endpoint first made LLVM turn the XOR correction
    // into the blend, losing the two distinct measured implementations.
    let mut regs = inputs.map(|terms| {
        let age = usize::from(terms.len() > 1);
        let parts = terms
            .into_iter()
            .map(ToTokens::into_token_stream)
            .collect::<Vec<_>>();
        (parts, age)
    });
    for step in 0..program.len() {
        let (dst, gate, src) = match program.step(step).expect("checked Boolean instruction") {
            Update::X(gate, src) => (0, gate, src),
            Update::Y(gate, src) => (1, gate, src),
        };
        let src = match src {
            Input::X => 0,
            Input::Y => 1,
            Input::Z => 2,
        };
        let (mut a, mut b) = (&regs[dst], &regs[src]);
        if b.1 < a.1 {
            core::mem::swap(&mut a, &mut b);
        }
        let (left, right) = (&a.0, &b.0);
        let next = match gate {
            Gate::And => vec![quote!(((#(#left)^*) & (#(#right)^*)))],
            Gate::Or => vec![quote!(((#(#left)^*) | (#(#right)^*)))],
            Gate::Xor => [left.as_slice(), right.as_slice()].concat(),
        };
        regs[dst] = (next, step + 2);
    }
    let terms = &regs[0].0;
    quote!(#(#terms)^*)
}

/// The macro binds x to (wrapped result, original x). Only the final
/// sign bit matters here. Copy it through all 32 bits for selection.
pub(super) fn sign_mask(add: bool, x: &Ident, y: &Ident) -> impl ToTokens {
    let bits = expression(
        synthesize(if add { ADD } else { SUBTRACT }).expect("overflow preserves zero"),
        [vec![quote!(#x.1)], vec![quote!(#y)], vec![quote!(#x.0)]],
    );
    quote!(#bits >> 31)
}

/// Select the endpoint on overflow. LLVM can lower the two forms
/// differently. Keep the blend's register order in sync with
/// `BLEND_INPUTS`. The complement belongs to the fixed prefix.
pub(super) fn select(blend: bool, x: &Ident, y: &Ident) -> impl ToTokens {
    let endpoint = vec![quote!((#x >> 31)), quote!(i32::MIN)];
    let value = if blend {
        expression(
            BLEND,
            [vec![quote!((#x & !#y))], vec![quote!(#y)], endpoint],
        )
    } else {
        expression(
            synthesize(SELECT).expect("selection preserves zero"),
            [vec![quote!(#x)], endpoint, vec![quote!(#y)]],
        )
    };

    // At bit zero, vary the word, the endpoint (determined by the word's
    // sign) and the mask independently. Check all 32 bits of each answer.
    let checks = (0..8).map(|row| {
        let negative = row & 2 != 0;
        let word = (row & 1_i32) | if negative { i32::MIN } else { 0 };
        let limit = if negative { i32::MAX } else { i32::MIN };
        let mask = -((row >> 2) & 1_i32);
        let expected = if mask == 0 { word } else { limit };
        quote! {{
            let #x = #word;
            let #y = #mask;
            rust::assert!((#value) == #expected, "invalid synthesized selection");
        }}
    });
    quote! {
        const _: () = {
            extern crate core as rust;
            #(#checks)*
        };
        #value
    }
}

#[cfg(test)]
#[test]
fn blend_keeps_the_measured_updates_and_requires_the_prefix() {
    // Choosing OR instead of XOR would give the same answers but
    // would change the Rust expression used in the measured probes.
    assert_eq!(BLEND.len(), 2);
    assert_eq!(BLEND.step(0), Some(Update::Y(Gate::And, Input::Z)));
    assert_eq!(BLEND.step(1), Some(Update::X(Gate::Xor, Input::Y)));
    assert!(!BLEND.computes(SELECT, [WORD, MASK, LIMIT]));
}

#[cfg(test)]
#[test]
fn overflow_updates_match_the_independent_sat_witnesses() {
    for (mask, expected) in [
        (ADD, crate::overflow::ADD),
        (SUBTRACT, crate::overflow::SUBTRACT),
    ] {
        let program = synthesize(mask).unwrap();
        assert_eq!(program.len(), expected.len());
        for (i, update) in expected.into_iter().enumerate() {
            assert_eq!(program.step(i), Some(update));
        }
    }
}
