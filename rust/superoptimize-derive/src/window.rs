//! Lower the three register updates chosen by the offline solver.
//!
//! The input registers X and Y may be overwritten. Z holds the wrapped
//! result, which must survive the window. The only other live output
//! is the high bit of X. Every allowed gate works one bit at a time,
//! so eight sign triples suffice to check this output for all words.

use quote::{ToTokens, quote};
use syn::Ident;

// The grammar includes OR even when neither selected witness uses it.
#[derive(Clone, Copy)]
#[allow(dead_code)]
pub(super) enum Gate {
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy)]
pub(super) enum Input {
    X,
    Y,
    Z,
}

#[derive(Clone, Copy)]
pub(super) enum Update {
    X(Gate, Input),
    Y(Gate, Input),
}

pub(super) struct Window(pub(super) [Update; 3]);

impl Window {
    pub(super) fn sign_mask(self, x: &Ident, y: &Ident) -> impl ToTokens {
        // The macro binds x to (z, original x). Track the last write to
        // each register. Since every gate commutes, we can put the older
        // value first and keep the destination first on ties. For x - y
        // this lets LLVM overwrite y before the last read of x.
        let mut regs = [(quote!(#x.1), 0), (quote!(#y), 0), (quote!(#x.0), 0)];
        for (step, update) in self.0.into_iter().enumerate() {
            let (dst, gate, src) = match update {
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
                Gate::And => quote!((#left & #right)),
                Gate::Or => quote!((#left | #right)),
                Gate::Xor => quote!((#left ^ #right)),
            };
            regs[dst] = (next, step + 1);
        }
        // Arithmetic right shift copies the sign through all 32 bits.
        let result = &regs[0].0;
        quote!(#result >> 31)
    }
}
