//! Emit the arithmetic shared by the attribute and the measurement probes.
//! Only the probes choose a recipe directly. The attribute always checks
//! the selected recipe and its input bindings before use.

use super::{Operation, Recipe};
use quote::{ToTokens, quote};
use syn::Ident;

/// Emit only the arithmetic chosen by the search. Reuse the parameter
/// as a local binding so the expansion introduces no new identifiers.
pub(super) fn unary(recipe: Recipe, op: Operation, param: &Ident) -> impl ToTokens {
    match recipe {
        Recipe::Xor | Recipe::Add => {
            // Complementing MIN or adding -1 modulo 2^32 gives MAX.
            // In both cases every other input needs a zero mask.
            let (setup, value, mask) = match op {
                // Only MIN has a negative wrapping magnitude.
                Operation::Magnitude => (
                    quote!(let #param = #param.wrapping_abs();),
                    quote!(#param),
                    quote!(#param >> 31),
                ),
                // Only MIN and its wrapping negative are both negative.
                // Keep both in one binding to avoid new names in the caller.
                Operation::Negation => (
                    quote!(let #param = (#param, #param.wrapping_neg());),
                    quote!(#param.1),
                    quote!((#param.0 & #param.1) >> 31),
                ),
                _ => unreachable!("expected a unary saturation correction"),
            };
            let correction = if recipe == Recipe::Xor {
                quote!(#value ^ (#mask))
            } else {
                quote!(#value.wrapping_add(#mask))
            };
            quote!(#setup #correction)
        }
        _ => unreachable!("expected a unary recipe"),
    }
}

/// Rebind the two parameter names to the low word and the correction
/// mask. This avoids introducing temporaries that could shadow names
/// in the caller. The mask is zero for a representable result and -1
/// otherwise. See Saturation.lean, Subtract.lean, and Product.lean
/// under lean/superoptimize/ for the corresponding range proofs.
pub(super) fn binary(op: Operation, recipe: Recipe, x: &Ident, y: &Ident) -> impl ToTokens {
    // On RV32I and Thumb-1 a wide multiply can call an opaque helper.
    // Instead keep (factor, bit, accumulator) in y.
    // After n steps the accumulator is floor(x * (factor mod 2^n) / 2^n).
    // Adding the next selected x and halving moves the denominator to
    // 2^(n+1). Rounding down at each step preserves the final floor.
    let (op, halves) = if recipe == Recipe::Halve && op != Operation::Scale {
        // Both coefficient formats can use the same 31-step recurrence.
        // Shifting the Q15 coefficient left by 16 preserves the multiplier
        // because (y * 2^16) / 2^31 = y / 2^15, including at -1.
        let gain = match op {
            Operation::Product15 => quote!((#y as __superoptimize_core::primitive::i32) << 16),
            Operation::Product31 => quote!(#y),
            _ => unreachable!("expected a signed coefficient"),
        };
        (
            Operation::Difference,
            quote! {
                extern crate core as __superoptimize_core;
                let mut #y = (#gain, 1_i32, 0_i32);
                // The public one-hot counter reaches the sign bit after
                // 31 rotations. The gain shifts arithmetically so the
                // last step sees exactly zero or a replicated sign bit.
                while #y.1 != __superoptimize_core::primitive::i32::MIN {
                    let #x = #x & -(#y.0 & 1);
                    #y.2 = (#x & #y.2).wrapping_add((#x ^ #y.2) >> 1);
                    #y.1 = #y.1.rotate_left(1);
                    #y.0 >>= 1;
                }
                // The sign bit has weight -1. Subtract x directly so
                // MIN never needs to be negated before saturation.
                let #y = (#y.2, #x & #y.0);
                let #x = #y.0;
                let #y = #y.1;
            },
        )
    } else if recipe == Recipe::Halve {
        (
            Operation::Sum,
            quote! {
                // Keep both conversions tied to core even if the caller
                // disables the prelude and defines its own From trait.
                extern crate core as __superoptimize_core;
                #[allow(unused_imports)]
                use __superoptimize_core::convert::From as _;

                let mut #y = (#y, 1_u8, 0_i32);
                while #y.1 != 128 {
                    let #x = #x & -i32::from((#y.0 & #y.1) != 0);
                    // x + a = 2 * (x & a) + (x ^ a). Halve the XOR with
                    // a signed shift to avoid overflowing the sum.
                    #y.2 = (#x & #y.2).wrapping_add((#x ^ #y.2) >> 1);
                    #y.1 <<= 1;
                }
                // Bit 7 contributes one whole x. Clip only this last sum.
                let #x = #x & -i32::from(#y.0 >> 7);
                let #y = #y.2;
            },
        )
    } else {
        (op, quote! {})
    };

    let setup = match op {
        Operation::Sum | Operation::Difference if recipe != Recipe::Wide => {
            // The generated program can clobber x and y, but not the
            // wrapped result z. Check its sign before using it to
            // select an endpoint, including in the halving recipes.
            let (wrapped, window) = if op == Operation::Sum {
                (quote!(#x.wrapping_add(#y)), super::overflow::ADD)
            } else {
                (quote!(#x.wrapping_sub(#y)), super::overflow::SUBTRACT)
            };
            let mask = window.sign_mask(x, y).into_token_stream();

            // Test the emitted i32 sign bit at every input sign triple.
            // Equal signs can overflow in addition, opposite signs in
            // subtraction. In both cases z must change the sign of x.
            let checks = (0..8).map(|row| {
                let left = -(row & 1_i32);
                let right = -((row >> 1) & 1_i32);
                let z = -((row >> 2) & 1_i32);
                let eligible = (left == right) == (op == Operation::Sum);
                let expected = -i32::from(eligible && left != z);
                quote! {{
                    let #x = (#z, #left);
                    let #y = #right;
                    rust::assert!(#mask == #expected, "invalid synthesized overflow mask");
                }}
            });
            quote! {
                const _: () = {
                    extern crate core as rust;
                    #(#checks)*
                };
                let #x = (#wrapped, #x);
                let #y = #mask;
                let #x = #x.0;
            }
        }
        Operation::Sum
        | Operation::Difference
        | Operation::Scale
        | Operation::Product15
        | Operation::Product31 => {
            // Sums and differences need at most 33 signed bits. Scaling
            // by a byte multiplies by at most 255/128, and each signed
            // coefficient has magnitude at most one. The exact products
            // fit in i64 and their floors after scaling fit in 33 signed
            // bits. The high word therefore repeats bit 32 throughout.
            let wide = if recipe == Recipe::Wide {
                // On Cortex-M3 LLVM predicates both wrapping corrections.
                // Widen first to get the exact result, then use the same
                // 33-bit clipping rule as scaling. Both casts widen and are
                // available in const functions, unlike i64::from.
                // Bind core locally so a caller cannot redirect either cast.
                let operator = match op {
                    Operation::Sum => quote!(+),
                    Operation::Difference => quote!(-),
                    _ => unreachable!("only sums and differences have a wide recipe"),
                };
                quote! {{
                    extern crate core as __superoptimize_core;
                    (#x as __superoptimize_core::primitive::i64)
                        #operator (#y as __superoptimize_core::primitive::i64)
                }}
            } else if recipe == Recipe::Split {
                // Avoid a wide multiply on Thumbv6-M. Write x = 256a + b
                // with 0 <= b <= 255. Then floor(xy/128) is exactly
                // 2ay + floor(by/128). Both products fit in i32 because
                // |a| <= 2^23 and y <= 255. Widen before doubling.
                quote! {
                    2 * i64::from((#x >> 8) * i32::from(#y))
                        + i64::from(((#x & 255) * i32::from(#y)) >> 7)
                }
            } else {
                let shift = match op {
                    Operation::Scale => 7,
                    Operation::Product15 => 15,
                    Operation::Product31 => 31,
                    _ => unreachable!("expected a product"),
                };
                quote! { (i64::from(#x) * i64::from(#y)) >> #shift }
            };
            // Split the two's-complement representation without a
            // narrowing conversion. The byte order is explicit on both
            // sides and the index bounds follow from the eight-byte word.
            quote! {
                let #x = (#wide).to_le_bytes();
                let #y = i32::from_le_bytes([#x[4], #x[5], #x[6], #x[7]]);
                let #x = i32::from_le_bytes([#x[0], #x[1], #x[2], #x[3]]);
                let #y = #y ^ (#x >> 31);
            }
        }
        _ => unreachable!("expected a binary operation"),
    };

    // On positive overflow the low word is negative, so its sign mask
    // XOR MIN is MAX. On negative overflow the low word is nonnegative,
    // giving MIN. LLVM can predicate a blend while retaining the explicit
    // XOR correction as straight-line arithmetic on the same target.
    let result = match recipe {
        // A signed fractional coefficient is in [-1, 1). The single
        // possible overflow is +2^31. Its low word is MIN, so flipping
        // every bit gives MAX. See lean/superoptimize/Product.lean.
        Recipe::Xor if matches!(op, Operation::Product15 | Operation::Product31) => quote!(#x ^ #y),
        Recipe::Xor | Recipe::Split | Recipe::Wide | Recipe::Halve => {
            quote!(#x ^ (#y & (#x ^ (#x >> 31) ^ i32::MIN)))
        }
        Recipe::Blend => quote!((#x & !#y) ^ (#y & ((#x >> 31) ^ i32::MIN))),
        _ => unreachable!("expected a saturation correction"),
    };
    quote!(#halves #setup #result)
}
