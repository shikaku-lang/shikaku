//! When does a two-input operation need just one extra sign bit?
//!
//! Sums and differences of signed 32-bit integers fit in 33 bits.
//! Our products also fit after dropping the fractional bits. In each
//! case we can detect overflow by comparing two sign bits.
//! The search chooses how to replace the low word on overflow.

use super::{Operation, Recipe};
use quote::{ToTokens, quote};
use syn::{Block, Error, Expr, Ident, Lit, Pat, Stmt, Type, parse_quote};

/// Match the complete syntax tree so a changed bound, a different
/// rounding rule, or another use of the intermediate fails closed.
/// Parameter names, the local binding, and the panic message may vary.
pub(super) fn recognize(x: &Ident, y: &Ident, ty: &Type, body: &Block) -> syn::Result<Operation> {
    if super::is_i32(ty) {
        let sum: Block = parse_quote!({ #x.saturating_add(#y) });
        if *body == sum {
            return Ok(Operation::Sum);
        }
        let difference: Block = parse_quote!({ #x.saturating_sub(#y) });
        if *body == difference {
            return Ok(Operation::Difference);
        }
    }

    // The signed coefficient width fixes its binary point. For example,
    // a shift of 15 with an i32 coefficient would allow many overflows.
    let (op, shift) = match ty {
        Type::Path(p) if p.qself.is_none() && p.path.is_ident("u8") => {
            (Operation::Scale, quote!(7))
        }
        Type::Path(p) if p.qself.is_none() && p.path.is_ident("i16") => {
            (Operation::Product15, quote!(15))
        }
        _ if super::is_i32(ty) => (Operation::Product31, quote!(31)),
        _ => return Err(Error::new_spanned(ty, "expected i32, i16, or u8")),
    };
    let invalid = || {
        let message = match op {
            Operation::Scale => {
                "expected a widened i32 times u8, shifted right by 7 and clamped to i32"
            }
            Operation::Product15 => {
                "expected a widened i32 times i16, shifted right by 15 and clamped to i32"
            }
            _ => {
                "expected saturating_add, saturating_sub, or a widened i32 product shifted right by 31 and clamped to i32"
            }
        };
        Error::new_spanned(body, message)
    };
    let [Stmt::Local(local), Stmt::Expr(Expr::MethodCall(call), None)] = body.stmts.as_slice()
    else {
        return Err(invalid());
    };
    let Pat::Ident(binding) = &local.pat else {
        return Err(invalid());
    };
    let Some(Expr::Lit(message)) = call.args.first() else {
        return Err(invalid());
    };
    if !message.attrs.is_empty() || !matches!(message.lit, Lit::Str(_)) {
        return Err(invalid());
    }
    let q = &binding.ident;
    let scale: Block = parse_quote!({
        let #q = (i64::from(#x) * i64::from(#y)) >> #shift;
        i32::try_from(#q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect(#message)
    });
    if *body != scale {
        return Err(invalid());
    }
    Ok(op)
}

/// Check both primitive types even when the chosen implementation never
/// uses the original expression. In particular, a type alias named u8
/// could otherwise silently invalidate the 33-bit bound.
pub(super) fn guards(op: Operation, y: &Ident, body: &Block) -> impl ToTokens {
    match op {
        Operation::Sum | Operation::Difference => quote! { let [#y, _] = [#y, 0_i32]; },
        Operation::Scale | Operation::Product15 | Operation::Product31 => {
            let zero = match op {
                Operation::Product15 => quote!(0_i16),
                Operation::Product31 => quote!(0_i32),
                _ => quote!(0_u8),
            };
            quote! {
                let [#y, _] = [#y, #zero];
                let _: i64 = 0_i64;
                // Type-check the caller's expression with the standard
                // traits in scope. A competing conversion or clamp must
                // be rejected even in a crate without the usual prelude.
                if false {
                    extern crate core as __superoptimize_core;
                    #[allow(unused_imports)]
                    use __superoptimize_core::{cmp::Ord as _, convert::{From as _, TryFrom as _}};
                    let _: i32 = #body;
                }
            }
        }
        _ => unreachable!("expected a binary operation"),
    }
}

/// Rebind the two parameter names to the low word and the correction
/// mask. This avoids introducing temporaries that could shadow names
/// in the caller. The mask is zero for a representable result and -1
/// otherwise. See Saturation.lean, Subtract.lean, and Product.lean
/// under lean/superoptimize/ for the corresponding range proofs.
pub(super) fn expression(op: Operation, recipe: Recipe, x: &Ident, y: &Ident) -> impl ToTokens {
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
            // The offline solver chooses a bitwise expression over x, y,
            // and their wrapped result z. Check the very same tokens here
            // and use them below, including in the halving recipes.
            let (wrapped, mask, expected) = if op == Operation::Sum {
                (
                    quote!(#x.wrapping_add(#y)),
                    super::overflow::add(x, y).into_token_stream(),
                    0x18_u8,
                )
            } else {
                (
                    quote!(#x.wrapping_sub(#y)),
                    super::overflow::subtract(x, y).into_token_stream(),
                    0x42_u8,
                )
            };

            // Each bit of a byte is one sign triple, indexed by x+2y+4z.
            // Addition overflows on rows 3 and 4 (equal inputs, z changed).
            // Subtraction needs unequal inputs and z different from x,
            // rows 1 and 6. AND, OR, and XOR never mix rows.
            quote! {
                const _: () = {
                    extern crate core as rust;
                    let #x = (0xf0_u8, 0xaa_u8);
                    let #y = 0xcc_u8;
                    rust::assert!((#mask) == #expected, "invalid synthesized overflow mask");
                };
                let #x = (#wrapped, #x);
                let #y = (#mask) >> 31;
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
