//! When does a two-input operation need just one extra sign bit?
//!
//! A sum of two signed 32-bit integers fits in 33 bits. So does the
//! product of an i32 and a byte after dropping seven fractional bits.
//! In either case we can detect overflow by comparing two sign bits.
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
        return Err(Error::new_spanned(
            body,
            "expected saturating_add or saturating_sub of the two parameters",
        ));
    }

    let invalid = || {
        Error::new_spanned(
            body,
            "expected a widened i32 times u8, shifted right by 7 and clamped to i32",
        )
    };
    if !matches!(ty, Type::Path(p) if p.qself.is_none() && p.path.is_ident("u8")) {
        return Err(Error::new_spanned(ty, "expected i32 or u8"));
    }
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
        let #q = (i64::from(#x) * i64::from(#y)) >> 7;
        i32::try_from(#q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect(#message)
    });
    if *body != scale {
        return Err(invalid());
    }
    Ok(Operation::Scale)
}

/// Check both primitive types even when the chosen implementation never
/// uses the original expression. In particular, a type alias named u8
/// could otherwise silently invalidate the 33-bit bound.
pub(super) fn guards(op: Operation, y: &Ident, body: &Block) -> impl ToTokens {
    match op {
        Operation::Sum | Operation::Difference => quote! { let [#y, _] = [#y, 0_i32]; },
        Operation::Scale => quote! {
            let [#y, _] = [#y, 0_u8];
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
        },
        _ => unreachable!("expected a binary operation"),
    }
}

/// Rebind the two parameter names to the low word and the correction
/// mask. This avoids introducing temporaries that could shadow names
/// in the caller. The mask is zero for a representable result and -1
/// otherwise. See lean/superoptimize/Saturation.lean for both proofs.
pub(super) fn expression(op: Operation, recipe: Recipe, x: &Ident, y: &Ident) -> impl ToTokens {
    // On RV32I even a 32-bit multiply can call a variable-trace helper.
    // For the seven fractional bits, keep (factor, bit, accumulator) in y.
    // After n steps the accumulator is floor(x * (factor mod 2^n) / 2^n).
    // Adding the next selected x and halving moves the denominator to
    // 2^(n+1). Rounding down at each step preserves the final floor.
    let (op, halves) = if recipe == Recipe::Halve {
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
        Operation::Sum if recipe != Recipe::Wide => {
            // Overflow requires equal input signs and a different sum
            // sign. AND the two changes of sign, then broadcast bit 31.
            quote! {
                let #x = (#x.wrapping_add(#y), #x);
                let #y = ((#x.0 ^ #x.1) & (#x.0 ^ #y)) >> 31;
                let #x = #x.0;
            }
        }
        Operation::Difference if recipe != Recipe::Wide => {
            // Subtraction can overflow only for unlike signs. In that
            // case the wrapped difference changes the minuend's sign.
            // Negating the second operand first would fail at MIN.
            quote! {
                let #x = (#x.wrapping_sub(#y), #x);
                let #y = ((#x.1 ^ #x.0) & (#x.1 ^ #y)) >> 31;
                let #x = #x.0;
            }
        }
        Operation::Sum | Operation::Difference | Operation::Scale => {
            // Two i32 values sum to a signed 33-bit result. The product
            // has magnitude at most 2^31 * 255 < 2^39 before the shift,
            // so its quotient fits too. In either case the high word
            // repeats bit 32. Overflow means bit 31 differs from it.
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
                quote! { (i64::from(#x) * i64::from(#y)) >> 7 }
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
        Recipe::Xor | Recipe::Split | Recipe::Wide | Recipe::Halve => {
            quote!(#x ^ (#y & (#x ^ (#x >> 31) ^ i32::MIN)))
        }
        Recipe::Blend => quote!((#x & !#y) ^ (#y & ((#x >> 31) ^ i32::MIN))),
        _ => unreachable!("expected a saturation correction"),
    };
    quote!(#halves #setup #result)
}
