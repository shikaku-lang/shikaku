//! When does a two-input operation need just one extra sign bit?
//!
//! Sums and differences of signed 32-bit integers fit in 33 bits.
//! Our products also fit after dropping the fractional bits. In each
//! case we can detect overflow by comparing two sign bits.
//! The search chooses how to replace the low word on overflow.

use super::Operation;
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
