//! Does each operand refer to the binding we plan to use?
//!
//! In a macro expansion, two identifiers spelled `x` can refer to
//! different parameters. Reversing them in a subtraction changes its
//! sign. After matching the source shape, ask rustc to resolve the
//! original uses against distinct local types before emitting any recipe.

use quote::{ToTokens, quote};
use syn::{Block, Error, ExprPath, Ident, Pat, Stmt, visit::Visit};

/// Only bare value paths can be operands in the recognized syntax.
/// Visit in source order, skipping qualified paths such as `i64::from`.
#[derive(Default)]
struct Uses<'a>(Vec<&'a Ident>);

impl<'a> Visit<'a> for Uses<'a> {
    fn visit_expr_path(&mut self, path: &'a ExprPath) {
        if let Some(name) = path.path.get_ident() {
            self.0.push(name);
        }
    }
}

/// Use the spans from the actual body. Rebuilding the uses from the
/// signature would lose precisely the hygiene distinction we need.
/// Check both operands before introducing a product's local, since the
/// caller can legitimately shadow either parameter with that local.
pub(super) fn check(body: &Block, x: &Ident, second: Option<&Ident>) -> syn::Result<impl ToTokens> {
    let mut uses = Uses::default();
    uses.visit_block(body);
    let invalid = || Error::new_spanned(body, "unexpected operand bindings");
    let (left, right, product) = match (second, uses.0.as_slice(), body.stmts.as_slice()) {
        (None, [left], [_]) => (left, None, None),
        (Some(y), [left, right], [_]) => (left, Some((y, right)), None),
        (Some(y), [left, right, read], [Stmt::Local(local), _]) => {
            let Pat::Ident(binding) = &local.pat else {
                return Err(invalid());
            };
            (left, Some((y, right)), Some((&binding.ident, read)))
        }
        _ => return Err(invalid()),
    };
    let bind_right = right.map(|(y, _)| {
        quote! {
            struct Right {}
            let #y = Right {};
        }
    });
    let read_right = right.map(|(_, read)| quote!(let _: Right = #read;));
    let local = product.map(|(name, read)| {
        quote! {
            struct Product {}
            let #name = Product {};
            let _: Product = #read;
        }
    });

    // A constant item is checked even if this function is unused.
    // The marker values never reach the caller's arithmetic.
    Ok(quote! {
        const _: () = {
            struct Left {}
            let #x = Left {};
            #bind_right
            let _: Left = #left;
            #read_right
            #local
        };
    })
}
