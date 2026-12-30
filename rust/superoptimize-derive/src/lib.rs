#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use quote::{ToTokens, quote};
use superoptimize_core::{Goal, Operation, Recipe, Request};
use syn::{
    BinOp, Error, Expr, FnArg, Ident, ItemFn, Lit, Pat, ReturnType, Stmt, Type, parse_quote,
};

mod binary;
mod certificate;
mod overflow;

/// Search for a cheaper equivalent expression and emit a checked recipe.
/// Import this attribute through the `superoptimize` crate.
#[proc_macro_attribute]
pub fn superoptimize(args: TokenStream, item: TokenStream) -> TokenStream {
    let result = syn::parse::<Options>(args).and_then(|options| match options.goal {
        None => syn::parse::<ItemFn>(item.clone()).map(|_| item),
        Some(goal) => expand(syn::parse(item)?, goal, options.constant_time),
    });
    result.unwrap_or_else(|err| err.into_compile_error().into())
}

#[derive(Clone, Copy)]
struct Options {
    goal: Option<Goal>,
    constant_time: bool,
}

impl syn::parse::Parse for Options {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let args = input.parse_terminated(Ident::parse, syn::Token![,])?;
        let Some(first) = args.first() else {
            return Err(input.error("expected size, speed, or none"));
        };
        let goal = match first.to_string().as_str() {
            "size" => Some(Goal::Size),
            "speed" => Some(Goal::Speed),
            "none" => None,
            _ => return Err(Error::new_spanned(first, "expected size, speed, or none")),
        };
        let constant_time = match args.len() {
            1 => false,
            2 if args[1] == "constant_time" && goal.is_some() => true,
            _ => return Err(input.error("only size and speed accept an optional constant_time")),
        };
        Ok(Self {
            goal,
            constant_time,
        })
    }
}

/// Peel unannotated parentheses and the invisible groups around
/// macro_rules! arguments. Keep attributed expressions out of the rule.
fn unparen(mut expr: &Expr) -> &Expr {
    loop {
        expr = match expr {
            Expr::Paren(p) if p.attrs.is_empty() => &p.expr,
            Expr::Group(g) if g.attrs.is_empty() => &g.expr,
            _ => return expr,
        };
    }
}

/// Rust rejects an i32 shift by 32 in a checked build. The ISA encodes
/// it with field zero. Keep those domains separate at the input boundary.
fn shift(expr: &Expr) -> syn::Result<(&Expr, u8)> {
    let err = || Error::new_spanned(expr, "expected a right shift by a literal in 1..=31");
    let Expr::Binary(bin) = unparen(expr) else {
        return Err(err());
    };
    let Expr::Lit(lit) = unparen(&bin.right) else {
        return Err(err());
    };
    let Lit::Int(n) = &lit.lit else {
        return Err(err());
    };
    if !matches!(bin.op, BinOp::Shr(_))
        || !bin.attrs.is_empty()
        || !lit.attrs.is_empty()
        || !n.suffix().is_empty()
    {
        return Err(err());
    }
    let count = n.base10_parse()?;
    if !(1..=31).contains(&count) {
        return Err(err());
    }
    Ok((&bin.left, count))
}

fn is_i32(ty: &Type) -> bool {
    matches!(ty, Type::Path(p) if p.qself.is_none() && p.path.is_ident("i32"))
}

/// Recognize an operation and return the expression it acts on. The
/// caller still has to check that this is the unmodified parameter.
fn operation(body: &Expr) -> syn::Result<(&Expr, Operation)> {
    match unparen(body) {
        Expr::MethodCall(call)
            if call.attrs.is_empty() && call.args.is_empty() && call.turbofish.is_none() =>
        {
            let op = match call.method.to_string().as_str() {
                "saturating_abs" => Operation::Magnitude,
                "saturating_neg" => Operation::Negation,
                _ => {
                    return Err(Error::new_spanned(
                        &call.method,
                        "expected saturating_abs or saturating_neg",
                    ));
                }
            };
            Ok((unparen(&call.receiver), op))
        }
        _ => {
            let (inner, b) = shift(body)?;
            let (x, a) = shift(inner)?;
            Ok((
                unparen(x),
                Operation::Shift {
                    first: a,
                    second: b,
                },
            ))
        }
    }
}

/// Emit only the arithmetic chosen by the search. Reuse the parameter
/// as a local binding so the expansion introduces no new identifiers.
fn expression(recipe: Recipe, op: Operation, param: &Ident) -> impl ToTokens {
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

/// Parse each parameter independently. A private first operand must
/// never short-circuit validation of the annotations on the second.
fn parameter(arg: &FnArg, constant_time: bool) -> syn::Result<(&Ident, &Type, bool)> {
    let bad = || Error::new_spanned(arg, "expected a named integer parameter");
    let FnArg::Typed(arg) = arg else {
        return Err(bad());
    };
    let Pat::Ident(name) = &*arg.pat else {
        return Err(bad());
    };
    if !name.attrs.is_empty() || name.by_ref.is_some() || name.subpat.is_some() {
        return Err(bad());
    }
    let public = match arg.attrs.as_slice() {
        [] => false,
        [attr]
            if constant_time
                && matches!(&attr.meta, syn::Meta::Path(p) if p.is_ident("public")) =>
        {
            true
        }
        _ => {
            return Err(Error::new_spanned(
                arg,
                "expected only an optional #[public] with constant_time",
            ));
        }
    };
    Ok((&name.ident, &arg.ty, public))
}

/// A closed source shape rules out intermediate observers, side effects,
/// and accidental rewrites of a division that truncates toward zero.
fn expand(mut f: ItemFn, goal: Goal, constant_time: bool) -> syn::Result<TokenStream> {
    let sig = &f.sig;
    let bad_sig = || {
        Error::new_spanned(
            sig,
            "expected i32 and an optional i32, i16, or u8 coefficient, returning i32",
        )
    };
    let Some(first) = sig.inputs.first() else {
        return Err(bad_sig());
    };
    let (param, ty, first_public) = parameter(first, constant_time)?;
    if sig.inputs.len() > 2
        || !sig.generics.params.is_empty()
        || sig.variadic.is_some()
        || sig.asyncness.is_some()
        || !is_i32(ty)
        || !matches!(&sig.output, ReturnType::Type(_, ty) if is_i32(ty))
    {
        return Err(bad_sig());
    }
    let body = &f.block;
    let (op, public, second) = if let Some(arg) = sig.inputs.get(1) {
        let (y, ty, second_public) = parameter(arg, constant_time)?;
        let op = binary::recognize(param, y, ty, body)?;
        // Every modeled binary observation can depend on either
        // argument. Only two public inputs authorize that disclosure.
        (op, first_public && second_public, Some(y))
    } else {
        let [Stmt::Expr(expr, None)] = body.stmts.as_slice() else {
            return Err(Error::new_spanned(
                body,
                "expected x.saturating_abs(), x.saturating_neg(), or (x >> A) >> B",
            ));
        };
        let (x, op) = operation(expr)?;
        if !matches!(x, Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident(param))
        {
            return Err(Error::new_spanned(x, "expected the input parameter"));
        }
        (op, first_public, None)
    };

    let request = Request {
        operation: op,
        goal,
        constant_time,
        public_input: public,
    };
    let checks = second.map(|y| binary::guards(op, y, body).into_token_stream());
    let result = certificate::select(request, param, |recipe| match (recipe, second) {
        (Recipe::Original, _) => quote!(#body),
        (_, Some(y)) => binary::expression(op, recipe, param, y).into_token_stream(),
        (_, None) => expression(recipe, op, param).into_token_stream(),
    })?
    .into_token_stream();

    // The homogeneous array forces the operand to match the primitive
    // type of the literal, even if the caller shadows both i32 and core.
    *f.block = parse_quote!({
        let [#param, _] = [#param, 0_i32];
        #checks
        #result
    });
    for arg in &mut f.sig.inputs {
        if let FnArg::Typed(arg) = arg {
            arg.attrs.clear();
        }
    }
    Ok(quote!(#f).into())
}
