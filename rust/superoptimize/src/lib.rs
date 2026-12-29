#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use quote::{ToTokens, quote};
use syn::{
    BinOp, Error, Expr, FnArg, Ident, ItemFn, Lit, Pat, ReturnType, Stmt, Type, parse_quote,
};

mod binary;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "Only tests inspect the embedded Shikaku bytecode")
)]
mod checker;

#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "Tests compare the generated evaluator with the VM"
    )
)]
mod policy;
mod search;

use search::{Operation, Recipe};

/// Search a finite family of equivalent integer expressions. Accept
/// saturating magnitude, negation, addition, two signed shifts, and
/// the fixed-point scaling expression in the crate documentation.
/// Minimize modeled bytes with `size` or static instructions with
/// `speed`. Use `none` as a control.
///
/// **Experimental. Do not use in production, especially for cryptography.**
///
/// `constant_time` filters candidates by the trace model in the crate
/// documentation. Every parameter is secret unless marked `#[public]`.
/// This filter cannot certify the final executable.
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(none, constant_time)]
/// fn half(x: i32) -> i32 { (x >> 7) >> 1 }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(speed)]
/// fn magnitude(#[public] x: i32) -> i32 { x.saturating_abs() }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size, constant_time)]
/// fn duplicate(#[public] #[public] x: i32) -> i32 { x.saturating_abs() }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn invalid(x: i32) -> i32 { (x >> 32) >> 1 }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(speed)]
/// fn truncates(x: i32) -> i32 { (x / 128) >> 1 }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn zero(x: i32) -> i32 { (x >> 0) >> 1 }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn offset(x: i32) -> i32 { (x + 1).saturating_neg() }
/// ```
///
/// A repeated operand, a different shift, or a narrower output range
/// changes the computation.
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn duplicate(x: i32, y: i32) -> i32 { x.saturating_add(x) }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(speed, constant_time)]
/// fn duplicate(x: i32, #[public] #[public] y: i32) -> i32 { x.saturating_add(y) }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn wrong_scale(x: i32, y: u8) -> i32 {
///     let q = (i64::from(x) * i64::from(y)) >> 6;
///     i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
/// }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn rectified(x: i32, y: u8) -> i32 {
///     let q = (i64::from(x) * i64::from(y)) >> 7;
///     i32::try_from(q.clamp(0, i64::from(i32::MAX))).expect("fits")
/// }
/// ```
///
/// ```compile_fail
/// use superoptimize::superoptimize;
/// #[allow(non_camel_case_types)]
/// type u8 = u16;
/// #[superoptimize(size)]
/// fn wider(x: i32, y: u8) -> i32 {
///     let q = (i64::from(x) * i64::from(y)) >> 7;
///     i32::try_from(q.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).expect("fits")
/// }
/// ```
///
/// A name can shadow a primitive type, even in a path through `core`.
/// A logical shift by 31 followed by one more shift would return zero.
/// Replacing it with a single shift by 31 can return one.
///
/// ```compile_fail
/// extern crate self as core;
/// #[allow(non_camel_case_types)]
/// pub mod primitive { pub type i32 = u32; }
/// use primitive::i32;
/// use superoptimize::superoptimize;
/// #[superoptimize(size)]
/// fn unsigned(x: i32) -> i32 { (x >> 31) >> 1 }
/// ```
#[proc_macro_attribute]
pub fn superoptimize(args: TokenStream, item: TokenStream) -> TokenStream {
    let result = syn::parse::<Options>(args).and_then(|options| match options.goal {
        Goal::None => syn::parse::<ItemFn>(item.clone()).map(|_| item),
        Goal::Size | Goal::Speed => expand(syn::parse(item)?, options),
    });
    result.unwrap_or_else(|err| err.into_compile_error().into())
}

#[derive(Clone, Copy)]
enum Goal {
    Size,
    Speed,
    None,
}

#[derive(Clone, Copy)]
struct Options {
    goal: Goal,
    constant_time: bool,
}

impl syn::parse::Parse for Options {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let args = input.parse_terminated(Ident::parse, syn::Token![,])?;
        let Some(first) = args.first() else {
            return Err(input.error("expected size, speed, or none"));
        };
        let goal = match first.to_string().as_str() {
            "size" => Goal::Size,
            "speed" => Goal::Speed,
            "none" => Goal::None,
            _ => return Err(Error::new_spanned(first, "expected size, speed, or none")),
        };
        let constant_time = match args.len() {
            1 => false,
            2 if args[1] == "constant_time" && !matches!(goal, Goal::None) => true,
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

/// The input and output both occupy logical r0. Only the count is
/// unknown. Try each encoded field in the order used by the Lean search.
/// Pass effective counts to the checker, including 32 for field zero.
fn witness(a: u8, b: u8) -> Option<u8> {
    let shift = |count: u8| checker::Shift {
        src: 0,
        dst: 0,
        count: u64::from(count),
    };
    core::iter::once(32).chain(1..32).find(|&count| {
        checker::Inputs {
            a: shift(a),
            b: shift(b),
            c: shift(count),
        }
        .allowed()
    })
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
            // The model retains carry. Rust observes only the word, so
            // sign fill at 32 is expressible with a legal shift by 31.
            let count =
                witness(a, b).ok_or_else(|| Error::new_spanned(body, "no accepted shift"))?;
            Ok((unparen(x), Operation::Shift(count.min(31))))
        }
    }
}

/// Emit only the arithmetic chosen by the search. Reuse the parameter
/// as a local binding so the expansion introduces no new identifiers.
fn expression(recipe: Recipe, op: Operation, param: &Ident) -> impl ToTokens {
    match recipe {
        Recipe::Shift(count) => quote!(#param >> #count),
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
fn parameter(arg: &FnArg, options: Options) -> syn::Result<(&Ident, &Type, bool)> {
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
            if options.constant_time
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
fn expand(mut f: ItemFn, options: Options) -> syn::Result<TokenStream> {
    let sig = &f.sig;
    let bad_sig = || {
        Error::new_spanned(
            sig,
            "expected fn(i32), fn(i32, i32), or fn(i32, u8) returning i32",
        )
    };
    let Some(first) = sig.inputs.first() else {
        return Err(bad_sig());
    };
    let (param, ty, first_public) = parameter(first, options)?;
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
        let (y, ty, second_public) = parameter(arg, options)?;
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

    let search::Selection {
        default,
        alternatives,
        guards,
    } = search::select(options, public, op, param)?;
    let checks = second.map(|y| binary::guards(op, y, body).into_token_stream());
    let emit = |recipe| match (recipe, second) {
        (Recipe::Original, _) => quote!(#body),
        (_, Some(y)) => binary::expression(op, recipe, param, y).into_token_stream(),
        (_, None) => expression(recipe, op, param).into_token_stream(),
    };
    let mut result = emit(default);
    if !alternatives.is_empty() {
        let (targets, bodies): (Vec<_>, Vec<_>) = alternatives
            .into_iter()
            .map(|(target, recipe)| (target, emit(recipe)))
            .unzip();
        result = quote! {
            #( #[cfg(#targets)] { #bodies } )*
            #[cfg(not(any(#(#targets),*)))]
            { #result }
        };
    }

    // The homogeneous array forces the operand to match the primitive
    // type of the literal, even if the caller shadows both i32 and core.
    *f.block = parse_quote!({
        #(#guards)*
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

#[cfg(test)]
mod tests {
    use super::checker::{Inputs, PROGRAM, Shift};
    use super::witness;

    fn pair(a: u8, b: u8, c: u8) -> Inputs {
        Inputs {
            a: Shift {
                src: 0,
                dst: 3,
                count: a.into(),
            },
            b: Shift {
                src: 3,
                dst: 3,
                count: b.into(),
            },
            c: Shift {
                src: 0,
                dst: 3,
                count: c.into(),
            },
        }
    }

    #[test]
    fn named_inputs_follow_the_proved_layout() {
        // Four header bytes precede 30 two-byte instructions in this rule.
        assert_eq!(PROGRAM.len(), 4 + 30 * 2);
        let inputs = pair(7, 1, 8);
        assert_eq!(inputs.pack().1, [0, 3, 7, 3, 3, 1, 0, 3, 8]);
        assert!(inputs.allowed());
    }

    #[test]
    fn one_accepted_count_for_every_decoded_pair() {
        for a in 1..=32 {
            for b in 1..=32 {
                let expected = (a + b).min(32);
                assert_eq!(witness(a, b), Some(expected));
                for c in 1..=32 {
                    assert_eq!(pair(a, b, c).allowed(), c == expected);
                }
            }
        }
    }

    #[test]
    fn wrong_register_bindings_are_rejected() {
        let mut source = pair(7, 1, 8);
        source.b.src = 0;
        assert!(!source.allowed());
        let mut live = pair(7, 1, 8);
        live.b.dst = 4;
        assert!(!live.allowed());
        let mut input = pair(7, 1, 8);
        input.c.src = 1;
        assert!(!input.allowed());
        let mut output = pair(7, 1, 8);
        output.c.dst = 4;
        assert!(!output.allowed());
    }
}
