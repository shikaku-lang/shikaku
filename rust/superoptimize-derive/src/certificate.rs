//! How can a cross-compiled caller check a choice made on the build host?
//!
//! An RV32IMAC subtraction can use a blend for public inputs but needs XOR
//! for a secret operand. Search each profile on the host. Put the recipe
//! and its certificate in the same cfg branch so rustc checks the active
//! profile against the caller's copy of the measured tables.

use proc_macro_crate::{FoundCrate, crate_name};
use quote::{ToTokens, quote};
use superoptimize_core::{Goal, Operation, Optimizer, Recipe, Request, Target, targets};
use syn::{Ident, Meta, parse_quote};

/// Resolve a renamed dependency too. Integration tests and doctests
/// within the facade itself import the library by its usual name.
fn library() -> syn::Result<Ident> {
    match crate_name("superoptimize") {
        Ok(FoundCrate::Name(name)) => syn::parse_str(&name),
        _ => Ok(parse_quote!(superoptimize)),
    }
}

/// Keep the profile name in the certificate and its cfg selector
/// together. A new core target must have a selector before we can build.
fn profile(target: Target) -> (Ident, Meta) {
    macro_rules! profiles {
        ($($name:ident => $selector:meta),+ $(,)?) => {
            match target {
                $(Target::$name => (parse_quote!($name), parse_quote!($selector))),+
            }
        };
    }
    profiles! {
        X86 => all(
            target_arch = "x86",
            target_os = "linux",
            target_env = "gnu",
            target_feature = "sse2"
        ),
        X86_64 => target_arch = "x86_64",
        // On the measured soft-float targets, atomic widths separate
        // Armv7-A (64), Armv7-M (32), and Armv6-M (no atomic CAS).
        Arm => all(
            target_arch = "arm",
            target_os = "none",
            target_endian = "little",
            target_abi = "eabi",
            target_has_atomic = "64"
        ),
        Aarch64 => all(target_arch = "aarch64", target_endian = "little"),
        Thumbv6m => all(
            target_arch = "arm",
            target_os = "none",
            target_endian = "little",
            target_abi = "eabi",
            not(target_has_atomic = "32")
        ),
        Thumbv7m => all(
            target_arch = "arm",
            target_os = "none",
            target_endian = "little",
            target_abi = "eabi",
            target_has_atomic = "32",
            not(target_has_atomic = "64")
        ),
        Thumbv7em => all(
            target_arch = "arm",
            target_os = "none",
            target_endian = "little",
            target_abi = "eabihf",
            not(target_has_atomic = "64"),
            target_has_atomic = "32"
        ),
        Rv32i => all(
            target_arch = "riscv32",
            target_os = "none",
            target_endian = "little",
            target_abi = "",
            not(any(
                target_feature = "a",
                target_feature = "m",
                target_feature = "c",
                target_feature = "d",
                target_feature = "f"
            ))
        ),
        Rv32imac => all(
            target_arch = "riscv32",
            target_os = "none",
            target_endian = "little",
            not(any(target_feature = "d", target_feature = "f")),
            target_feature = "a",
            target_feature = "m",
            target_feature = "c"
        ),
        Rv64gc => all(
            target_arch = "riscv64",
            target_os = "none",
            target_endian = "little",
            target_feature = "a",
            target_feature = "m",
            target_feature = "c",
            target_feature = "d",
            target_feature = "f"
        ),
        Pi32v2 => target_arch = "pi32v2",
    }
}

/// Reconstruct the problem independently of the host's search state.
/// No scores, admissibility flags, or prefiltered lists cross this boundary.
fn problem(request: Request) -> impl ToTokens {
    let operation = match request.operation {
        Operation::Magnitude => quote!(api::Operation::Magnitude),
        Operation::Negation => quote!(api::Operation::Negation),
        Operation::Sum => quote!(api::Operation::Sum),
        Operation::Difference => quote!(api::Operation::Difference),
        Operation::Scale => quote!(api::Operation::Scale),
        Operation::Product15 => quote!(api::Operation::Product15),
        Operation::Product31 => quote!(api::Operation::Product31),
        Operation::Shift { first, second } => {
            quote!(api::Operation::Shift { first: #first, second: #second })
        }
    };
    let goal = match request.goal {
        Goal::Size => quote!(api::Goal::Size),
        Goal::Speed => quote!(api::Goal::Speed),
    };
    let Request {
        constant_time,
        public_input,
        ..
    } = request;
    quote! {
        api::Request {
            operation: #operation, goal: #goal,
            constant_time: #constant_time, public_input: #public_input,
        }
    }
}

/// Keep the assertion in a constant item. Even an unused function must
/// pass it. Local extern crate aliases keep the check independent of
/// imports, local variables, and a caller's own module named core.
fn checked<T: ToTokens>(
    library: &Ident,
    request: Request,
    target: &Ident,
    recipe: Recipe,
    param: &Ident,
    emit: &impl Fn(Recipe) -> T,
) -> impl ToTokens {
    let input = problem(request);
    let candidate = match recipe {
        Recipe::Original => quote!(api::Recipe::Original),
        Recipe::Xor => quote!(api::Recipe::Xor),
        Recipe::Add => quote!(api::Recipe::Add),
        Recipe::Blend => quote!(api::Recipe::Blend),
        Recipe::Split => quote!(api::Recipe::Split),
        Recipe::Wide => quote!(api::Recipe::Wide),
        Recipe::Halve => quote!(api::Recipe::Halve),
        Recipe::Shift(_) => quote!(api::Recipe::Shift(WITNESS)),
    };
    // Bind the certificate to the destination. Sharing an ABI and atomic
    // widths with Thumbv7E-M cannot justify its trace on Thumbv8-M Main.
    // Both shifts and saturation pass through this check, even if unused.
    let destination = request.constant_time.then(|| quote! {
        rust::assert!(
            rust::matches!(api::__MEASURED_TARGET, rust::option::Option::Some(api::Target::#target)),
            "constant_time requires a matching measured target triple"
        );
    });
    let check = quote! {
        extern crate #library as api;
        extern crate core as rust;
        #destination
        rust::assert!(
            #input.verify(api::Target::#target, #candidate),
            "invalid superoptimize compilation certificate"
        );
    };
    if let Recipe::Shift(count) = recipe {
        // The instruction model observes carry, so the certificate
        // needs the full effective count. Only after checking that
        // witness may Rust project it to a shift of the result word.
        return quote! {
            #param >> {
                extern crate core as primitives;
                const COUNT: primitives::primitive::u8 = {
                    const WITNESS: primitives::primitive::u8 = #count;
                    #check
                    if WITNESS == 32 { 31 } else { WITNESS }
                };
                COUNT
            }
        };
    }
    let body = emit(recipe);
    quote! {
        const _: () = { #check };
        #body
    }
}

/// Upstream Rust does not recognize pi32v2 in check-cfg. For ordinary
/// requests the last profile also supplies a portable fallback, as it
/// did before certificates. Outside the measured profiles that checks
/// a reference choice only. A constant-time request has no fallback.
pub(super) fn select<T: ToTokens>(
    request: Request,
    param: &Ident,
    emit: impl Fn(Recipe) -> T,
) -> syn::Result<impl ToTokens> {
    let error = |msg| syn::Error::new(param.span(), msg);
    let optimizer = Optimizer::new().map_err(|_| error("could not initialize optimizer"))?;
    let library = library()?;
    let mut selectors = Vec::new();
    let mut bodies = Vec::new();
    let mut fallback = quote! {
        ::core::compile_error!("no constant_time recipe for this target and input policy")
    };
    for target in targets() {
        let Some(recipe) = optimizer
            .search(target, request)
            .map_err(|_| error("could not evaluate Shikaku policy"))?
        else {
            continue;
        };
        let (name, selector) = profile(target);
        let body = checked(&library, request, &name, recipe, param, &emit);
        if target == Target::Pi32v2 {
            fallback = if request.constant_time {
                quote! {
                    #[allow(unexpected_cfgs)]
                    {
                        #[cfg(#selector)] { #body }
                        #[cfg(not(#selector))] { #fallback }
                    }
                }
            } else {
                quote! { #body }
            };
        } else {
            selectors.push(selector);
            bodies.push(body.into_token_stream());
        }
    }
    Ok(quote! {
        #( #[cfg(#selectors)] { #bodies } )*
        #[cfg(not(any(#(#selectors),*)))]
        { #fallback }
    })
}
