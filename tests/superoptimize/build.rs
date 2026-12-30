//! Force each arithmetic recipe through the production emitter.
//!
//! A target can change winners after a cost correction. Test the losing
//! bodies too, without exposing a way to bypass the attribute's checks
//! in a consumer. The original Rust functions remain independent oracles.

#![forbid(unsafe_code)]

use quote::{ToTokens, format_ident, quote};
use std::{env, fs, path::PathBuf};
use superoptimize_core::{Operation, Recipe};

#[path = "../../rust/superoptimize-derive/src/emit.rs"]
mod emit;
#[path = "../../rust/superoptimize-derive/src/overflow.rs"]
mod overflow;
#[path = "../../rust/superoptimize/build.rs"]
mod profile;
#[path = "../../rust/superoptimize-derive/src/window.rs"]
mod window;

fn main() {
    profile::main();
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=../../rust/superoptimize-derive/src");
    let dir = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo output directory"));
    let x = format_ident!("x");
    let y = format_ident!("y");

    for (module, entries) in [
        (
            "unary",
            &[
                ("xor", Operation::Magnitude, Recipe::Xor),
                ("add", Operation::Magnitude, Recipe::Add),
                ("negate_xor", Operation::Negation, Recipe::Xor),
                ("negate_add", Operation::Negation, Recipe::Add),
            ][..],
        ),
        (
            "binary",
            &[
                ("sum_xor", Operation::Sum, Recipe::Xor),
                ("sum_blend", Operation::Sum, Recipe::Blend),
                ("sum_wide", Operation::Sum, Recipe::Wide),
                ("scale_xor", Operation::Scale, Recipe::Xor),
                ("scale_split", Operation::Scale, Recipe::Split),
                ("scale_halves", Operation::Scale, Recipe::Halve),
            ][..],
        ),
        (
            "subtract",
            &[
                ("difference_xor", Operation::Difference, Recipe::Xor),
                ("difference_blend", Operation::Difference, Recipe::Blend),
                ("difference_wide", Operation::Difference, Recipe::Wide),
            ][..],
        ),
        (
            "product",
            &[
                ("product15_xor", Operation::Product15, Recipe::Xor),
                ("product15_halves", Operation::Product15, Recipe::Halve),
                ("product31_xor", Operation::Product31, Recipe::Xor),
                ("product31_halves", Operation::Product31, Recipe::Halve),
            ][..],
        ),
    ] {
        let functions = entries.iter().map(|&(name, op, recipe)| {
            let name = format_ident!("{name}");
            let ty = match op {
                Operation::Magnitude | Operation::Negation => {
                    let body = emit::unary(recipe, op, &x).into_token_stream();
                    return quote!(pub fn #name(#x: i32) -> i32 { #body });
                }
                Operation::Scale => quote!(u8),
                Operation::Product15 => quote!(i16),
                Operation::Sum | Operation::Difference | Operation::Product31 => quote!(i32),
                Operation::Shift { .. } => unreachable!("rescale already uses the attribute"),
            };
            let body = emit::binary(op, recipe, &x, &y).into_token_stream();
            quote!(pub fn #name(#x: i32, #y: #ty) -> i32 { #body })
        });
        fs::write(
            dir.join(format!("{module}.rs")),
            quote!(#(#functions)*).to_string(),
        )
        .expect("write forced arithmetic probes");
    }
}
