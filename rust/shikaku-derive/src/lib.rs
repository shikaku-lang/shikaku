//! Generate Rust checks from a compiled Shikaku predicate.
//!
//! Reading the VM program alone loses the difference between a channel
//! and a note. The Lean compiler records the names alongside the program
//! and its exact source. Keep them together through macro expansion.

#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use proc_macro_crate::{FoundCrate, crate_name};
use quote::{quote, quote_spanned};
use std::{env, fs::File, io::Read, path::Path};
use syn::{
    Error, Expr, Ident, LitByteStr, LitStr, Token,
    parse::{ParseStream, Parser},
};

mod fixture;

/// Assert agreement on every recognized input. Enable Shikaku's `verify`
/// feature and generate `midi.shk.agreement` alongside `midi.shk` with
/// the Lean compiler's `agreement` command. Paths are relative to Cargo.toml.
///
/// ```ignore
/// #[test]
/// fn note_on() {
///     shikaku::assert_agrees!("midi.shk", starts_note);
/// }
/// ```
///
/// Supply a deterministic function or closure taking the exact byte
/// array by value and returning `bool`. Failed recognition is outside the
/// domain. A false decision is in it, including a zero-velocity release.
///
/// # Panics
///
/// A disagreement reports a concrete input and the total mismatch count.
/// Invalid programs, evaluation errors, and domains with more than 20
/// free bits fail the assertion even if the function never runs.
#[proc_macro]
pub fn assert_agrees(input: TokenStream) -> TokenStream {
    assertion
        .parse(input)
        .and_then(|(path, receiver)| expand(path, Some(receiver)))
        .unwrap_or_else(diagnostic)
}

fn assertion(input: ParseStream<'_>) -> syn::Result<(LitStr, Expr)> {
    let path = input.parse()?;
    input.parse::<Token![,]>()?;
    let receiver = input.parse()?;
    input.parse::<Option<Token![,]>>()?;
    Ok((path, receiver))
}

/// Load the same specification as `assert_agrees!` for a fallible check.
/// Use `shikaku::agreement!("midi.shk").check(starts_note)` to handle an
/// error or print the number of inputs checked.
#[proc_macro]
pub fn agreement(input: TokenStream) -> TokenStream {
    syn::parse(input)
        .and_then(|path| expand(path, None))
        .unwrap_or_else(diagnostic)
}

fn diagnostic(error: Error) -> TokenStream {
    // A caller can alias its own crate as `core`. Bind the diagnostic to
    // the real compiler macro even in that scope, just as for the includes.
    let message = error.to_string();
    quote_spanned! {error.span()=> {
        extern crate core as __shikaku_core;
        __shikaku_core::compile_error!(#message)
    }}
    .into()
}

// Bound host reads before parsing. The source limit is 64 KiB. The
// complete fixture fits in twice that space even with decimal bytecode
// (at most 12,808 bytes x 4 characters) and 32 capture names.
fn read(path: &str, limit: u64) -> Result<String, String> {
    let mut text = String::new();
    File::open(path)
        .and_then(|file| file.take(limit + 1).read_to_string(&mut text))
        .map_err(|e| format!("{path}: {e}"))?;
    if text.len() as u64 > limit {
        return Err(format!("{path} exceeds {limit} bytes"));
    }
    Ok(text)
}

fn expand(path: LitStr, receiver: Option<Expr>) -> syn::Result<TokenStream> {
    let error = |reason| Error::new(path.span(), reason);
    let root = env::var("CARGO_MANIFEST_DIR").map_err(|e| error(e.to_string()))?;
    let source_path = Path::new(&root).join(path.value());
    let source_path = source_path
        .to_str()
        .ok_or_else(|| error("expected a UTF-8 path".into()))?;
    let fixture_path = format!("{source_path}.agreement");
    let source = read(source_path, 65536).map_err(error)?;
    let regenerate = |reason| {
        error(format!(
            "{reason}\nregenerate with the Shikaku compiler: agreement {source_path} {fixture_path}"
        ))
    };
    let text = read(&fixture_path, 131072).map_err(regenerate)?;
    let data = fixture::parse(&text, &source).map_err(|e| regenerate(e.into()))?;

    // Keep the caller's expression intact, including its identifier
    // spans. Resolve a renamed dependency and emit the inferred array
    // length in the type so rustc checks the receiver's input.
    let name: Ident = match crate_name("shikaku").map_err(|e| error(e.to_string()))? {
        FoundCrate::Itself => syn::parse_str("shikaku")?,
        FoundCrate::Name(name) => syn::parse_str(&name)?,
    };
    let n = data.length;
    // A helper may give a captured integer the same name as a field
    // of the caller's record. Keep those two diagnostic rows distinct.
    let label = if data.bindings.iter().any(|&(_, key)| key == data.label) {
        format!("input.{}", data.label)
    } else {
        data.label.to_owned()
    };
    let bytes = LitByteStr::new(&data.program, path.span());
    let bindings = data
        .bindings
        .iter()
        .map(|(slot, label)| quote! { (#slot, #label) });
    let call = receiver.map(|expr| quote! { .assert_agrees(#expr) });

    // File reads by the macro itself do not track edits in Cargo. Have
    // rustc observe both paths. Scope the import away from the receiver
    // so a local alias for core cannot intercept either include.
    Ok(quote! {
        {
            extern crate core as __shikaku_core;
            let _ = __shikaku_core::include_bytes!(#source_path);
            let _ = __shikaku_core::include_bytes!(#fixture_path);
            ::#name::Agreement::<#n>::from_compiler(#bytes, #label, &[#(#bindings),*])
        } #call
    }
    .into())
}
