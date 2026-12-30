//! Can a change to a losing price break the attributed caller?
//!
//! Give each candidate in turn a unique size advantage in a disposable
//! copy of the crates. Both the macro and its constant certificate see
//! the same prices. No switch in a published crate can force a winner.

use super::{PROFILES, Profile, Recipe, Target, std, symbol, triple, visit};
use std::{
    env,
    fmt::Write,
    format, fs,
    io::Write as _,
    path::Path,
    process::Command,
    string::{String, ToString},
    vec::Vec,
};

/// Leave instructions, trace classifications, and tie order intact.
/// At round i, row i costs one byte and every other row costs two.
/// Tables shorter than i + 1 need no more comparisons.
fn prices(round: usize) -> String {
    let mut out = String::from("const PROFILES: &[Profile] = &[\n");
    for (p, profile) in PROFILES.iter().enumerate() {
        let price = |i: usize| if i == round { 1 } else { 2 };
        out.push_str("Profile {\n");
        for (field, entries) in [
            ("magnitude", profile.magnitude.recipes()),
            ("negation", profile.negation.recipes()),
        ] {
            writeln!(out, "{field}: Saturation {{").unwrap();
            for (i, (recipe, _)) in entries.iter().enumerate() {
                let name = match recipe {
                    Recipe::Xor => "xor",
                    Recipe::Add => "add",
                    Recipe::Original => "original",
                    _ => panic!("unexpected {field} recipe: {recipe:?}"),
                };
                writeln!(
                    out,
                    "{name}: Cost {{ bytes: {}, ..MEASURED[{p}].{field}.{name} }},",
                    price(i)
                )
                .unwrap();
            }
            out.push_str("},\n");
        }
        for (field, entries) in [
            ("sum", profile.sum),
            ("difference", profile.difference),
            ("scale", profile.scale),
            ("product15", profile.product15),
            ("product31", profile.product31),
        ] {
            writeln!(out, "{field}: &[").unwrap();
            for i in 0..entries.len() {
                let row = format!("MEASURED[{p}].{field}[{i}]");
                writeln!(out, "({row}.0, Cost {{ bytes: {}, ..{row}.1 }}),", price(i)).unwrap();
            }
            out.push_str("],\n");
        }
        writeln!(out, "..MEASURED[{p}] }},").unwrap();
    }
    out.push_str("];\n");
    out
}

/// An unlinked call can have identical placeholder bytes for different
/// helpers. Compare the relocation offsets, types, and names as well.
/// LLVM can fold functions, so resolve both names via the symbol table.
fn body<'a>(dump: &'a str, probe: &str) -> (usize, Vec<&'a str>, Vec<&'a str>) {
    let (section, size) = symbol(dump, probe);
    let contents = format!("Contents of section {section}:");
    let relocs = format!("RELOCATION RECORDS FOR [{section}]:");
    let mut lines = dump.lines();
    assert!(lines.any(|line| line == contents), "no bytes for {probe}");
    let bytes: Vec<_> = lines.take_while(|s| s.starts_with(' ')).collect();
    assert!(
        size > 0 && bytes.len() == size.div_ceil(16),
        "{probe}: {bytes:?}"
    );
    let mut lines = dump.lines();
    let relocations = if lines.any(|line| line == relocs) {
        lines.take_while(|s| !s.is_empty()).collect()
    } else {
        Vec::new()
    };
    (size, bytes, relocations)
}

#[test]
fn compare_aliases_bytes_and_call_targets() {
    let listing = "\
0000 g F .text.one 0004 superoptimize_check::one
0000 g F .text.one 0004 superoptimize_check::alias
RELOCATION RECORDS FOR [.text.one]:
OFFSET   TYPE           VALUE
00000000 R_ARM_CALL __aeabi_lmul

Contents of section .text.one:
 0000 fff7feff  ....";
    let expected = body(listing, "one");
    assert_eq!(expected, body(listing, "alias"));
    assert_ne!(expected, body(&listing.replace("feff", "ffff"), "one"));
    assert_ne!(expected, body(&listing.replace("lmul", "ldivmod"), "one"));
}

// Count directly from the price tables. If visit accidentally skips a
// family, the expected number of comparisons must not shrink with it.
fn family_sizes(profile: &Profile) -> [usize; 8] {
    [
        1, // One representative folded shift.
        profile.magnitude.recipes().len(),
        profile.negation.recipes().len(),
        profile.sum.len(),
        profile.difference.len(),
        profile.scale.len(),
        profile.product15.len(),
        profile.product31.len(),
    ]
}

fn compare(dir: &Path, profile: &Profile, round: usize) -> usize {
    let target = triple(profile.arch);
    let object = dir.join(format!("{target}-{round}.o"));
    let status = Command::new("cargo")
        .current_dir(dir.join("tests/superoptimize"))
        .args([
            "rustc",
            "--quiet",
            "--release",
            "--locked",
            "--lib",
            "--target",
            target,
            "--",
            "-Copt-level=3",
            "-Cpanic=abort",
            "-Ccodegen-units=1",
            "-Clink-dead-code=yes",
        ])
        .arg(format!("--emit=obj={}", object.display()))
        .status()
        .unwrap();
    assert!(status.success(), "failed to compile {target} round {round}");
    let output = Command::new(env::var_os("LLVM_OBJDUMP").unwrap())
        .arg("-tsrC")
        .arg(object)
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output.stderr);
    let dump = String::from_utf8(output.stdout).unwrap();

    // A missing relocation listing would make two empty lists agree.
    // The measured Thumb-1 wide multiply needs a real helper call.
    if profile.arch == Target::Thumbv6m {
        let (_, _, calls) = body(&dump, "product::product15_xor");
        assert!(
            calls
                .iter()
                .any(|line| line.split_ascii_whitespace().nth(2) == Some("__aeabi_lmul")),
            "missing Thumb-1 multiply relocation: {calls:?}"
        );
    }

    // The shift table has just one entry. Compare the folded shift by
    // 23 with the unoptimized source pair, which LLVM also folds.
    let mut checked = 0;
    visit(profile, |probe, _, caller, index| {
        if round == index {
            let expected = if probe == "rescale" {
                "shift_pair"
            } else {
                probe
            };
            assert_eq!(
                body(&dump, caller),
                body(&dump, expected),
                "{target} round {round}: {caller} should match {expected}"
            );
            checked += 1;
        }
    });
    checked
}

#[test]
#[ignore = "use tests/superoptimize/force.sh to stage the private profiles"]
fn every_attributed_recipe() {
    let path = env::var_os("SUPEROPTIMIZE_STAGE").expect("missing stage");
    let dir = Path::new(&path);
    let src = dir.join("rust/superoptimize-core/src");
    let search = include_str!("../../search.rs");
    let declaration = "const PROFILES: &[Profile] =";
    assert_eq!(search.matches(declaration).count(), 1);
    let measured = search.replace(declaration, "const MEASURED: &[Profile] =");
    let mut copy = fs::File::create_new(src.join("search.rs")).unwrap();
    writeln!(copy, "{measured}\ninclude!(\"prices.rs\");").unwrap();

    let requested = env::var("SUPEROPTIMIZE_TARGETS").unwrap();
    let profiles: Vec<_> = requested
        .split_whitespace()
        .map(|target| PROFILES.iter().find(|p| triple(p.arch) == target).unwrap())
        .collect();
    let rounds = profiles
        .iter()
        .flat_map(|p| family_sizes(p))
        .max()
        .expect("no target profiles requested");
    // Reuse the host macro for every target in this round. A new
    // object path per build prevents stale output from passing.
    let mut total = 0;
    for round in 0..rounds {
        fs::write(src.join("prices.rs"), prices(round)).unwrap();
        for profile in &profiles {
            let expected = family_sizes(profile)
                .into_iter()
                .filter(|&n| n > round)
                .count();
            if expected > 0 {
                let n = compare(dir, profile, round);
                assert_eq!(n, expected, "{} round {round}", triple(profile.arch));
                std::println!(
                    "{} round {round}: matched {n} recipes",
                    triple(profile.arch)
                );
                total += n;
            }
        }
    }
    assert!(total > 0);
    std::println!("Matched {total} attributed recipes");
    fs::write(dir.join("checked"), total.to_string()).unwrap();
}
