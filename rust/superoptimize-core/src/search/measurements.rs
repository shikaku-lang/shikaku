//! Would the same recipe win if we measured the alternatives again?
//!
//! On Thumbv6-M a subtraction blend occupies 44 bytes, including a
//! literal and its alignment. Only 19 instructions contribute to the
//! speed objective. Check both numbers even when another recipe wins.
//! The probe build retains every candidate in the unlinked object.

extern crate std;

use super::{Cost, PROFILES, Profile, Recipe, Target};
use std::{env, format, fs, path::PathBuf, vec::Vec};

mod force;

/// The filename identifies the compiler target. Keep this match exhaustive
/// so adding a profile requires choosing a corresponding probe build.
fn triple(target: Target) -> &'static str {
    match target {
        Target::X86 => "i686-unknown-linux-gnu",
        Target::X86_64 => "x86_64-unknown-linux-gnu",
        Target::Arm => "armv7a-none-eabi",
        Target::Aarch64 => "aarch64-unknown-none",
        Target::Thumbv6m => "thumbv6m-none-eabi",
        Target::Thumbv7m => "thumbv7m-none-eabi",
        Target::Thumbv7em => "thumbv7em-none-eabihf",
        Target::Rv32i => "riscv32i-unknown-none-elf",
        Target::Rv32imac => "riscv32imac-unknown-none-elf",
        Target::Rv64gc => "riscv64gc-unknown-none-elf",
        Target::Pi32v2 => "pi32v2-unknown-none",
    }
}

/// Find the section and size even when LLVM gives two identical
/// functions different symbols but disassembles the body only once.
fn symbol<'a>(dump: &'a str, probe: &str) -> (&'a str, usize) {
    // Each probe starts at offset zero in its function section. Use the
    // symbol's size, which includes padding and literals but excludes
    // code reached by a call to a helper in another section.
    let name = format!("superoptimize_check::{probe}");
    let mut symbols = dump
        .lines()
        .filter(|line| line.split_ascii_whitespace().next_back() == Some(&name));
    let row = symbols.next().unwrap_or_else(|| panic!("missing {name}"));
    assert!(symbols.next().is_none(), "ambiguous {name}");
    let fields: Vec<_> = row.split_ascii_whitespace().collect();
    let [offset, "g", "F", section, size, ..] = &fields[..] else {
        panic!("unexpected symbol for {name}: {row}");
    };
    assert_eq!(usize::from_str_radix(offset, 16), Ok(0), "{row}");
    let bytes = usize::from_str_radix(size, 16).unwrap();

    (section, bytes)
}

fn measure(dump: &str, name: &str, target: Target) -> (usize, usize) {
    let (section, bytes) = symbol(dump, name);
    // Count every instruction on every path once, including returns.
    // Local labels do not start a new section. Stop on undecoded bytes
    // because their instruction boundaries are unknown.
    let header = format!("Disassembly of section {section}:");
    let mut lines = dump.lines();
    assert!(
        lines.any(|line| line == header),
        "no disassembly for {name}"
    );
    let mut code = Vec::new();
    for line in lines.take_while(|line| !line.starts_with("Disassembly of section ")) {
        let line = line.trim();
        if line.is_empty() || line.ends_with(">:") {
            continue;
        }
        let (address, asm) = line.split_once(':').expect("expected an instruction");
        let pc = usize::from_str_radix(address, 16).unwrap();
        assert!(pc < bytes && !asm.contains("<unknown>"), "{name}: {line}");

        // The Thumb assembler can align a trailing four-byte literal
        // with a two-byte no-op. Exclude that move only between a
        // return and the literal. A live move elsewhere still counts.
        if asm.split_ascii_whitespace().any(|field| field == ".word") {
            assert_eq!(target, Target::Thumbv6m, "{name}: {line}");
            assert_eq!(pc % 4, 0, "{name}: {line}");
            if let [.., ret, "mov\tr8, r8"] = code.as_slice() {
                assert!(ret.starts_with("pop") && ret.ends_with("pc}"), "{name}");
                code.pop();
            }
            continue;
        }
        assert!(!asm.trim().starts_with('.'), "{name}: {line}");
        code.push(asm.trim());
    }
    assert!(!code.is_empty(), "no instructions for {name}");
    (bytes, code.len())
}

// Two symbols share a body. Count the first move and the return on
// each path. Only the last move aligns the literal after the return.
const ALIAS: &str = "\
0000 g F .text.shared 0010 .hidden superoptimize_check::xor
0000 g F .text.shared 0010 superoptimize_check::add
Disassembly of section .text.shared:
0000 <superoptimize_check::xor>:
  0: mov\tr8, r8
  2: beq 0x6
  4: pop {r7, pc}
  6: mov r0, r1
  8: pop {r7, pc}
  a: mov\tr8, r8
  c: ff ff ff 7f  .word 0x7fffffff
Disassembly of section .text.other:
  0: bx lr";

#[test]
fn aliases_share_code_and_literal_padding() {
    assert_eq!(measure(ALIAS, "add", Target::Thumbv6m), (16, 5));
}

#[test]
#[should_panic(expected = "<unknown>")]
fn undecoded_bytes_cannot_count_as_instructions() {
    let bad = ALIAS.replace("beq 0x6", "<unknown>");
    measure(&bad, "xor", Target::Thumbv6m);
}

/// Visit every cost from the search table, including ineligible recipes.
/// Probes use the attribute's emitter directly for each alternative.
/// Going through selection would measure only the winner.
/// The final two arguments identify the attributed caller and the
/// position that must win when that row alone gets the lowest price.
fn visit(profile: &Profile, mut check: impl FnMut(&str, Cost, &str, usize)) {
    let Profile {
        arch: _,
        ref magnitude,
        ref negation,
        sum,
        difference,
        scale,
        product15,
        product31,
        shift,
    } = *profile;
    check("rescale", shift, "rescale", 0);
    for (prefix, original, caller, entries) in [
        ("", "baseline", "optimized", &magnitude.recipes()[..]),
        (
            "negate_",
            "negate_baseline",
            "negate_size",
            &negation.recipes()[..],
        ),
        ("binary::sum_", "add_baseline", "add_size", sum),
        (
            "subtract::difference_",
            "subtract::subtract_baseline",
            "subtract::subtract_size",
            difference,
        ),
        ("binary::scale_", "scale_baseline", "scale_size", scale),
        (
            "product::product15_",
            "product::product15_baseline",
            "product::product15_size",
            product15,
        ),
        (
            "product::product31_",
            "product::product31_baseline",
            "product::product31_size",
            product31,
        ),
    ] {
        for (index, &(recipe, cost)) in entries.iter().enumerate() {
            let suffix = match recipe {
                Recipe::Original => {
                    check(original, cost, caller, index);
                    continue;
                }
                Recipe::Xor => "xor",
                Recipe::Add => "add",
                Recipe::Blend => "blend",
                Recipe::Wide => "wide",
                Recipe::Split => "split",
                Recipe::Halve => "halves",
                Recipe::Shift(_) => panic!("shift uses the rescale proxy"),
            };
            check(&format!("{prefix}{suffix}"), cost, caller, index);
        }
    }
}

#[test]
#[ignore = "requires the target object listing from tests/superoptimize/probes"]
fn compiled_profile() {
    let path =
        PathBuf::from(env::var_os("SUPEROPTIMIZE_DUMP").expect("missing SUPEROPTIMIZE_DUMP"));
    let target = path.file_stem().unwrap().to_str().unwrap();
    let profile = PROFILES
        .iter()
        .find(|p| triple(p.arch) == target)
        .expect("unknown target");
    let dump = fs::read_to_string(&path).unwrap();
    let mut mismatches = Vec::new();
    visit(profile, |probe, cost, _, _| {
        let expected = (usize::from(cost.bytes), usize::from(cost.instructions));
        let actual = measure(&dump, probe, profile.arch);
        if actual != expected {
            mismatches.push(format!("{probe}: measured {actual:?}, table {expected:?}"));
        }
    });
    assert!(
        mismatches.is_empty(),
        "{target} (bytes, instructions)\n{}",
        mismatches.join("\n")
    );
}
