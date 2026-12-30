//! Which trace table belongs to the target that will run the code?
//!
//! Cargo gives the facade the destination triple even when the procedural
//! macro runs on another machine. Thumbv8-M Main and Thumbv7E-M can share
//! every cfg used by the macro, yet only the latter was measured with qsub.
//! Keep this list aligned with lean/superoptimize/Images.lean.

#![forbid(unsafe_code)]

use std::{env, fs, path::PathBuf};

pub fn main() {
    println!("cargo:rerun-if-changed={}", file!());
    println!("cargo:rustc-check-cfg=cfg(superoptimize_measured)");

    // Only a fixed variant name may enter the generated Rust. An unknown
    // target still supports ordinary optimization and explicit model queries.
    let target = env::var("TARGET").expect("Cargo target triple");
    let profile = match target.as_str() {
        "i686-unknown-linux-gnu" => Some("X86"),
        "x86_64-unknown-linux-gnu" => Some("X86_64"),
        "armv7a-none-eabi" => Some("Arm"),
        "aarch64-unknown-none" => Some("Aarch64"),
        "thumbv6m-none-eabi" => Some("Thumbv6m"),
        "thumbv7m-none-eabi" => Some("Thumbv7m"),
        "thumbv7em-none-eabihf" => Some("Thumbv7em"),
        "riscv32i-unknown-none-elf" => Some("Rv32i"),
        "riscv32imac-unknown-none-elf" => Some("Rv32imac"),
        "riscv64gc-unknown-none-elf" => Some("Rv64gc"),
        "pi32v2-unknown-none" => Some("Pi32v2"),
        _ => None,
    };
    let value = if let Some(name) = profile {
        println!("cargo:rustc-cfg=superoptimize_measured");
        format!("Some(Target::{name})")
    } else {
        "None".to_owned()
    };
    let dir = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo output directory"));
    fs::write(dir.join("profile.rs"), value).expect("write target profile");
}
