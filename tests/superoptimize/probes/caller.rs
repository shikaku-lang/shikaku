//! Can LLVM specialize a secret computation when only one caller survives?
//!
//! On Thumb-1, MIN and MIN + 1 both produce MAX. Even with inlining
//! disabled, seeing zero as the only first operand let LLVM distinguish
//! these inputs with a conditional branch. Link this executable separately
//! so the other probes cannot hide the specialization.
#![cfg_attr(all(target_os = "none", not(test)), no_std, no_main)]
#![deny(unsafe_code)]

#[cfg(superoptimize_measured)]
use optimizer::superoptimize;

#[cfg(superoptimize_measured)]
#[superoptimize(size, constant_time)]
fn subtract(#[public] x: i32, y: i32) -> i32 {
    x.saturating_sub(y)
}

// SAFETY: This freestanding test is the sole provider of the caller
// symbol. The linker selects it as the only entry point for inspection.
#[cfg(all(target_os = "none", not(test), superoptimize_measured))]
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn caller(y: i32) -> i32 {
    subtract(0, y)
}

#[cfg(all(target_os = "none", not(test)))]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {
        core::hint::spin_loop();
    }
}

#[cfg(any(test, not(target_os = "none")))]
fn main() {
    #[cfg(superoptimize_measured)]
    for y in [i32::MIN, i32::MIN + 1] {
        assert_eq!(subtract(0, y), i32::MAX);
    }
}
