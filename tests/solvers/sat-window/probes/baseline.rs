#![no_std]

#[unsafe(no_mangle)]
pub fn baseline(x: i32, y: i32) -> i32 {
    x.saturating_sub(y)
}
