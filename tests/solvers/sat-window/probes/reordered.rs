#![no_std]

#[unsafe(no_mangle)]
pub fn reordered(x: i32, y: i32) -> i32 {
    let x = (x.wrapping_sub(y), x);
    let y = ((y ^ x.1) & (x.1 ^ x.0)) >> 31;
    let x = x.0;
    x ^ (y & (x ^ (x >> 31) ^ i32::MIN))
}
