#![no_std]

#[path = "../fixtures/status_bindings.rs"]
pub mod status;

// Both clocks occupy u64 slots. Mixing them must fail before packing.
pub fn wrong_clock(facts: &mut status::Facts, now: status::Tick) {
    facts.unix = now;
}
