//! Can a compiler check an evaluation order without doing the search again?
//!
//! For example, if both inputs die at an addition, its result can reuse
//! either slot. Feature `graph` checks candidate orders without allocating.
//! Feature `sat` adds an experimental allocating search for small graphs.
//! A host can ship the checker alone. Neither feature changes the VM.

#![no_std]
#![forbid(unsafe_code)]

#[cfg(feature = "sat")]
extern crate alloc;

#[cfg(feature = "graph")]
pub mod graph;
#[cfg(feature = "sat")]
pub mod sat;
