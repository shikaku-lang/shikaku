//! Does this OxiZ release expose the solver API with its default features
//! disabled? This package isolates the build probe from both Rust crates.

#![no_std]
extern crate alloc;
pub use oxiz::{Solver, SolverResult, TermManager};
