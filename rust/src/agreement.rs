//! A specification for testing an existing Rust function. The compiler
//! supplies the input length, program and names in one expansion. The VM
//! checks the length and capture addresses against the program at runtime.

pub use crate::patterns::agreement::Failure as AgreementError;

/// A compiled decision over one `[u8; N]` input, produced by [`agreement!`](crate::agreement!).
///
/// A pattern can recognize an input and then decide `false`. For example,
/// a Note On message with zero velocity releases a key. Both decisions
/// must be compared. This check makes no claim about unrecognized inputs.
pub struct Agreement<const N: usize> {
    program: &'static [u8],
    name: &'static str,
    captures: &'static [(u8, &'static str)],
}

impl<const N: usize> Agreement<N> {
    /// Expansion target for the matching version of shikaku-derive.
    #[doc(hidden)]
    pub const fn from_compiler(
        program: &'static [u8],
        name: &'static str,
        captures: &'static [(u8, &'static str)],
    ) -> Self {
        Self {
            program,
            name,
            captures,
        }
    }

    /// Compare this with an independently compiled `.shkc` before testing
    /// a particular build of the specification.
    pub const fn bytecode(&self) -> &'static [u8] {
        self.program
    }

    /// Run a deterministic, terminating decision on each recognized input
    /// and return the number checked.
    ///
    /// # Errors
    ///
    /// Fails for an unsupported layout, more than 20 free bits, invalid
    /// bytecode, VM errors, or any difference in Boolean results. Display
    /// the error to see the first differing input and the total count.
    pub fn check(
        &self,
        implementation: impl Fn([u8; N]) -> bool,
    ) -> Result<u32, AgreementError<'static, N>> {
        crate::patterns::agreement::check(self.program, self.name, self.captures, implementation)
    }

    /// Assert that [`check`](Self::check) succeeds.
    ///
    /// # Panics
    ///
    /// Panics at the assertion site on any error, including disagreement.
    #[track_caller]
    pub fn assert_agrees(&self, implementation: impl Fn([u8; N]) -> bool) {
        if let Err(error) = self.check(implementation) {
            panic!("{error}");
        }
    }
}
