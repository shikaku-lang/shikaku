// Adapted by the Shikaku developers from Paul Tristan Wagner's SMT-Rex.
// See README.md for the upstream revision and changes.

//! How can a checker reproduce a contradiction found by the solver?
//!
//! Given clauses `x`, `!x || y`, and `!y`, the solver can infer `y` before it
//! even reads the third clause. A checker starts with **all three** clauses.
//! The LRAT file therefore gives the inference number 4 and cites clauses 1
//! and 2. Its last line derives the empty clause from 4 and 3.
//!
//! Each derived clause lists hints in propagation order. A checker assumes
//! its literals false and follows the hints, forcing one literal at a time
//! until a clause is false. This is the reverse unit propagation fragment
//! of LRAT (Cruz-Filipe et al., *Efficient Certified RAT Verification*, section 3).

use crate::Lit;
use alloc::{string::String, vec::Vec};
use core::fmt;

/// Internal clause identifiers start at one and follow the order of creation.
pub type ClauseId = u64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// An input clause before any simplification.
    Input { id: ClauseId, literals: Vec<Lit> },
    /// A clause implied by reverse unit propagation over `hints`.
    Derived {
        id: ClauseId,
        literals: Vec<Lit>,
        hints: Vec<ClauseId>,
    },
    /// A clause asserted by the theory.
    Theory { id: ClauseId, literals: Vec<Lit> },
    /// The clause is no longer used.
    Delete { id: ClauseId },
}

/// Why a proof log could not be encoded as propositional LRAT.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LratError {
    /// A theory lemma needs justification in its own theory.
    Theory,
    /// Clause definitions must be consecutive. References must name live clauses.
    InvalidId(ClauseId),
}

impl fmt::Display for LratError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Theory => f.write_str("theory lemmas have no LRAT form"),
            Self::InvalidId(id) => write!(f, "invalid proof clause identifier {id}"),
        }
    }
}

impl core::error::Error for LratError {}

#[cfg(feature = "std")]
impl From<LratError> for std::io::Error {
    fn from(err: LratError) -> Self {
        Self::new(std::io::ErrorKind::InvalidData, err)
    }
}

/// A chronological log recorded by [`crate::Solver::enable_proof`].
#[derive(Debug)]
pub struct Proof {
    pub steps: Vec<Step>,
    next_id: ClauseId,
}

impl Default for Proof {
    fn default() -> Self {
        Self::new()
    }
}

impl Proof {
    pub fn new() -> Proof {
        Proof {
            steps: Vec::new(),
            next_id: 1,
        }
    }

    pub(crate) fn fresh_id(&mut self) -> ClauseId {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    /// Encode the log as LRAT text for the original clauses in insertion order.
    /// Check it against those clauses before relying on an unsatisfiability claim.
    /// A partial log can be encoded even if no contradiction has been derived.
    pub fn to_lrat(&self) -> Result<String, LratError> {
        let mut text = String::new();
        self.emit(|args| {
            fmt::Write::write_fmt(&mut text, args).expect("writing to a String cannot fail");
            Ok::<_, LratError>(())
        })?;
        Ok(text)
    }

    /// Stream the same text as [`Self::to_lrat`] without buffering the full output.
    /// Discard any partial output on error.
    #[cfg(feature = "std")]
    pub fn write_lrat(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        self.emit(|args| out.write_fmt(args))
    }

    fn emit<E: From<LratError>>(
        &self,
        mut write: impl FnMut(fmt::Arguments<'_>) -> Result<(), E>,
    ) -> Result<(), E> {
        // Number the N input clauses 1 through N in DIMACS order. Inferences
        // and deletions can occur between inputs, so count N before emitting.
        let mut last = 0;
        for step in &self.steps {
            match step {
                Step::Input { .. } => last += 1_usize,
                Step::Theory { .. } => return Err(LratError::Theory.into()),
                _ => {}
            }
        }

        // Entry i stores the external number for internal clause i + 1.
        // Deletion leaves a zero in its slot so stale hints cannot be reused.
        let mut ids = Vec::with_capacity(self.steps.len());
        let mut input = 0;
        for step in &self.steps {
            let (id, number) = match step {
                Step::Input { id, .. } => {
                    input += 1;
                    (*id, input)
                }
                Step::Derived {
                    id,
                    literals,
                    hints,
                } => {
                    last += 1;
                    write(format_args!("{last}"))?;
                    for l in literals {
                        write(format_args!(" {}", l.to_dimacs()))?;
                    }
                    write(format_args!(" 0"))?;
                    for &hint in hints {
                        let number = *live(&mut ids, hint)?;
                        write(format_args!(" {number}"))?;
                    }
                    write(format_args!(" 0\n"))?;
                    (*id, last)
                }
                Step::Delete { id } => {
                    // LRAT prefixes a deletion with the last clause number.
                    // Deleting a clause consumes no new number in either order.
                    let number = core::mem::take(live(&mut ids, *id)?);
                    write(format_args!("{last} d {number} 0\n"))?;
                    continue;
                }
                Step::Theory { .. } => unreachable!("checked before writing"),
            };
            if slot(id)? != ids.len() {
                return Err(LratError::InvalidId(id).into());
            }
            ids.push(number);
        }
        Ok(())
    }
}

fn slot(id: ClauseId) -> Result<usize, LratError> {
    usize::try_from(id)
        .ok()
        .and_then(|n| n.checked_sub(1))
        .ok_or(LratError::InvalidId(id))
}

fn live(ids: &mut [usize], id: ClauseId) -> Result<&mut usize, LratError> {
    ids.get_mut(slot(id)?)
        .filter(|n| **n != 0)
        .ok_or(LratError::InvalidId(id))
}
