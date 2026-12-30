//! Bind an authenticated marker 03 program to the host's slot assignments.
//! Each grant is a bit in the table for its sort. Check membership at the
//! decoder's load and binding sites, so no instruction needs a second parser.

use super::{Contract, Error, Facts, Inputs, Program, Requirements, VmError, bytes};

/// A set of slots from one table. The empty set grants no reads.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Slots([u8; 32]);

impl Slots {
    /// Collect the permitted indices. Order and duplicates are immaterial.
    pub fn new(indices: &[u8]) -> Self {
        let mut set = Self::default();
        for &i in indices {
            set.0[usize::from(i / 8)] |= 1 << (i % 8);
        }
        set
    }

    pub(super) fn contains(&self, i: u8) -> bool {
        self.0[usize::from(i / 8)] & (1 << (i % 8)) != 0
    }
}

/// Local grants and resource limits for one marker 03 interface.
///
/// Build this from trusted host bindings. Each table has its own index
/// space. Reserve every declared host word, even one this policy cannot
/// read. The complete byte contract table already reserves every host
/// view. Flags and IDs have no local destinations in this format.
#[derive(Clone, Copy, Debug, Default)]
pub struct Profile<'a> {
    /// Flag slots the policy may load.
    pub flags: Slots,
    /// Word slots the policy may load. These are automatically reserved.
    pub words: Slots,
    /// Additional declared host words that local captures must avoid.
    pub reserved_words: Slots,
    /// ID slots the policy may load.
    pub ids: Slots,
    /// Host views the policy may split or load in the decision.
    pub bytes: Slots,
    /// All host views in increasing slot order, including unused ones.
    /// Admission checks the length of every view on each invocation.
    pub contracts: &'a [(u8, Contract)],
    /// Maximum total splits, fixed fields, and body instructions.
    pub steps: usize,
    /// Maximum byte pairs reserved for equality.
    pub pairs: u64,
    /// Maximum byte reads for bound and literal integer fields.
    pub reads: usize,
}

/// A program checked against a host profile. The immutable borrow covers
/// the exact program that passed installation. No grant tables or input
/// values are retained.
///
/// The caller must authenticate the program and interface together and
/// select the right revision, audience, sources, and units. The wire
/// format cannot establish those facts.
#[derive(Clone, Copy, Debug)]
pub struct Installed<'a>(Program<'a>);

impl<'a> Installed<'a> {
    /// Validate the program and check every load, capture, contract, and
    /// budget against the host profile before accepting any input.
    pub fn new(bytes: &'a [u8], profile: &Profile<'_>) -> Result<Self, Error> {
        let program = Program::decode(bytes, Some(profile))?;
        bytes::check_contracts(program.rows, profile.contracts)?;
        program.check_budget(profile.steps, profile.pairs, profile.reads)?;
        Ok(Self(program))
    }

    /// Required table coverage and costs of the installed program.
    pub fn requirements(&self) -> Requirements {
        self.0.requirements()
    }

    /// Admit the fresh snapshot and run only the installed program.
    pub fn evaluate(&self, facts: Facts<'_>, views: &[&[u8]]) -> Result<bool, Error> {
        self.0.run(facts, views)
    }
}

/// Only host loads reach this reader. The local overlay has already
/// resolved captured words. Defer the permission error until the end of
/// stack validation so ordinary decoder errors keep their original type.
#[derive(Default)]
pub(super) struct Scalars<'a> {
    pub needs: crate::Requirements,
    pub profile: Option<&'a Profile<'a>>,
    pub forbidden: bool,
}

impl Inputs for Scalars<'_> {
    fn flag(&mut self, i: u8) -> Result<bool, VmError> {
        self.forbidden |= self.profile.is_some_and(|p| !p.flags.contains(i));
        self.needs.flag(i)
    }

    fn word(&mut self, i: u8) -> Result<u64, VmError> {
        self.forbidden |= self.profile.is_some_and(|p| !p.words.contains(i));
        self.needs.word(i)
    }

    fn id(&mut self, i: u8) -> Result<[u8; 16], VmError> {
        self.forbidden |= self.profile.is_some_and(|p| !p.ids.contains(i));
        self.needs.id(i)
    }

    fn pushed(&mut self, depth: usize) {
        self.needs.pushed(depth);
    }
}
