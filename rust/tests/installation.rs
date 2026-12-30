//! Marker 03 installation checks the actual load and binding sites.

use shikaku::{
    Error as VmError, Facts,
    patterns::{Contract, Error, Installed, Profile, Program, Slots},
};

// A one-byte capture followed by host word 2 == word 0.
const COMPARE: [u8; 33] = [
    b'S', b'H', b'K', 3, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, // exact length
    1, 0, 0, 1, 0, 0, 0, 0, // one split
    1, 8, 255, // capture
    2, 2, 2, 0, 8, 0,
];

fn profile() -> Profile<'static> {
    Profile {
        words: Slots::new(&[0, 2]),
        bytes: Slots::new(&[0]),
        contracts: &[(0, Contract::Exact(1))],
        steps: 5,
        reads: 1,
        ..Profile::default()
    }
}

#[test]
fn same_requirements_different_capture() {
    let mut changed = COMPARE;
    changed[26] = 0;
    let facts = Facts {
        words: &[4, 0, 7],
        ..Facts::default()
    };
    let inputs: &[&[u8]] = &[&[7]];
    let original = Installed::new(&COMPARE, &profile()).unwrap();
    let shadow = Program::validate(&changed).unwrap();
    assert_eq!(shadow.requirements(), original.requirements());
    assert_eq!(shadow.instruction_count(), 5);
    assert_eq!(original.evaluate(facts, inputs), Ok(false));
    assert_eq!(shadow.evaluate(facts, inputs, 5, 0, 1), Ok(true));
    assert_eq!(
        Installed::new(&changed, &profile()).unwrap_err(),
        Error::ShadowedWord
    );

    // The decision never mentions word 255. Reserving it still rules
    // out a capture there, without granting permission to read it.
    let mut host = profile();
    host.reserved_words = Slots::new(&[255]);
    assert_eq!(
        Installed::new(&COMPARE, &host).unwrap_err(),
        Error::ShadowedWord
    );
    host.reserved_words = Slots::new(&[0, 2]);
    host.words = Slots::new(&[2]);
    assert_eq!(
        Installed::new(&COMPARE, &host).unwrap_err(),
        Error::ForbiddenRead
    );
}

#[test]
fn sparse_grants_are_independent_per_sort() {
    // All three tables reach slot 255. Slot 7 is a gap in each one.
    // The capture at 8 does not need permission to read a host word.
    let mut bytes = COMPARE[..27].to_vec();
    bytes[26] = 8;
    bytes.extend([
        1, 7, 1, 255, 6, 0, // both flags
        2, 7, 2, 255, 8, 0, 6, 0, // equal words
        3, 7, 3, 255, 9, 0, 6, 0, // equal IDs
        2, 8, 4, 7, 8, 0, 6, 0, // captured value == 7
    ]);
    let full = Slots::new(&[7, 255]);
    let gap = Slots::new(&[255]);
    let host = Profile {
        flags: full,
        words: full,
        ids: full,
        steps: 17,
        ..profile()
    };
    let program = Installed::new(&bytes, &host).unwrap();
    let facts = Facts {
        flags: &[true; 256],
        words: &[9; 256],
        ids: &[[0; 16]; 256],
    };
    assert_eq!(program.evaluate(facts, &[&[7]]), Ok(true));
    assert_eq!(
        program.evaluate(Facts::default(), &[&[7]]),
        Err(Error::Vm(VmError::MissingInput))
    );
    for restricted in [
        Profile { flags: gap, ..host },
        Profile { words: gap, ..host },
        Profile { ids: gap, ..host },
    ] {
        assert_eq!(
            Installed::new(&bytes, &restricted).unwrap_err(),
            Error::ForbiddenRead
        );
    }
}

// Split host slot 0 into a tag and a local rest. Split that rest and
// compare it with host slot 255. Host slot 3 is declared but unused.
const FRAME: &[u8] = &[
    b'S', b'H', b'K', 3, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, // exact 3
    3, 0, 0, 0, 0, 0, 0, 0, 0, 0, // exact 0
    255, 1, 2, 0, 0, 0, 0, 0, 0, 0, // at most 2
    2, 0, 0, 1, 0, 2, 254, 0, 0, 1, 8, 255, // tag and rest
    254, 0, 0, 1, 0, 0, // nested split
    16, 254, 16, 255, 18, 0, // rest == view 255
    2, 255, 4, 7, 8, 0, 6, 0, // tag == 7
];

fn frame() -> Profile<'static> {
    Profile {
        bytes: Slots::new(&[0, 255]),
        contracts: &[
            (0, Contract::Exact(3)),
            (3, Contract::Exact(0)),
            (255, Contract::Bounded(2)),
        ],
        steps: 10,
        pairs: 2,
        reads: 1,
        ..Profile::default()
    }
}

#[test]
fn distinguish_split_and_body_loads_from_local_views() {
    let mut host = frame();
    let policy = Installed::new(FRAME, &host).unwrap();
    for allowed in [0, 255] {
        host.bytes = Slots::new(&[allowed]);
        assert_eq!(
            Installed::new(FRAME, &host).unwrap_err(),
            Error::ForbiddenRead
        );
    }

    // The installed program remains bound to its original bytes and
    // checks even the unused contract on each new snapshot.
    let mut views: [&[u8]; 256] = [&[]; 256];
    views[0] = &[7, 4, 5];
    views[255] = &[4, 5];
    assert_eq!(policy.evaluate(Facts::default(), &views), Ok(true));
    views[255] = &[5];
    assert_eq!(policy.evaluate(Facts::default(), &views), Ok(false));
    views[3] = &[0];
    assert_eq!(
        policy.evaluate(Facts::default(), &views),
        Err(Error::LengthMismatch)
    );

    let mut shadow = FRAME.to_vec();
    shadow[42] = 3;
    assert_eq!(
        Installed::new(&shadow, &frame()).unwrap_err(),
        Error::InvalidPattern
    );
}

#[test]
fn match_the_whole_ordered_contract_table_and_all_three_budgets() {
    let mut host = frame();
    let [a, b, c] = *host.contracts else {
        unreachable!()
    };
    for table in [
        &[a, c][..],
        &[a, b, b, c],
        &[a, b, b],
        &[a, c, b],
        &[a, (3, Contract::Bounded(0)), c],
        &[a, b, (255, Contract::Bounded(1))],
    ] {
        host.contracts = table;
        assert_eq!(
            Installed::new(FRAME, &host).unwrap_err(),
            Error::ContractMismatch
        );
    }
    for (limited, error) in [
        (
            Profile {
                steps: 9,
                ..frame()
            },
            Error::Vm(VmError::BudgetExceeded),
        ),
        (
            Profile {
                pairs: 1,
                ..frame()
            },
            Error::PairBudgetExceeded,
        ),
        (
            Profile {
                reads: 0,
                ..frame()
            },
            Error::ReadBudgetExceeded,
        ),
    ] {
        assert_eq!(Installed::new(FRAME, &limited).unwrap_err(), error);
    }
}
