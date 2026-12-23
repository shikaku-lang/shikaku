//! Check one host's mapping of a recognized Proofbuf caveat to VM inputs.
//! For example, `35 c9` means ExpiresAt(100), so tick 99 passes. This
//! two-case profile from [ENUMS.md](../../docs/ENUMS.md) is test code;
//! neither the wire format nor the choice of tags belongs to the VM.
//! See Proofbuf's [vint64](https://github.com/iqlusioninc/proofbuf/blob/35176d30a3b931a01445ddc98a27054745210ed9a8836a38ed1a791a87d90343/rust/proofbuf/src/vint64.rs)
//! for the variable-width encoding of unsigned integers.

use shikaku::{Error, Facts, Program, Requirements};

// Pin the same 24 bytes as the Lean example. The selector is flag:0;
// the method test reads flag:1 and the deadline test reads words 0 and 1.
const PROGRAM: [u8; 24] = [
    0x53, 0x48, 0x4b, 1, 1, 0, 1, 1, 6, 0, 1, 0, 5, 0, 2, 0, 2, 1, 10, 0, 6, 0, 7, 0,
];

// Reverse the source declaration order. Neither the wire tags below
// nor the selector in the entry layout depends on Rust discriminants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Caveat {
    ExpiresAt(u64),
    ReadOnly,
}

impl Caveat {
    fn encode(self) -> Vec<u8> {
        // Critical headers are (tag << 4) | 8 | type. Tag 0 with type
        // Message (6) gives 14; tag 1 with Unsigned (2) gives 26.
        // The one-byte vint64 of n is 2*n+1, including the empty length.
        let Self::ExpiresAt(t) = self else {
            return vec![0x1d, 0x01];
        };
        let mut bytes = vec![0x35];

        // An n-byte vint64 reserves n low bits for the marker, leaving
        // 7*n payload bits. Above 56 bits, a zero prefix escapes to
        // a complete little-endian word. See Proofbuf's vint64 module.
        if let Some(n) = (1..=8).find(|n| t < 1 << (7 * n)) {
            let encoded = (t << n) | (1 << (n - 1));
            bytes.extend(&encoded.to_le_bytes()[..n]);
        } else {
            bytes.push(0);
            bytes.extend(t.to_le_bytes());
        }
        bytes
    }

    fn recognize(bytes: &[u8]) -> Option<Self> {
        // Match the entire field, never just a prefix. An ordinary
        // vint64 has n-1 trailing zeros below its marker; remove all n
        // low bits. A zero first byte instead selects the full word.
        let value = match bytes {
            [0x1d, 1] => Self::ReadOnly,
            [0x35, 0, rest @ ..] => Self::ExpiresAt(u64::from_le_bytes(rest.try_into().ok()?)),
            [0x35, payload @ ..] => {
                let n = payload.first()?.trailing_zeros() as usize + 1;
                if payload.len() != n {
                    return None;
                }
                let mut word = [0; 8];
                word[..n].copy_from_slice(payload);
                Self::ExpiresAt(u64::from_le_bytes(word) >> n)
            }
            _ => return None,
        };

        // Reject nonminimal representations of the same deadline.
        (value.encode() == bytes).then_some(value)
    }
}

fn check(program: &Program<'_>, bytes: &[u8], read: bool, now: u64) -> Option<bool> {
    // Only a recognized variant can produce a selector. Zero fills the
    // inactive deadline because the VM evaluates both arms eagerly.
    let (selector, deadline) = match Caveat::recognize(bytes)? {
        Caveat::ReadOnly => (true, 0),
        Caveat::ExpiresAt(t) => (false, t),
    };
    let facts = Facts {
        flags: &[selector, read],
        words: &[now, deadline],
        ids: &[],
    };
    let budget = program.instruction_count();
    Some(program.evaluate(facts, budget).unwrap())
}

#[test]
fn recognized_caveats_select_their_own_test() {
    // CI passes the fresh compiler output. The packaged crate can run
    // the same VM checks on its own without installing Lean.
    if let Some(path) = std::env::var_os("SHIKAKU_CAVEAT_FILE") {
        assert_eq!(std::fs::read(path).unwrap(), PROGRAM);
    }
    let p = Program::validate(&PROGRAM).unwrap();
    let read_only = [0x1d, 0x01];
    let expires = [0x35, 0xc9];
    assert_eq!(Caveat::ReadOnly.encode(), read_only);
    assert_eq!(Caveat::ExpiresAt(100).encode(), expires);
    // 128 needs two bytes: (128 << 2) | 2 = 0x0202. A deadline
    // of 2^56 is the first to need the full eight-byte payload.
    assert_eq!(Caveat::ExpiresAt(128).encode(), [0x35, 2, 2]);
    assert_eq!(
        Caveat::ExpiresAt(1 << 56).encode(),
        [0x35, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    );
    assert_eq!(check(&p, &read_only, true, 0), Some(true));
    assert_eq!(check(&p, &read_only, false, 99), Some(false));
    assert_eq!(check(&p, &expires, false, 99), Some(true));
    assert_eq!(check(&p, &expires, true, 100), Some(false));

    // Include both sides of each change in vint64 width.
    let edges = (7..=56).step_by(7).flat_map(|n| [(1 << n) - 1, 1 << n]);
    for t in edges.chain([0, u64::MAX]) {
        let c = Caveat::ExpiresAt(t);
        assert_eq!(Caveat::recognize(&c.encode()), Some(c));
    }
}

#[test]
fn unknown_or_malformed_caveats_cannot_be_negated_into_permission() {
    let mut code = PROGRAM.to_vec();
    code.extend([5, 0]); // Negate the entire decision.
    let not = Program::validate(&code).unwrap();
    assert_eq!(check(&not, &[0x1d, 1], false, 0), Some(true));
    for bytes in [
        &[][..],
        &[0x1d, 1, 0x35, 0xc9],
        &[0x1d, 1, 0x1d, 1],
        &[0x35, 0xc9, 0x1d, 1],
        &[0x15, 1],
        &[0x35],
        &[0x35, 0],
        &[0x1d, 5, 0x15, 1],
        &[0x45, 0x55],
        &[0x55, 0x55],
        &[0x5d, 1],    // Critical tag 2 with an empty message.
        &[0x35, 2, 0], // Nonminimal zero.
    ] {
        assert_eq!(check(&not, bytes, false, 0), None, "{bytes:x?}");
    }
}

#[test]
fn inactive_inputs_still_cost_instructions_and_require_slots() {
    let p = Program::validate(&PROGRAM).unwrap();
    assert_eq!(p.instruction_count(), 10);
    assert_eq!(
        p.requirements(),
        Requirements {
            flags: 2,
            words: 2,
            ids: 0,
            stack_depth: 4,
        }
    );

    // The deadline comparison would allow the write. ReadOnly must
    // still deny it, whether that comparison is true or false.
    let mut facts = Facts {
        flags: &[true, false],
        words: &[99, 100],
        ids: &[],
    };
    assert_eq!(p.evaluate(facts, 10), Ok(false));
    facts.words = &[100, 99];
    assert_eq!(p.evaluate(facts, 10), Ok(false));
    facts.flags = &[true, true];
    assert_eq!(p.evaluate(facts, 9), Err(Error::BudgetExceeded));
    facts.words = &[];
    assert_eq!(p.evaluate(facts, 10), Err(Error::MissingInput));
    facts.flags = &[false, true];
    facts.words = &[99];
    assert_eq!(p.evaluate(facts, 10), Err(Error::MissingInput));
}
