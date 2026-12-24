//! Does a generated WebAssembly module agree with its Shikaku program?
//! Run both artifacts on the same facts, e.g. a grant at tick 39 or 40.
//! Wasmi checks the binary and executes it without the Lean compiler.
//! The status cases also have answers from the independent Lean policy.

#![forbid(unsafe_code)]

use shikaku::{Facts, Program};
use std::{env, fs, path::PathBuf};
use wasmi::{Engine, Func, Instance, Module, Store, Val};

#[path = "../../../rust/tests/fixtures/quota_cases.rs"]
mod quota_cases;

fn main() {
    let dir = PathBuf::from(env::args_os().nth(1).expect("expected artifact directory"));
    let engine = Engine::default();

    for name in ["grant", "quota", "status", "literals", "high", "deep"] {
        let bytes = fs::read(dir.join(format!("{name}.shkc"))).unwrap();
        let program = Program::validate(&bytes).unwrap();

        // No imports means the host supplies only function arguments.
        // Resolving the sole export as a function also checks its name.
        let wasm = fs::read(dir.join(format!("{name}.wasm"))).unwrap();
        let module = Module::new(&engine, wasm).unwrap();
        assert_eq!(module.exports().count(), 1);
        let mut store = Store::new(&engine, ());
        let instance = Instance::new(&mut store, &module, &[]).unwrap();
        let allowed = instance.get_func(&store, "allowed").unwrap();

        println!("Checking {name}");
        let mut pair = Pair {
            program,
            store,
            allowed,
        };
        match name {
            "grant" => grant(&mut pair),
            // Both backends use the window identity. Check their
            // common answer against the mathematical sum as well.
            "quota" => quota_cases::for_each(|words, expected| {
                let facts = Facts {
                    words: &words,
                    ..Facts::default()
                };
                assert_eq!(pair.check(facts), expected, "{words:?}");
            }),
            "status" => status(&mut pair),
            "literals" => {
                pair.check(Facts::default());
            }
            "high" => high(&mut pair),
            "deep" => {
                // One load and 1,023 negations fill the v0.1 budget.
                assert_eq!(program.instruction_count(), 1024);
                for flag in [false, true] {
                    assert_eq!(
                        pair.check(Facts {
                            flags: &[flag],
                            ..Facts::default()
                        }),
                        !flag
                    );
                }
            }
            _ => unreachable!(),
        }
    }
}

/// Reuse one instance across decisions to expose any dependence on earlier inputs.
struct Pair<'a> {
    program: Program<'a>,
    store: Store<()>,
    allowed: Func,
}

impl Pair<'_> {
    /// Check the exact Wasm result. Treat neither a trap nor a nonzero
    /// value other than 1 as a valid authorization decision.
    fn check(&mut self, facts: Facts<'_>) -> bool {
        // Match the shape inferred independently by the Rust VM. A
        // missing flag could otherwise look like a zero padding bit.
        let shape = self.program.requirements();
        assert_eq!(facts.flags.len(), shape.flags);
        assert_eq!(facts.words.len(), shape.words);
        assert_eq!(facts.ids.len(), shape.ids);

        let expected = self
            .program
            .evaluate(facts, self.program.instruction_count())
            .unwrap();
        let mut args = Vec::new();

        // The low bit of each i32 holds the first flag of its group.
        // For example, flag 31 occupies the sign bit and flag 32 starts
        // the next argument. Unused bits of the last group stay zero.
        for group in facts.flags.chunks(32) {
            let mut bits = 0;
            for (i, &flag) in group.iter().enumerate() {
                bits |= i32::from(flag) << i;
            }
            args.push(Val::I32(bits));
        }

        // Wasm i64 carries all 64 bits, including the high bit of a u64.
        // Keep the first eight ID bytes before the last eight and decode
        // each half independently of the host's native endianness.
        args.extend(facts.words.iter().map(|&n| Val::I64(n as i64)));
        for id in facts.ids {
            for &half in id.as_chunks::<8>().0 {
                args.push(Val::I64(i64::from_le_bytes(half)));
            }
        }

        let mut result = [Val::I32(-1)];
        self.allowed
            .call(&mut self.store, &args, &mut result)
            .unwrap();
        assert_eq!(result[0].i32(), Some(i32::from(expected)));
        expected
    }
}

fn grant(pair: &mut Pair<'_>) {
    // Cross the signed boundary in both directions and exercise a
    // mathematical endpoint above u64::MAX. In particular, when start
    // is MAX and now is 0, wrapping subtraction alone gives age 1.
    let ticks = [0, 1, 9, 10, 30, 39, 40, i64::MAX as u64, 1 << 63, u64::MAX];
    for start in ticks {
        for width in ticks {
            for now in ticks {
                pair.check(Facts {
                    words: &[start, width, now],
                    ..Facts::default()
                });
            }
        }
    }
}

fn status(pair: &mut Pair<'_>) {
    // The fixture starts with bytecode and column names. Group the
    // remaining columns in entry order; big-endian conversion below
    // restores each hex string's original left-to-right byte order.
    let mut count = 0;
    for row in include_str!("../../../rust/tests/fixtures/status.txt")
        .lines()
        .skip(2)
    {
        let mut cols = row.split_ascii_whitespace();
        let name = cols.next().unwrap();
        let expected: bool = cols.next().unwrap().parse().unwrap();
        let flags: [bool; 2] = std::array::from_fn(|_| cols.next().unwrap().parse().unwrap());
        let words: [u64; 9] = std::array::from_fn(|_| cols.next().unwrap().parse().unwrap());
        let ids: [[u8; 16]; 4] = std::array::from_fn(|_| {
            u128::from_str_radix(cols.next().unwrap(), 16)
                .unwrap()
                .to_be_bytes()
        });
        assert_eq!(cols.next(), None);
        let facts = Facts {
            flags: &flags,
            words: &words,
            ids: &ids,
        };
        assert_eq!(pair.check(facts), expected, "{name}");
        count += 1;

        // Changing just one byte of any ID breaks an otherwise valid
        // job or window comparison, even in the second i64 of the ID.
        if expected {
            for slot in 0..ids.len() {
                for byte in 0..16 {
                    let mut changed = ids;
                    changed[slot][byte] ^= 1;
                    assert!(!pair.check(Facts {
                        ids: &changed,
                        ..facts
                    }));
                }
            }
        }
    }
    assert_eq!(count, 17);
}

fn high(pair: &mut Pair<'_>) {
    // Slot 255 forces the full signature: 8 flag groups, 256 words,
    // and 512 ID halves. Distinct padding exposes wrong local indices.
    let mut words = [0; 256];
    words[0] = 1;
    words[255] = 1 << 63;
    let mut ids: [[u8; 16]; 256] = std::array::from_fn(|i| [i as u8; 16]);
    ids[255] = ids[0];

    // Exercise the first and last bits of different flag groups. The
    // word and ID comparisons hold, so all four bits must be present.
    for mask in 0..16 {
        let mut flags = [false; 256];
        for (bit, slot) in [0, 31, 32, 255].into_iter().enumerate() {
            flags[slot] = mask & (1 << bit) != 0;
        }
        let facts = Facts {
            flags: &flags,
            words: &words,
            ids: &ids,
        };
        assert_eq!(pair.check(facts), mask == 15);
    }

    // Fill the gaps with true flags. Equal words must now deny; restore
    // the strict inequality and change only the final byte of ID 255.
    words[0] = words[255];
    assert!(!pair.check(Facts {
        flags: &[true; 256],
        words: &words,
        ids: &ids,
    }));
    words[0] = 1;
    ids[255][15] ^= 1;
    assert!(!pair.check(Facts {
        flags: &[true; 256],
        words: &words,
        ids: &ids,
    }));
}
