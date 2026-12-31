//! What limits a Boolean superoptimizer with two writable registers?
//!
//! Every input assignment is one row of the truth table. For example,
//! with three inputs, row x + 2*y + 4*z gives the corresponding bit of
//! the requested byte. One bitwise instruction evaluates all rows at once.
//! The initial registers are the input columns. An instruction replaces
//! X or Y by its complement, or combines it with any register using AND,
//! OR, or XOR. Only the final X matters. Each update costs one.
//!
//! The production table has no NOT instruction. This separate experiment
//! prints minimum costs and asks whether the first loss of information
//! can rule out an output before we search. See docs/SUPEROPTIMIZATION.md.
//! Run with --full for an independent four-input search (1.5 GiB).
#![forbid(unsafe_code)]

/// Compute the minimum cost of every reachable output by breadth-first
/// search. Equal pairs of X and Y admit exactly the same continuations.
/// Keeping only the first visit to each pair therefore preserves minima.
/// A pair can be new even when X alone has been seen many times.
fn costs<const N: usize>(read_only: [usize; N]) -> (Vec<u8>, u64) {
    // Four settings of (x, y) for each setting of the read-only inputs.
    // Each extra input doubles the number of rows. For example, 16 rows
    // give 2^16 possible values per register and 2^32 possible pairs.
    assert!(N == 1 || N == 2);
    let rows = 4 << N;
    let masks = 1usize << rows;
    let ones = masks - 1;
    let width = masks / 64;
    let mut cost = vec![u8::MAX; masks];

    // Each bit represents one pair. The row is X, and the bit within
    // that row is Y. The initial X alternates 0,1 while Y alternates
    // 00,11. Dividing a string of ones by three repeats 01 and
    // dividing by five repeats 0011. Shift each pattern into place.
    let mut current = vec![0u64; masks * width];
    let mut next = vec![0u64; current.len()];
    let mut seen = vec![0u64; current.len()];
    let start_x = ones / 3 * 2;
    let start_y = ones / 5 * 4;
    let slot = start_x * width + start_y / 64;
    current[slot] = 1 << (start_y % 64);
    seen[slot] = current[slot];

    let mut total = 0u64;
    for depth in 0..u8::MAX {
        let mut count = 0u64;
        for (x, best) in cost.iter_mut().enumerate() {
            let base = x * width;
            for c in 0..width {
                let mut cell = current[base + c];
                if cell == 0 {
                    continue;
                }
                *best = (*best).min(depth);
                count += u64::from(cell.count_ones());

                // An update to X independent of Y moves this entire
                // block of 64 possible Y values to a new row. Self-XOR
                // clears a register. Self-AND and self-OR do nothing.
                next[c] |= cell;
                next[(x ^ ones) * width + c] |= cell;
                for a in read_only {
                    for v in [x & a, x | a, x ^ a] {
                        next[v * width + c] |= cell;
                    }
                }
                next[base] |= 1; // Y ^= Y

                // The remaining transitions need the actual Y value.
                // Remove one set bit at a time, including the top bit.
                while cell != 0 {
                    let b = usize::try_from(cell.trailing_zeros()).unwrap();
                    cell &= cell - 1;
                    let y = c * 64 + b;
                    for v in [x & y, x | y, x ^ y] {
                        next[v * width + c] |= 1u64 << b;
                    }
                    let mut write_y = |v: usize| next[base + v / 64] |= 1u64 << (v % 64);
                    write_y(y ^ ones);
                    for a in [x].into_iter().chain(read_only) {
                        for v in [y & a, y | a, y ^ a] {
                            write_y(v);
                        }
                    }
                }
            }
        }

        // A layer with no new X values might still lead to a new one.
        // Stop only when a whole layer contains no new register pairs.
        if count == 0 {
            return (cost, total);
        }
        total += count;
        if N == 2 {
            println!("Depth {depth}, {count} new pairs");
        }
        for i in 0..seen.len() {
            current[i] = next[i] & !seen[i];
            seen[i] |= next[i];
            next[i] = 0;
        }
    }
    panic!("depth counter exhausted before reaching a fixed point")
}

fn histogram(cost: &[u8]) -> Vec<usize> {
    let mut counts = Vec::new();
    for &length in cost {
        if length != u8::MAX {
            let index = usize::from(length);
            if index >= counts.len() {
                counts.resize(index + 1, 0);
            }
            counts[index] += 1;
        }
    }
    counts
}

/// Why is changing just one row of parity hard?
///
/// Allow any binary Boolean gates, unlimited storage, and free negation.
/// For three inputs enumerate all circuits of up to three gates, using
/// the four bits of 'op' as the four outputs of a gate. Swapping inputs
/// just permutes 'op'. A gate that ignores an operand includes the case
/// of a repeated input. A free NOT can be absorbed by the next gate,
/// or by the final gate when it complements the output.
/// The induction in the guide needs both parity and its complement.
fn check_defects(signals: &mut [u8; 6], used: usize) {
    for i in 0..used {
        for j in 0..i {
            let a = signals[i];
            let b = signals[j];

            // Partition the eight rows by the two input bits. Choose
            // any union of those four disjoint sets as the output.
            let groups = [!a & !b, a & !b, !a & b, a & b];
            for op in 0..16 {
                let mut output = 0;
                for (k, &group) in groups.iter().enumerate() {
                    if op & (1 << k) != 0 {
                        output |= group;
                    }
                }

                // A single flipped row differs from parity on one
                // bit, or on seven if we started with even parity.
                let distance = (output ^ 0xaa ^ 0xcc ^ 0xf0).count_ones();
                assert!(distance != 1 && distance != 7);
                signals[used] = output;
                if used + 1 < signals.len() {
                    check_defects(signals, used + 1);
                }
            }
        }
    }
}

fn three() {
    check_defects(&mut [0xaa, 0xcc, 0xf0, 0, 0, 0], 3);
    let (cost, pairs) = costs([0xf0]);
    assert_eq!(pairs, 42_016);
    let counts = histogram(&cost);
    println!("Three-input functions by minimum cost {counts:?}");
    assert_eq!(counts, [1, 8, 37, 109, 86, 15]);

    // The 20 opcodes include four self-AND/OR no-ops. The other 16
    // need one nibble each. Two shortest programs can share a u32
    // exactly when their lengths sum to at most eight. Because the
    // maximum is five, only a five paired with a four or five can fail.
    let hard: Vec<_> = (0..256).filter(|&f| cost[f] == 5).collect();
    let valid: Vec<_> = (1..256)
        .filter(|&k| hard.iter().all(|&f| cost[f ^ k] <= 3))
        .collect();

    // The selector is also the Windows raster operation 0x00ca0749.
    // The high word is the specification. Check it on all eight rows
    // before looking up our cost for that same function.
    let (x, y, z) = (0xaa_u8, 0xcc_u8, 0xf0_u8);
    let selector = x ^ (z & (x ^ y));
    assert_eq!(u32::from(selector), 0x00ca_0749_u32 >> 16);
    assert_eq!([cost[0xca], cost[0x18], cost[0x42]], [3; 3]);

    // Saarinen's ternary table (row 0x68) keeps both AND and OR.
    // Our machine must overwrite one input. The guide derives a
    // five-update program and the search rules out four updates.
    let exactly_two = usize::from((x | y) & (z ^ (x & y)));
    assert_eq!(exactly_two, 0x68);
    assert_eq!(cost[exactly_two], 5);

    // Parity is the XOR of the three input columns. Complementing it
    // gives one on the rows with even population. XOR by this mask
    // is its own inverse. It moves the hardest outputs into a small
    // family of inexpensive functions, including single-row tests.
    let even = 0xff ^ 0xaa ^ 0xcc ^ 0xf0;
    assert_eq!(valid, [even, 0x97]);
    // Complementing the output (Norton, ch. 3) pairs two five-update
    // answers. XOR with even parity instead pairs this one with a
    // three-update answer, filling exactly one 32-bit word.
    assert_eq!(exactly_two ^ even, 1);
    assert_eq!(cost[exactly_two ^ 0xff], 5);
    assert_eq!(cost[exactly_two ^ even], 3);
    println!("Valid nonzero XOR partners {valid:x?}");
    let mut residuals: Vec<_> = hard.iter().map(|&f| f ^ even).collect();
    residuals.sort_unstable();
    assert_eq!(
        residuals,
        [1, 2, 4, 8, 16, 24, 32, 36, 64, 66, 126, 128, 224, 247, 254]
    );
    println!("The 15 hardest masks after removing even parity {residuals:x?}");
}

/// If a step merges two rows that need different answers, every suffix
/// fails. Look at the first step that loses any information about X,Y.
/// Until then, the mutable pair is an invertible affine transform of the
/// original pair, with offsets affine in the read-only inputs.
/// This follows by composing XORs and NOTs. An AND or OR with a
/// different source must merge some rows. Self-XOR erases its
/// destination on every row.
///
/// Under that affine change of coordinates, flipping the destination
/// corresponds to a fixed nonzero difference v in the original (x,y).
/// For each of the three choices of v, test all possible sets of rows
/// on which the update could merge pairs separated by v.
fn passes_first_loss(f: usize, read_only: usize) -> bool {
    // For r read-only bits, one of 2^r subsets of the bits contributes
    // to an XOR, with an optional constant. Alternatively a read-only
    // source fixes one of the r bits directly to either zero or one.
    assert!(matches!(read_only, 2 | 3));
    let settings = 1 << read_only;
    let controls = 2 * settings + 2 * read_only;
    (1..=3).any(|v| (0..controls).any(|c| compatible(f, settings, v, c)))
}

fn compatible(f: usize, settings: usize, v: usize, control: usize) -> bool {
    for u in 0..settings {
        for xy in 0..4 {
            // Of x, y, and x XOR y, just one stays fixed when we
            // flip the bits in v. A mutable source must equal that
            // function up to an affine offset in the read-only bits.
            let q = match v {
                1 => xy / 2,
                2 => xy % 2,
                3 => (xy / 2) ^ (xy % 2),
                _ => unreachable!(),
            };

            // AND loses a distinction on zero, OR on one. The constant
            // term accounts for either polarity. For a read-only source
            // the low bit picks the polarity and the rest pick the slot.
            let merged = if control < 2 * settings {
                let linear = (u & control).count_ones() % 2;
                q == (usize::try_from(linear).unwrap() ^ (control / settings))
            } else {
                let choice = control - 2 * settings;
                ((u >> (choice / 2)) & 1) == (choice & 1)
            };

            // XOR by v changes only x and y. At the first collision
            // the rest of the program loses all ability to separate
            // these two rows, including access through read-only inputs.
            let row = 4 * u + xy;
            if merged && ((f >> row) ^ (f >> (row ^ v))) & 1 != 0 {
                return false;
            }
        }
    }
    true
}

/// Read the low two index bits as x and y and the next two as z and w.
/// First predict which targets survive. Only then consult the search.
fn predictions() -> Vec<bool> {
    let passed: Vec<_> = (0..65536).map(|f| passes_first_loss(f, 2)).collect();
    let count = passed.iter().filter(|&&ok| ok).count();
    assert_eq!(count, 52_960);
    println!("Four-input functions passing the necessary test {count} of 65536");

    // Changing the selector from z to z XOR w makes it impossible.
    // However, add a fifth input t which selects x alone when clear.
    // Losing y there is harmless. The new function now passes the test
    // even though fixing t to one leaves the impossible selector.
    let [x, y, z, w] = [0xaaaa, 0xcccc, 0xf0f0, 0xff00];
    assert!(passed[x ^ ((x ^ y) & z)]);
    let select = x ^ ((x ^ y) & (z ^ w));
    assert_eq!(select, 0xacca);
    assert!(!passed[select]);
    assert!(passes_first_loss(x | (select << 16), 3));

    // Clear X, load Z using OR, XOR in W, then OR in Y. Its proposed
    // partner under four-input even parity fails the necessary test.
    let simple = y | (z ^ w);
    let even = x ^ y ^ z ^ w ^ 0xffff;
    assert!(passed[simple]);
    assert!(!passed[simple ^ even]);
    passed
}

/// The search never calls the filter. Compare every mask, since two
/// wrong answers could cancel if we checked just the total.
fn compare(passed: &[bool]) {
    let [x, y, z, w] = [0xaaaa, 0xcccc, 0xf0f0, 0xff00];
    let (cost, pairs) = costs([z, w]);
    assert_eq!(pairs, 345_747_328);
    assert_eq!(passed.len(), cost.len());
    for (f, &length) in cost.iter().enumerate() {
        assert_eq!(length != u8::MAX, passed[f], "mask {f:04x}");
    }
    let counts = histogram(&cost);
    assert_eq!(
        counts,
        [1, 11, 80, 478, 2171, 7211, 14950, 16166, 8842, 2793, 257]
    );
    println!("Reached {pairs} register pairs");
    println!("Four-input functions by minimum cost {counts:?}");
    println!("The filter agrees with search for all 65536 masks.");

    // Count reachable outputs whose parity partners have no program.
    assert_eq!(cost[y | (z ^ w)], 4);
    let even = x ^ y ^ z ^ w ^ 0xffff;
    let stranded = (0..65536)
        .filter(|&f| passed[f] && !passed[f ^ even])
        .count();
    assert_eq!(stranded, 8960);
    println!("Reachable functions with unreachable parity partners {stranded}");
}

fn main() {
    three();
    let passed = predictions();
    if std::env::args().any(|arg| arg == "--full") {
        compare(&passed);
    }
}

#[test]
fn check_small_examples() {
    three();
    predictions();
}
