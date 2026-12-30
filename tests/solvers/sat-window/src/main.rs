//! Which bitwise expression should the attribute emit between wrapping
//! arithmetic and the saturation correction? Solve once offline. Emit
//! the same witness as portable Rust and as concrete pi32v2 updates.
//!
//! No instruction in the window mixes bit positions. Bit 31 is the
//! only observation of r0, r1 is dead on exit, and r2 must survive.
//! One program must therefore satisfy all eight triples of sign bits.

#![forbid(unsafe_code)]

use shikaku_sat::{Cnf, Lit, SolveResult, Solver, Var, enumerate};
use std::{env, fmt::Write, fs, path::Path};

#[derive(Clone, Copy)]
enum Arithmetic {
    Add,
    Subtract,
}

impl Arithmetic {
    fn name(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Subtract => "subtract",
        }
    }

    // Adding like signs overflows when the result changes sign.
    // Subtraction instead needs opposite operand signs.
    fn overflow(self, [x, y, z]: [bool; 3]) -> bool {
        let eligible = match self {
            Self::Add => x == y,
            Self::Subtract => x != y,
        };
        eligible && x != z
    }
}

#[derive(Clone, Copy)]
enum Op {
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy)]
struct Instruction {
    op: Op,
    dst: usize,
    src: usize,
}

impl Instruction {
    fn operator(self) -> &'static str {
        match self.op {
            Op::And => "&",
            Op::Or => "|",
            Op::Xor => "^",
        }
    }

    fn render(self, regs: [&str; 3]) -> String {
        format!("{} {}= {}", regs[self.dst], self.operator(), regs[self.src])
    }

    // All allowed updates have a two-byte form. The low byte holds
    // the opcode in bits 7 and 3, src in 6..4 and dst in 2..0.
    fn encode(self) -> [u8; 2] {
        let base = match self.op {
            Op::And => 0x80,
            Op::Or => 0x00,
            Op::Xor => 0x08,
        };
        let dst = u8::try_from(self.dst).unwrap();
        let src = u8::try_from(self.src).unwrap();
        assert!(dst < 2 && src < 3);
        [base | (src << 4) | dst, 0x19]
    }
}

fn fresh(cnf: &mut Cnf) -> Lit {
    let var = Var::from_index(cnf.num_vars);
    cnf.num_vars += 1;
    var.pos()
}

// Each step has 3 x 2 x 3 choices. The source may alias the
// destination. Reads always refer to the old register file.
fn choose(cnf: &mut Cnf) -> Vec<(Lit, Instruction)> {
    let mut choices = Vec::new();
    for op in [Op::And, Op::Or, Op::Xor] {
        for dst in 0..2 {
            for src in 0..3 {
                choices.push((fresh(cnf), Instruction { op, dst, src }));
            }
        }
    }

    // At least one choice, and no two choices simultaneously.
    cnf.clauses.push(choices.iter().map(|&(s, _)| s).collect());
    for (i, &(s, _)) in choices.iter().enumerate() {
        for &(other, _) in &choices[..i] {
            cnf.clauses.push(vec![!s, !other]);
        }
    }
    choices
}

fn equals(bit: Lit, value: bool) -> Lit {
    if value { bit } else { !bit }
}

fn transition(cnf: &mut Cnf, old: [Lit; 3], choices: &[(Lit, Instruction)]) -> [Lit; 3] {
    // Reuse the literal for r2. No assignment can change the result
    // of the wrapping add or subtract.
    let new = [fresh(cnf), fresh(cnf), old[2]];
    for &(selected, Instruction { op, dst, src }) in choices {
        // The implication (selected AND dst=a AND src=b) -> dst'=f(a,b)
        // is a clause with three negated premises and one conclusion.
        for a in [false, true] {
            for b in [false, true] {
                let out = match op {
                    Op::And => a && b,
                    Op::Or => a || b,
                    Op::Xor => a != b,
                };
                cnf.clauses.push(vec![
                    !selected,
                    !equals(old[dst], a),
                    !equals(old[src], b),
                    equals(new[dst], out),
                ]);
            }
        }
        // The other writable register must keep its previous value.
        let other = 1 - dst;
        cnf.clauses.push(vec![!selected, !old[other], new[other]]);
        cnf.clauses.push(vec![!selected, old[other], !new[other]]);
    }
    new
}

// Replay all eight rows in parallel. Bit i of each byte represents
// row i, where the three low bits of i give the signs of x, y, z.
// Overflow occurs in rows 3 and 4 for addition, 1 and 6 for subtraction.
fn valid(kind: Arithmetic, program: &[Instruction]) -> bool {
    let mut r = [0xaa_u8, 0xcc, 0xf0];
    for &Instruction { op, dst, src } in program {
        if dst >= 2 || src >= 3 {
            return false;
        }
        r[dst] = match op {
            Op::And => r[dst] & r[src],
            Op::Or => r[dst] | r[src],
            Op::Xor => r[dst] ^ r[src],
        };
    }
    r[2] == 0xf0
        && r[0]
            == match kind {
                Arithmetic::Add => 0x18,
                Arithmetic::Subtract => 0x42,
            }
}

fn dimacs(cnf: &Cnf) -> String {
    let mut text = format!("p cnf {} {}\n", cnf.num_vars, cnf.clauses.len());
    for clause in &cnf.clauses {
        for lit in clause {
            write!(text, "{} ", lit.to_dimacs()).unwrap();
        }
        text.push_str("0\n");
    }
    text
}

// Write both sides of a refutation in the original clause order. Only
// UNSAT excludes a length. Exhausting the decision budget aborts the run
// before it can write a replacement for the shipped module.
fn solve(cnf: &Cnf, dir: &Path, tag: &str) -> std::io::Result<Option<Vec<bool>>> {
    let mut solver = Solver::new();
    solver.enable_proof();
    solver.ensure_vars(cnf.num_vars);
    for clause in &cnf.clauses {
        solver.add_clause(clause);
    }
    fs::write(dir.join(format!("{tag}.cnf")), dimacs(cnf))?;
    print!(
        "{tag}  {} vars  {} clauses  ",
        cnf.num_vars,
        cnf.clauses.len()
    );
    match solver.solve_with_budget(100_000) {
        SolveResult::Interrupted => Err(std::io::Error::other(format!("interrupted at {tag}"))),
        SolveResult::Unsat => {
            let proof = solver
                .take_proof()
                .expect("missing refutation")
                .to_lrat()
                .unwrap();
            println!("UNSAT  {} LRAT lines", proof.lines().count());
            fs::write(dir.join(format!("{tag}.lrat")), proof)?;
            Ok(None)
        }
        SolveResult::Sat(model) => {
            assert!(enumerate::model_satisfies(cnf, &model));
            Ok(Some(model))
        }
    }
}

// Overflow.lean reduces every two-gate circuit to a single wire that
// would have to distinguish three cases. Each pair must differ, ruling
// out both 00 and 11. Lean reconstructs these six clauses independently
// and checks the proof in the kernel, even without this generator.
fn circuit_bound(dir: &Path) -> std::io::Result<()> {
    let mut cnf = Cnf {
        num_vars: 0,
        clauses: Vec::new(),
    };
    let [a, b, c] = [(); 3].map(|_| fresh(&mut cnf));
    for (x, y) in [(b, c), (a, c), (a, b)] {
        cnf.clauses.push(vec![x, y]);
        cnf.clauses.push(vec![!x, !y]);
    }
    assert!(solve(&cnf, dir, "overflow")?.is_none());
    Ok(())
}

// Put independent updates in destination order, matching the add probe.
// The subtraction reads r0 before overwriting it. Swapping those two
// instructions would destroy x before the first comparison can use it.
fn schedule(program: &mut [Instruction]) {
    if let [a, b, ..] = program {
        if a.dst > b.dst && a.src != b.dst && b.src != a.dst {
            std::mem::swap(a, b);
        }
    }
}

fn search(kind: Arithmetic, dir: &Path) -> std::io::Result<Vec<Instruction>> {
    for length in 0..=3 {
        let mut cnf = Cnf {
            num_vars: 0,
            clauses: Vec::new(),
        };

        // Allocate selectors once, outside the row loop. Otherwise
        // the solver could pick a different program for each input.
        let slots: Vec<_> = (0..length).map(|_| choose(&mut cnf)).collect();
        for row in 0..8 {
            let signs = [row & 1 != 0, row & 2 != 0, row & 4 != 0];
            let mut regs = signs.map(|sign| {
                let bit = fresh(&mut cnf);
                cnf.clauses.push(vec![equals(bit, sign)]);
                bit
            });
            for choices in &slots {
                regs = transition(&mut cnf, regs, choices);
            }
            cnf.clauses
                .push(vec![equals(regs[0], kind.overflow(signs))]);
        }

        let tag = format!("{}-{length}", kind.name());
        let Some(model) = solve(&cnf, dir, &tag)? else {
            continue;
        };
        let mut program = Vec::new();
        for choices in slots {
            let mut picked = choices.into_iter().filter(|(s, _)| model[s.var().index()]);
            let (_, inst) = picked.next().expect("missing instruction");
            assert!(picked.next().is_none());
            program.push(inst);
        }
        assert!(valid(kind, &program));
        schedule(&mut program);
        assert!(valid(kind, &program));
        println!("SAT  all eight rows checked");
        return Ok(program);
    }
    panic!("no program up to three instructions");
}

// Symbolically execute each update. The attribute binds x to (z, x),
// leaving y untouched. A register holds an expression and the step at
// which it was produced. All three operations commute, so put the older
// value first to preserve the order of the independent subexpressions.
// Equal ages keep the destination first. For subtraction this lets LLVM
// overwrite y before consuming the last copy of x.
fn expression(program: &[Instruction]) -> String {
    let mut regs = ["#x.1", "#y", "#x.0"].map(|name| (name.to_owned(), 0));
    for (step, &inst) in program.iter().enumerate() {
        let mut a = &regs[inst.dst];
        let mut b = &regs[inst.src];
        if b.1 < a.1 {
            std::mem::swap(&mut a, &mut b);
        }
        regs[inst.dst] = (format!("({} {} {})", a.0, inst.operator(), b.0), step + 1);
    }
    regs[0].0.clone()
}

fn main() -> std::io::Result<()> {
    let out = env::args_os().nth(1).expect("pass a new output directory");
    let dir = Path::new(&out);
    fs::create_dir(dir)?;
    circuit_bound(dir)?;
    let mut module = String::from(
        "//! Generated by tests/solvers/sat-window. Regenerate both masks and their LRAT proofs together.\n\
         //! x holds (wrapped result, original x). Only bit 31 of each expression is observed.\n\n\
         use quote::{ToTokens, quote};\nuse syn::Ident;\n",
    );
    for kind in [Arithmetic::Add, Arithmetic::Subtract] {
        // Keep the surrounding instructions from the two upstream probes.
        // The suffix consumes only the sign of r0 and the full word r2.
        let name = kind.name();
        let (prefix, expr, first) = match kind {
            Arithmetic::Add => ("r2 = r1 + r0", "y.wrapping_add(x)", [0x12, 0x1c]),
            Arithmetic::Subtract => ("r2 = r0 - r1", "x.wrapping_sub(y)", [0x0a, 0x1e]),
        };
        let mut asm = format!(".text\n{prefix}\n");
        let mut bytes = first.to_vec();
        let mut rust = format!(
            "#![no_std]\n\n#[unsafe(no_mangle)]\npub fn {name}(mut x: i32, mut y: i32) -> i32 {{\n    let z = {expr};\n"
        );
        let program = search(kind, dir)?;
        writeln!(
            module,
            "\npub(super) fn {name}(x: &Ident, y: &Ident) -> impl ToTokens {{\n    quote!{}\n}}",
            expression(&program)
        )
        .unwrap();
        for inst in program {
            let line = inst.render(["r0", "r1", "r2"]);
            println!("  {line}");
            writeln!(asm, "{line}").unwrap();
            bytes.extend(inst.encode());
            writeln!(rust, "    {};", inst.render(["x", "y", "z"])).unwrap();
        }
        // On overflow the desired endpoint has the opposite sign to z.
        // Replicate z's sign and flip the top bit to get this endpoint.
        // Mask the bits that differ from z, then XOR to flip them.
        asm.push_str("r1 = r2 >>> 31\nr1 ^= r2\nr1 ^= 0x80000000\n");
        asm.push_str("r0 = r0 >>> 31\nr0 &= r1\nr0 ^= r2\nrts\n");
        bytes.extend([
            0xa9, 0xbf, 0x29, 0x19, 0x39, 0x3f, 0x88, 0xbf, 0x90, 0x19, 0x28, 0x19, 0x80, 0x00,
        ]);
        rust.push_str("    y = z >> 31;\n    y ^= z;\n    y ^= i32::MIN;\n");
        rust.push_str("    x >>= 31;\n    x &= y;\n    x ^= z;\n    x\n}\n");
        fs::write(dir.join(format!("{name}.s")), asm)?;
        fs::write(dir.join(format!("{name}.bin")), bytes)?;
        fs::write(dir.join(format!("{name}.rs")), rust)?;
    }
    fs::write(dir.join("overflow.rs"), module)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_detects_wrong_registers_and_opcodes() {
        let mut p = [
            Instruction {
                op: Op::Xor,
                dst: 1,
                src: 0,
            },
            Instruction {
                op: Op::Xor,
                dst: 0,
                src: 2,
            },
            Instruction {
                op: Op::And,
                dst: 0,
                src: 1,
            },
        ];
        // The first subtraction update reads x. Reordering the pair
        // would read the new comparison instead and break the result.
        schedule(&mut p);
        assert!(valid(Arithmetic::Subtract, &p));
        assert!(!valid(Arithmetic::Add, &p));
        p[0].src = 1;
        assert!(!valid(Arithmetic::Subtract, &p));
        p[0].src = 2;
        // Addition reads z twice. Neither operand needs the other
        // update, so put the comparison writing r0 first.
        schedule(&mut p);
        assert_eq!(p[0].dst, 0);
        assert!(valid(Arithmetic::Add, &p));
        p[2].op = Op::Or;
        assert!(!valid(Arithmetic::Add, &p));
        p[2].dst = 2;
        assert!(!valid(Arithmetic::Add, &p));
    }
}
