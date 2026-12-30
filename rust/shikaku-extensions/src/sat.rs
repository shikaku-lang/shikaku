//! Can a different topological order use fewer live values?
//!
//! In the example, computing four inputs first costs four slots. Computing
//! one pair and combining it before starting the other pair needs three.
//! Search for a total order, then check it with [`peak_live`]. A negative
//! result includes a proof to replay against the ordered clauses.
//!
//! This experimental builder uses an allocator. The small graph limit
//! keeps the subset encoding finite. A decision budget alone cannot
//! bound propagation, learned clauses, proof size, or total memory.

use crate::graph::peak_live;
use alloc::{vec, vec::Vec};
use shikaku_sat::{Cnf, Lit, SolveResult, Solver, Var, enumerate, proof::Proof};

/// The subset encoding examines at most 256 masks per cut.
pub const MAX_NODES: usize = 8;

/// Search distinguishes a checked witness from an unverified refutation
/// and from a decision allowance that ran out.
#[derive(Debug)]
pub enum Outcome<const N: usize> {
    /// The original graph admits this order at the measured peak.
    Found { order: [usize; N], peak: usize },
    /// Replay this log against [`Problem::cnf`] before claiming infeasibility.
    Refutation(Proof),
    /// No conclusion about the existence of a schedule.
    Interrupted,
}

/// An encoding or solver failure is distinct from search exhaustion.
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    /// The graph exceeds [`MAX_NODES`].
    TooLarge,
    /// A dependency or output refers to a missing vertex.
    BadIndex,
    /// The assignment failed a clause or the original scheduling predicate.
    InvalidModel,
    /// An unsatisfiable answer arrived without a proof log.
    MissingProof,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::TooLarge => "the SAT experiment accepts up to eight nodes",
            Self::BadIndex => "a node index is outside the graph",
            Self::InvalidModel => "the assignment failed the clause or schedule check",
            Self::MissingProof => "the solver returned no proof log",
        })
    }
}

impl core::error::Error for Error {}

/// A fixed graph, a proposed peak bound, and the clauses for that question.
/// Keep the original inputs so a candidate cannot choose its own graph.
pub struct Problem<'a, const N: usize> {
    inputs: &'a [&'a [usize]; N],
    outputs: &'a [usize],
    limit: usize,
    cnf: Cnf,
}

impl<'a, const N: usize> Problem<'a, N> {
    /// Encode the same graph and retained outputs as [`peak_live`].
    /// Repeated references count as one live value. Cycles are valid
    /// questions with no topological order.
    pub fn new(
        inputs: &'a [&'a [usize]; N],
        outputs: &'a [usize],
        limit: usize,
    ) -> Result<Self, Error> {
        if N > MAX_NODES {
            return Err(Error::TooLarge);
        }

        // The first N*N slots identify ordered pairs. Use only the
        // upper triangle. Reversing a pair negates that literal.
        // The second square holds one flag per (cut, value). With
        // N <= 8, all indices are below 128 even on a 32-bit host.
        let mut clauses = Vec::new();
        let live = |v, t| Var::from_index(N * N + t * N + v).pos();

        // Exclude both orientations of every directed triangle.
        // If a precedes b and b precedes c, the reverse edge c to a
        // would form one. Thus the pairwise choices are transitive.
        for a in 0..N {
            for b in a + 1..N {
                for c in b + 1..N {
                    let cycle = [before::<N>(a, b), before::<N>(b, c), before::<N>(c, a)];
                    clauses.push(cycle.to_vec());
                    clauses.push(cycle.map(|v| !v).to_vec());
                }
            }
        }

        // An edge u -> v forces u before v. At the cut just after t,
        // u must still be live whenever u <= t < v in the chosen order.
        // At t = u the first comparison is automatic. At t = v the
        // value may already have died. Ignore repeated uses by v.
        let mut used = [false; N];
        for (v, deps) in inputs.iter().enumerate() {
            let mut seen = [false; N];
            for &u in *deps {
                if u >= N {
                    return Err(Error::BadIndex);
                }
                if seen[u] {
                    continue;
                }
                seen[u] = true;
                used[u] = true;
                if u == v {
                    // A self-edge makes the order impossible.
                    clauses.push(vec![]);
                    continue;
                }
                clauses.push(vec![before::<N>(u, v)]);
                for t in 0..N {
                    if t != v {
                        let mut clause = vec![!before::<N>(t, v), live(u, t)];
                        if t != u {
                            clause.push(!before::<N>(u, t));
                        }
                        clauses.push(clause);
                    }
                }
            }
        }

        // Each output stays live from its own cut onward. If every
        // other node has a user, only this output can come last, so
        // its own cut is the only one we need to constrain.
        let mut retained = [false; N];
        for &v in outputs {
            if v >= N {
                return Err(Error::BadIndex);
            }
            if retained[v] {
                continue;
            }
            retained[v] = true;
            clauses.push(vec![live(v, v)]);
            if (0..N).any(|u| u != v && !used[u]) {
                for t in 0..N {
                    if t != v {
                        clauses.push(vec![!before::<N>(v, t), live(v, t)]);
                    }
                }
            }
        }

        // Forbid every subset of limit + 1 simultaneously live values.
        // Extra true flags can only tighten the bound. Conversely an
        // order meeting the bound can set exactly the needed flags.
        if limit < N {
            let forbidden = u32::try_from(limit + 1).map_err(|_| Error::TooLarge)?;
            for t in 0..N {
                for mask in 1_u16..(1 << N) {
                    if mask.count_ones() == forbidden {
                        clauses.push(
                            (0..N)
                                .filter(|v| mask & (1 << v) != 0)
                                .map(|v| !live(v, t))
                                .collect(),
                        );
                    }
                }
            }
        }
        let cnf = Cnf {
            num_vars: 2 * N * N,
            clauses,
        };
        Ok(Self {
            inputs,
            outputs,
            limit,
            cnf,
        })
    }

    /// Ordered input for checking an LRAT refutation. Clause IDs start at one.
    pub fn cnf(&self) -> &Cnf {
        &self.cnf
    }

    /// Try at most `decisions` guesses. Propagation may settle a question
    /// even with zero guesses. The solver gets a fresh log on each call.
    pub fn search(&self, decisions: u64) -> Result<Outcome<N>, Error> {
        let mut solver = Solver::new();
        solver.enable_proof();
        // Supply all clauses in order even if a prefix contradicts itself.
        // Some shapes leave variables unused. Declare those slots too.
        for clause in &self.cnf.clauses {
            solver.add_clause(clause);
        }
        solver.ensure_vars(self.cnf.num_vars);

        match solver.solve_with_budget(decisions) {
            SolveResult::Interrupted => Ok(Outcome::Interrupted),
            SolveResult::Unsat => solver
                .take_proof()
                .map(Outcome::Refutation)
                .ok_or(Error::MissingProof),
            SolveResult::Sat(model) => {
                if !enumerate::model_satisfies(&self.cnf, &model) {
                    return Err(Error::InvalidModel);
                }
                // The rank of x in a strict total order is its number
                // of predecessors. Validate the resulting sequence
                // independently of every solver-supplied liveness bit.
                let mut order = core::array::from_fn(|i| i);
                order.sort_unstable_by_key(|&x| {
                    (0..N)
                        .filter(|&y| {
                            if x == y {
                                return false;
                            }
                            let lit = before::<N>(y, x);
                            model[lit.var().index()] != lit.is_negated()
                        })
                        .count()
                });
                let peak = peak_live(self.inputs, self.outputs, &order)
                    .filter(|&peak| peak <= self.limit)
                    .ok_or(Error::InvalidModel)?;
                Ok(Outcome::Found { order, peak })
            }
        }
    }
}

// Callers always supply two distinct indices below N.
fn before<const N: usize>(a: usize, b: usize) -> Lit {
    if a < b {
        Var::from_index(a * N + b).pos()
    } else {
        Var::from_index(b * N + a).neg()
    }
}
