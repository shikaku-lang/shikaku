// Adapted by the Shikaku developers from Paul Tristan Wagner's SMT-Rex.
// See README.md for the upstream revision and changes.

//! What do we learn when a guess fails? If assuming `x` forces both
//! `y` and `!y`, learn `!x` and undo the guess. Conflict-driven clause
//! learning (CDCL) generalizes this step to a trail of many decisions.
//!
//! See Een and Sorensson, [An Extensible SAT-solver](https://minisat.se/downloads/MiniSat.pdf),
//! sections 3 and 4. Watch lists index clauses by literal. A clause
//! reference stays valid when its literals move during propagation.

use crate::heap::VarHeap;
use crate::proof::{ClauseId, Proof, Step};
use crate::{Lbool, Lit, NoTheory, Theory, Var};
#[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
use alloc::sync::Arc;
use alloc::{vec, vec::Vec};
#[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
use core::sync::atomic::{AtomicBool, Ordering};

/// Index of a clause in the solver's clause vector.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ClauseRef(u32);

impl ClauseRef {
    fn index(self) -> usize {
        usize::try_from(self.0).expect("clause indices originate in the clause vector")
    }
}

/// A clause false under the current assignment, with its proof id.
type Conflict = (Vec<Lit>, ClauseId);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Reason {
    Decision,
    Clause(ClauseRef),
    /// Theory-propagated literal. Its reason clause is materialized lazily via `Theory::explain`.
    Theory,
}

struct Clause {
    literals: Vec<Lit>,
    /// Proof id (0 when no proof is logged).
    id: ClauseId,
    learnt: bool,
    /// Literal Block Distance (number of distinct decision levels), used for reduction.
    lbd: u32,
    activity: f64,
    deleted: bool,
}

#[derive(Clone, Copy)]
struct Watch {
    clause: ClauseRef,
    /// Some other literal of the clause. If it is true, the clause need not be visited.
    blocker: Lit,
}

/// Outcome of a search. An interrupted search leaves the question open.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SolveResult {
    /// A total assignment in variable order.
    Sat(Vec<bool>),
    /// No assignment satisfies all the clauses.
    Unsat,
    /// The decision allowance ran out or a caller requested cancellation.
    Interrupted,
}

/// A growing conjunction of clauses. Solving can preserve learned clauses
/// across calls. Use [`Solver::new`] for plain propositional problems.
pub struct Solver<T: Theory = NoTheory> {
    theory: T,
    num_vars: usize,
    clauses: Vec<Clause>,
    learnts: Vec<ClauseRef>,
    watches: Vec<Vec<Watch>>, // length 2*num_vars

    // assignment / trail (struct-of-arrays)
    assigns: Vec<Lbool>,
    polarity: Vec<bool>, // saved phase
    level: Vec<u32>,
    reason: Vec<Reason>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,

    // VSIDS
    activity: Vec<f64>,
    var_inc: f64,
    var_decay: f64,
    order: VarHeap,

    // clause activity (for learnt reduction)
    cla_inc: f64,
    cla_decay: f64,

    /// False once unsatisfiability is detected at level 0.
    ok: bool,

    // reusable scratch
    seen: Vec<bool>,
    lbd_stamp: Vec<u64>,
    lbd_counter: u64,

    /// Raised from outside (Ctrl-C, a timeout watchdog) to stop `solve` early.
    #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
    stop: Option<Arc<AtomicBool>>,

    // proof logging (see `enable_proof`)
    proof: Option<Proof>,
    started: bool,
    /// For a variable assigned at level 0: the id of the unit clause asserting it (0 = not yet
    /// derived).
    unit_id: Vec<ClauseId>,
    /// Position of each assigned variable on the trail, to order proof hints.
    trail_pos: Vec<u32>,
}

impl Default for Solver<NoTheory> {
    fn default() -> Self {
        Solver::new()
    }
}

impl Solver<NoTheory> {
    /// A pure-SAT solver (no theory attached).
    pub fn new() -> Solver<NoTheory> {
        Solver::with_theory(NoTheory)
    }
}

impl<T: Theory> Solver<T> {
    /// A solver driving `theory` (DPLL(T)).
    pub fn with_theory(theory: T) -> Solver<T> {
        Solver {
            theory,
            num_vars: 0,
            clauses: Vec::new(),
            learnts: Vec::new(),
            watches: Vec::new(),
            assigns: Vec::new(),
            polarity: Vec::new(),
            level: Vec::new(),
            reason: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            activity: Vec::new(),
            var_inc: 1.0,
            var_decay: 0.95,
            order: VarHeap::default(),
            cla_inc: 1.0,
            cla_decay: 0.999,
            ok: true,
            seen: Vec::new(),
            lbd_stamp: Vec::new(),
            lbd_counter: 0,
            #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
            stop: None,
            proof: None,
            started: false,
            unit_id: Vec::new(),
            trail_pos: Vec::new(),
        }
    }

    /// Record all input and derived clauses. The LRAT writer numbers
    /// input clauses in order, even when simplification derives a unit early.
    ///
    /// # Panics
    /// Panics after the first clause or search. A late log would omit premises.
    pub fn enable_proof(&mut self) {
        assert!(
            !self.started,
            "enable proof logging before adding clauses or solving"
        );
        self.proof = Some(Proof::new());
        self.unit_id.resize(self.num_vars, 0);
        self.trail_pos.resize(self.num_vars, 0);
    }

    /// Inspect the log without interrupting recording.
    pub fn proof(&self) -> Option<&Proof> {
        self.proof.as_ref()
    }

    /// Stop recording and take the log. Only an unsatisfiable instance
    /// gives a refutation, which still needs independent checking.
    pub fn take_proof(&mut self) -> Option<Proof> {
        self.proof.take()
    }

    fn log(&mut self, step: Step) {
        if let Some(p) = &mut self.proof {
            p.steps.push(step);
        }
    }

    fn fresh_id(&mut self) -> ClauseId {
        self.proof.as_mut().map_or(0, Proof::fresh_id)
    }

    /// Log a theory lemma and return its id.
    fn log_theory(&mut self, literals: &[Lit]) -> ClauseId {
        if self.proof.is_none() {
            return 0;
        }
        let id = self.fresh_id();
        self.log(Step::Theory {
            id,
            literals: literals.to_vec(),
        });
        id
    }

    /// The id of a unit clause asserting the level-0 literal of `v`, derived on first use from
    /// the literal's reason and the units of the reason's other literals.
    fn root_unit_id(&mut self, root: Var) -> ClauseId {
        if self.unit_id[root.index()] != 0 {
            return self.unit_id[root.index()];
        }

        // An implication chain can be as deep as the formula. Keep its
        // unfinished justifications on the heap. Visit each reason before
        // emitting the unit that cites it, in the original literal order.
        enum Pending {
            Visit(Var),
            Emit(Lit, ClauseId, Vec<Var>),
        }
        let mut pending = vec![Pending::Visit(root)];
        while let Some(step) = pending.pop() {
            match step {
                Pending::Visit(v) => {
                    if self.unit_id[v.index()] != 0 {
                        continue;
                    }
                    let lit = self.trail
                        [usize::try_from(self.trail_pos[v.index()]).expect("valid trail position")];
                    let (reason, id) = match self.reason[v.index()] {
                        Reason::Clause(c) => {
                            let c = &self.clauses[c.index()];
                            (c.literals.clone(), c.id)
                        }
                        Reason::Theory => {
                            let clause = self.theory.explain(lit);
                            let id = self.log_theory(&clause);
                            (clause, id)
                        }
                        Reason::Decision => unreachable!("root assertions already have unit IDs"),
                    };
                    // Each premise must have been assigned earlier. Reject
                    // circular explanations from a custom theory. Insert
                    // the conclusion below those visits on the LIFO stack.
                    let parents: Vec<_> = reason
                        .into_iter()
                        .map(Lit::var)
                        .filter(|&u| u != v)
                        .collect();
                    let start = pending.len();
                    for &u in parents.iter().rev() {
                        assert!(self.trail_pos[u.index()] < self.trail_pos[v.index()]);
                        if self.unit_id[u.index()] == 0 {
                            pending.push(Pending::Visit(u));
                        }
                    }
                    pending.insert(start, Pending::Emit(lit, id, parents));
                }
                Pending::Emit(lit, reason, parents) => {
                    let units = parents
                        .into_iter()
                        .map(|v| (self.trail_pos[v.index()], self.unit_id[v.index()]))
                        .collect();
                    let id = self.fresh_id();
                    self.log(Step::Derived {
                        id,
                        literals: vec![lit],
                        hints: rup_hints(units, reason),
                    });
                    self.unit_id[lit.var().index()] = id;
                }
            }
        }
        self.unit_id[root.index()]
    }

    /// `(trail position, unit clause id)` of the level-0 variable `v`.
    fn unit_hint(&mut self, v: Var) -> (u32, ClauseId) {
        (self.trail_pos[v.index()], self.root_unit_id(v))
    }

    /// Assert a level-0 literal justified by the unit clause `id`.
    fn enqueue_root(&mut self, l: Lit, id: ClauseId) {
        debug_assert_eq!(self.decision_level(), 0);
        self.enqueue(l, Reason::Decision);
        if self.proof.is_some() {
            self.unit_id[l.var().index()] = id;
        }
    }

    /// Log the empty clause, from a clause `id` whose literals are all false at level 0.
    fn log_refutation(&mut self, literals: &[Lit], id: ClauseId) {
        if self.proof.is_none() {
            return;
        }
        let units = literals.iter().map(|l| self.unit_hint(l.var())).collect();
        let hints = rup_hints(units, id);
        let empty = self.fresh_id();
        self.log(Step::Derived {
            id: empty,
            literals: Vec::new(),
            hints,
        });
    }

    /// Mutable access to the attached theory (e.g. to register atoms before solving).
    pub fn theory_mut(&mut self) -> &mut T {
        &mut self.theory
    }

    pub fn theory(&self) -> &T {
        &self.theory
    }

    /// Make `solve` return [`SolveResult::Interrupted`] soon after `flag` becomes true. The flag
    /// is read once per search step, so the cost is one relaxed atomic load.
    #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
    pub fn set_stop_flag(&mut self, flag: Arc<AtomicBool>) {
        self.stop = Some(flag);
    }

    fn stop_requested(&self) -> bool {
        #[cfg(all(target_has_atomic = "ptr", target_has_atomic = "8"))]
        {
            self.stop
                .as_ref()
                .is_some_and(|f| f.load(Ordering::Relaxed))
        }
        #[cfg(not(all(target_has_atomic = "ptr", target_has_atomic = "8")))]
        {
            false
        }
    }

    /// Ensure variables `0..n` exist.
    pub fn ensure_vars(&mut self, n: usize) {
        if n <= self.num_vars {
            return;
        }
        // Both polarities share the same dense variable index. Check
        // the packed representation and watch count before resizing.
        assert!(
            i32::try_from(n).is_ok(),
            "variable count exceeds DIMACS range"
        );
        let watches = n.checked_mul(2).expect("watch count overflow");
        self.assigns.resize(n, Lbool::Undef);
        self.polarity.resize(n, false);
        self.level.resize(n, 0);
        self.reason.resize(n, Reason::Decision);
        self.activity.resize(n, 0.0);
        self.seen.resize(n, false);
        self.lbd_stamp.resize(n, 0);
        if self.proof.is_some() {
            self.unit_id.resize(n, 0);
            self.trail_pos.resize(n, 0);
        }
        self.watches.resize(watches, Vec::new());
        for v in self.num_vars..n {
            let var = Var::from_index(v);
            self.order.insert(&self.activity, var);
        }
        self.num_vars = n;
    }

    #[inline]
    fn value(&self, l: Lit) -> Lbool {
        match self.assigns[l.var().index()] {
            Lbool::Undef => Lbool::Undef,
            v => {
                // `v` is the variable's value. The literal's value flips if negated.
                if l.is_negated() {
                    if v == Lbool::True {
                        Lbool::False
                    } else {
                        Lbool::True
                    }
                } else {
                    v
                }
            }
        }
    }

    #[inline]
    fn decision_level(&self) -> u32 {
        u32::try_from(self.trail_lim.len()).expect("at most one decision per variable")
    }

    /// Undo every decision, keeping learnt clauses, so clauses can be added between solves.
    pub fn backtrack_to_root(&mut self) {
        self.backtrack(0);
    }

    /// Add a clause (DIMACS-style literal list). Returns `false` if this makes the formula
    /// trivially unsatisfiable. A previous model may depend on guesses,
    /// so undo them before simplifying a new clause.
    pub fn add_clause(&mut self, literals: &[Lit]) -> bool {
        self.backtrack_to_root();
        self.started = true;
        let id = self.fresh_id();
        if let Some(proof) = &mut self.proof {
            proof.steps.push(Step::Input {
                id,
                literals: literals.to_vec(),
            });
        }
        self.add_root_clause(literals, id)
    }

    // Root facts survive every backjump. Use the same simplification
    // for input clauses and unconditional lemmas, but retain the source
    // of each clause in the proof log.
    fn add_root_clause(&mut self, literals: &[Lit], id: ClauseId) -> bool {
        if !self.ok {
            return false;
        }
        // Drop duplicates and false literals. Skip tautologies and satisfied clauses.
        if let Some(mv) = literals.iter().map(|l| l.var().index()).max() {
            self.ensure_vars(mv + 1);
        }
        let mut c: Vec<Lit> = Vec::with_capacity(literals.len());
        let mut dropped: Vec<Lit> = Vec::new();
        for &l in literals {
            match self.value(l) {
                Lbool::True => return true,
                Lbool::False if self.proof.is_some() => dropped.push(l),
                Lbool::False => {}
                Lbool::Undef => {
                    if c.contains(&!l) {
                        return true;
                    }
                    if !c.contains(&l) {
                        c.push(l);
                    }
                }
            }
        }
        // Justify simplification with the input and the dropped units.
        // An empty input is already a contradiction. Cite it explicitly
        // so even that proof has a final empty-clause derivation.
        let id = if self.proof.is_some() && (c.is_empty() || c.len() != literals.len()) {
            let mut units: Vec<(u32, ClauseId)> =
                dropped.iter().map(|l| self.unit_hint(l.var())).collect();
            units.sort_unstable();
            units.dedup();
            let hints = rup_hints(units, id);
            let derived = self.fresh_id();
            self.log(Step::Derived {
                id: derived,
                literals: c.clone(),
                hints,
            });
            derived
        } else {
            id
        };
        match c.len() {
            0 => {
                self.ok = false;
                false
            }
            1 => {
                self.enqueue_root(c[0], id);
                true
            }
            _ => {
                self.attach_clause(c, false, id);
                true
            }
        }
    }

    fn attach_clause(&mut self, literals: Vec<Lit>, learnt: bool, id: ClauseId) -> ClauseRef {
        let w0 = literals[0];
        let w1 = literals[1];
        let lbd = if learnt {
            self.compute_lbd(&literals)
        } else {
            0
        };
        let cref = ClauseRef(u32::try_from(self.clauses.len()).expect("too many clauses"));
        self.clauses.push(Clause {
            literals,
            id,
            learnt,
            lbd,
            activity: 0.0,
            deleted: false,
        });
        // Watch the negations of the two watched literals.
        self.watches[(!w0).index()].push(Watch {
            clause: cref,
            blocker: w1,
        });
        self.watches[(!w1).index()].push(Watch {
            clause: cref,
            blocker: w0,
        });
        if learnt {
            self.learnts.push(cref);
        }
        cref
    }

    #[inline]
    fn enqueue(&mut self, l: Lit, reason: Reason) {
        let v = l.var().index();
        self.assigns[v] = Lbool::from_bool(!l.is_negated());
        self.level[v] = self.decision_level();
        self.reason[v] = reason;
        if self.proof.is_some() {
            self.trail_pos[v] = u32::try_from(self.trail.len()).expect("one entry per variable");
        }
        self.trail.push(l);
        self.theory.assert(l);
    }

    /// Boolean constraint propagation. Returns the conflicting clause, if any.
    fn propagate(&mut self) -> Option<ClauseRef> {
        let mut confl = None;
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            // Process clauses watching ¬p (i.e. those whose watched literal ¬p just became false).
            let mut ws = core::mem::take(&mut self.watches[p.index()]);
            let mut i = 0;
            let mut keep = 0;
            'next_watch: while i < ws.len() {
                let w = ws[i];
                i += 1;
                // Shortcut: if the blocker is already satisfied, the clause is fine.
                if self.value(w.blocker) == Lbool::True {
                    ws[keep] = w;
                    keep += 1;
                    continue;
                }
                let cref = w.clause;
                let ci = cref.index();
                let false_lit = !p;
                // Make sure the false literal is at position 1.
                if self.clauses[ci].literals[0] == false_lit {
                    self.clauses[ci].literals.swap(0, 1);
                }
                let first = self.clauses[ci].literals[0];
                // If the other watched literal is true, the clause is satisfied.
                if first != w.blocker && self.value(first) == Lbool::True {
                    ws[keep] = Watch {
                        clause: cref,
                        blocker: first,
                    };
                    keep += 1;
                    continue;
                }
                // Look for a new literal to watch among positions 2..len.
                let len = self.clauses[ci].literals.len();
                for k in 2..len {
                    let lk = self.clauses[ci].literals[k];
                    if self.value(lk) != Lbool::False {
                        // move lk to the watched position 1, relocate the watch
                        self.clauses[ci].literals.swap(1, k);
                        self.watches[(!lk).index()].push(Watch {
                            clause: cref,
                            blocker: first,
                        });
                        continue 'next_watch; // do not keep in p's list
                    }
                }
                // No new watch: clause is unit or conflicting under `first`.
                match self.value(first) {
                    Lbool::False => {
                        // conflict: keep remaining watches and stop.
                        ws[keep] = w;
                        keep += 1;
                        while i < ws.len() {
                            ws[keep] = ws[i];
                            keep += 1;
                            i += 1;
                        }
                        confl = Some(cref);
                        break;
                    }
                    _ => {
                        ws[keep] = w;
                        keep += 1;
                        self.enqueue(first, Reason::Clause(cref));
                    }
                }
            }
            ws.truncate(keep);
            self.watches[p.index()] = ws;
            if confl.is_some() {
                self.qhead = self.trail.len();
                break;
            }
        }
        confl
    }

    #[inline]
    fn bump_var(&mut self, v: Var) {
        self.activity[v.index()] += self.var_inc;
        if self.activity[v.index()] > 1e100 {
            for a in self.activity.iter_mut() {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        self.order.increase(&self.activity, v);
    }

    #[inline]
    fn decay_var(&mut self) {
        self.var_inc /= self.var_decay;
    }

    #[inline]
    fn bump_clause(&mut self, ci: usize) {
        self.clauses[ci].activity += self.cla_inc;
        if self.clauses[ci].activity > 1e20 {
            for &cr in &self.learnts {
                self.clauses[cr.index()].activity *= 1e-20;
            }
            self.cla_inc *= 1e-20;
        }
    }

    #[inline]
    fn decay_clause(&mut self) {
        self.cla_inc /= self.cla_decay;
    }

    fn compute_lbd(&mut self, literals: &[Lit]) -> u32 {
        self.lbd_counter += 1;
        let stamp = self.lbd_counter;
        let mut lbd = 0;
        for &l in literals {
            let lev = usize::try_from(self.level[l.var().index()]).expect("valid level");
            // `lbd_stamp` is indexed by decision level. Grow lazily.
            if lev >= self.lbd_stamp.len() {
                self.lbd_stamp.resize(lev + 1, 0);
            }
            if self.lbd_stamp[lev] != stamp {
                self.lbd_stamp[lev] = stamp;
                lbd += 1;
            }
        }
        lbd
    }

    /// 1-UIP analysis of the conflicting clause `reason_literals` (a clause's literals or a theory
    /// conflict clause with proof id `conflict_id`). Resolves backward over the trail. Reasons are
    /// clause literals or, for theory-propagated literals, `Theory::explain`. Returns the learnt
    /// clause (asserting literal first), the level to backjump to, and, when a proof is logged,
    /// the clause's hints.
    fn analyze(
        &mut self,
        mut reason_literals: Vec<Lit>,
        conflict_id: ClauseId,
    ) -> (Vec<Lit>, u32, Vec<ClauseId>) {
        let proving = self.proof.is_some();
        // (trail position, id) of every clause the derivation uses, besides the conflict.
        let mut used: Vec<(u32, ClauseId)> = Vec::new();
        let mut learnt: Vec<Lit> = vec![Lit::from_code(0)]; // placeholder for the UIP at [0]
        let mut path_count = 0i32;
        let mut p: Option<Lit> = None;
        let mut index = self.trail.len();

        loop {
            for &q in &reason_literals {
                if Some(q) == p {
                    continue; // skip the resolved-on literal
                }
                let v = q.var();
                if proving && self.level[v.index()] == 0 {
                    used.push(self.unit_hint(v));
                    continue;
                }
                if !self.seen[v.index()] && self.level[v.index()] > 0 {
                    self.bump_var(v);
                    self.seen[v.index()] = true;
                    if self.level[v.index()] >= self.decision_level() {
                        path_count += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            // Select the next literal to resolve: the most recent seen literal on the trail.
            loop {
                index -= 1;
                if self.seen[self.trail[index].var().index()] {
                    break;
                }
            }
            let pl = self.trail[index];
            self.seen[pl.var().index()] = false;
            p = Some(pl);
            path_count -= 1;
            if path_count <= 0 {
                learnt[0] = !pl; // the asserting literal (1-UIP)
                break;
            }
            reason_literals = match self.reason[pl.var().index()] {
                Reason::Clause(c) => {
                    if self.clauses[c.index()].learnt {
                        self.bump_clause(c.index());
                    }
                    if proving {
                        used.push((self.trail_pos[pl.var().index()], self.clauses[c.index()].id));
                    }
                    self.clauses[c.index()].literals.clone()
                }
                Reason::Theory => {
                    let literals = self.theory.explain(pl);
                    if proving {
                        let id = self.log_theory(&literals);
                        used.push((self.trail_pos[pl.var().index()], id));
                    }
                    literals
                }
                Reason::Decision => unreachable!("UIP reached a decision with path_count > 0"),
            };
        }

        // Minimize (MiniSat's recursive scheme): drop a literal whose negation is implied, via
        // clause reasons only, by the clause's other literals. Theory-propagated literals count
        // as non-removable, so no `explain` call is spent on minimization.
        let mut marked: Vec<Var> = learnt.iter().map(|l| l.var()).collect();
        let mut j = 1;
        for i in 1..learnt.len() {
            let q = learnt[i];
            if !self.lit_redundant(q.var(), &mut marked, &mut used) {
                learnt[j] = q;
                j += 1;
            }
        }
        learnt.truncate(j);

        // Backjump to the second-highest level in the clause, whose literal goes to position 1.
        let mut backtrack_level = 0u32;
        if learnt.len() > 1 {
            let mut max_i = 1;
            for i in 2..learnt.len() {
                if self.level[learnt[i].var().index()] > self.level[learnt[max_i].var().index()] {
                    max_i = i;
                }
            }
            learnt.swap(1, max_i);
            backtrack_level = self.level[learnt[1].var().index()];
        }
        for v in marked {
            self.seen[v.index()] = false;
        }
        let mut hints = Vec::new();
        if proving {
            // Reverse unit propagation order: level-0 units and reasons by trail position, then
            // the conflict.
            used.sort_unstable();
            used.dedup_by_key(|u| u.1);
            hints = used.into_iter().map(|(_, id)| id).collect();
            hints.push(conflict_id);
        }
        (learnt, backtrack_level, hints)
    }

    /// Whether variable `v` (false in the learnt clause) is implied by `seen` variables through
    /// clause reasons. Variables proven redundant stay marked `seen` (a cache) and are added to
    /// `marked` for the final cleanup. A failed search unmarks what it marked. On success, the
    /// reasons it used (and the units of their level-0 literals) are added to `used`.
    fn lit_redundant(
        &mut self,
        v: Var,
        marked: &mut Vec<Var>,
        used: &mut Vec<(u32, ClauseId)>,
    ) -> bool {
        if !matches!(self.reason[v.index()], Reason::Clause(_)) {
            return false;
        }
        let proving = self.proof.is_some();
        let top = marked.len();
        let used_top = used.len();
        let mut stack = vec![v];
        while let Some(x) = stack.pop() {
            let Reason::Clause(c) = self.reason[x.index()] else {
                unreachable!("only clause-reason variables are pushed")
            };
            let ci = c.index();
            if proving {
                used.push((self.trail_pos[x.index()], self.clauses[ci].id));
            }
            for k in 0..self.clauses[ci].literals.len() {
                let u = self.clauses[ci].literals[k].var();
                if proving && u != x && self.level[u.index()] == 0 {
                    used.push(self.unit_hint(u));
                    continue;
                }
                if u == x || self.seen[u.index()] || self.level[u.index()] == 0 {
                    continue;
                }
                if matches!(self.reason[u.index()], Reason::Clause(_)) {
                    self.seen[u.index()] = true;
                    marked.push(u);
                    stack.push(u);
                } else {
                    for w in marked.drain(top..) {
                        self.seen[w.index()] = false;
                    }
                    used.truncate(used_top);
                    return false;
                }
            }
        }
        true
    }

    fn backtrack(&mut self, level: u32) {
        if self.decision_level() <= level {
            return;
        }
        let level = usize::try_from(level).expect("valid decision level");
        let levels = self.trail_lim.len() - level;
        let lim = self.trail_lim[level];
        for i in (lim..self.trail.len()).rev() {
            let l = self.trail[i];
            let v = l.var();
            self.polarity[v.index()] = !l.is_negated(); // save phase
            self.assigns[v.index()] = Lbool::Undef;
            self.order.insert(&self.activity, v);
        }
        self.trail.truncate(lim);
        self.trail_lim.truncate(level);
        self.qhead = self.trail.len();
        self.theory.pop(levels);
    }

    fn pick_branch(&mut self) -> Option<Lit> {
        while let Some(v) = self.order.pop_max(&self.activity) {
            if self.assigns[v.index()] == Lbool::Undef {
                // Restore the last assignment, initially false. A negative
                // literal makes the underlying variable false.
                let neg = !self.polarity[v.index()];
                return Some(Lit::new(v, neg));
            }
        }
        None
    }

    fn new_decision_level(&mut self) {
        self.trail_lim.push(self.trail.len());
        self.theory.push();
    }

    /// Delete the worse half of the learnt clauses (high LBD first, then low activity), keeping
    /// glue clauses (LBD ≤ 2) and current reasons.
    fn reduce_db(&mut self) {
        let mut ls: Vec<ClauseRef> = self
            .learnts
            .iter()
            .copied()
            .filter(|c| !self.clauses[c.index()].deleted)
            .collect();
        ls.sort_by(|&a, &b| {
            let ca = &self.clauses[a.index()];
            let cb = &self.clauses[b.index()];
            cb.lbd
                .cmp(&ca.lbd)
                .then(ca.activity.partial_cmp(&cb.activity).unwrap())
        });
        let half = ls.len() / 2;
        for &cr in ls.iter().take(half) {
            if self.clauses[cr.index()].lbd > 2 && !self.is_reason(cr) {
                self.detach_clause(cr);
            }
        }
        self.learnts.retain(|c| !self.clauses[c.index()].deleted);
    }

    /// Whether `cref` is the reason of its first literal (the only literal a clause can imply).
    fn is_reason(&self, cref: ClauseRef) -> bool {
        let ci = cref.index();
        let l0 = self.clauses[ci].literals[0];
        self.value(l0) == Lbool::True && self.reason[l0.var().index()] == Reason::Clause(cref)
    }

    fn detach_clause(&mut self, cref: ClauseRef) {
        let ci = cref.index();
        let w0 = self.clauses[ci].literals[0];
        let w1 = self.clauses[ci].literals[1];
        self.watches[(!w0).index()].retain(|w| w.clause != cref);
        self.watches[(!w1).index()].retain(|w| w.clause != cref);
        self.clauses[ci].deleted = true;
        self.clauses[ci].literals.clear();
        let id = self.clauses[ci].id;
        self.log(Step::Delete { id });
    }

    /// Log the learnt clause, backjump to `bt` and assert its UIP.
    fn learn(&mut self, learnt: Vec<Lit>, bt: u32, hints: Vec<ClauseId>) {
        let id = self.fresh_id();
        if self.proof.is_some() {
            self.log(Step::Derived {
                id,
                literals: learnt.clone(),
                hints,
            });
        }
        self.backtrack(bt);
        if learnt.len() == 1 {
            self.enqueue_root(learnt[0], id);
        } else {
            let asserting = learnt[0];
            let cref = self.attach_clause(learnt, true, id);
            self.bump_clause(cref.index());
            self.enqueue(asserting, Reason::Clause(cref));
        }
    }

    /// BCP and theory propagation to a joint fixpoint. Returns a conflict, if any.
    fn propagate_all(&mut self) -> Option<Conflict> {
        loop {
            if let Some(confl) = self.propagate() {
                let ci = confl.index();
                if self.clauses[ci].learnt {
                    self.bump_clause(ci);
                }
                return Some((self.clauses[ci].literals.clone(), self.clauses[ci].id));
            }
            let mut progressed = false;
            for lit in self.theory.propagate() {
                match self.value(lit) {
                    Lbool::True => {}
                    Lbool::Undef => {
                        self.enqueue(lit, Reason::Theory);
                        progressed = true;
                    }
                    Lbool::False => {
                        let literals = self.theory.explain(lit);
                        let id = self.log_theory(&literals);
                        return Some((literals, id));
                    }
                }
            }
            if !progressed {
                return None;
            }
        }
    }

    /// Learn from a conflict and backjump. Returns `false` if the conflict is at level 0.
    fn resolve_conflict(&mut self, (literals, id): Conflict) -> bool {
        // A theory may report an older conflict after a later decision.
        // Resolve at the last level that the conflict actually mentions.
        // The empty conflict already holds at the root.
        let latest = literals
            .iter()
            .map(|l| self.level[l.var().index()])
            .max()
            .unwrap_or(0);
        self.backtrack(latest);
        if self.decision_level() == 0 {
            self.log_refutation(&literals, id);
            self.ok = false;
            return false;
        }
        let (learnt, bt, hints) = self.analyze(literals, id);
        self.learn(learnt, bt, hints);
        self.decay_var();
        self.decay_clause();
        true
    }

    /// Solve the current formula: the DPLL(T) loop. Propagation runs to a fixpoint, then the
    /// theory is checked and its lemmas are added, then a decision is made. With `NoTheory` this
    /// is plain CDCL.
    pub fn solve(&mut self) -> SolveResult {
        self.search(None)
    }

    /// Make at most `decisions` new guesses in this call. At zero, unit
    /// propagation can still produce a model or a contradiction. A later
    /// call can reuse learned clauses after [`SolveResult::Interrupted`].
    /// This allowance does not bound propagation, theory work, time, or memory.
    pub fn solve_with_budget(&mut self, decisions: u64) -> SolveResult {
        self.search(Some(decisions))
    }

    fn search(&mut self, mut remaining: Option<u64>) -> SolveResult {
        self.started = true;
        if !self.ok {
            return SolveResult::Unsat;
        }
        let mut restart_no: u64 = 0;
        let mut conflicts_since_restart: u64 = 0;
        let mut max_conflicts = luby(restart_no).saturating_mul(100);
        let mut learnt_limit = (self.clauses.len() as f64 * 1.3).max(1000.0);

        loop {
            if self.stop_requested() {
                self.backtrack(0);
                return SolveResult::Interrupted;
            }
            let mut conflict = self.propagate_all();
            if conflict.is_none() {
                let complete = self.trail.len() == self.num_vars;
                if let Err(literals) = self.theory.check(complete) {
                    let id = self.log_theory(&literals);
                    conflict = Some((literals, id));
                } else {
                    // Lemmas (e.g. branch-and-bound splits) extend the search instead of ending it.
                    let lemmas = self.theory.lemmas();
                    if !lemmas.is_empty() {
                        // Each lemma is valid independently of the current
                        // guesses. Install the whole batch at the root, where
                        // the only reason to stop early is outright conflict.
                        self.backtrack_to_root();
                        for lemma in lemmas {
                            let id = self.log_theory(&lemma);
                            if !self.add_root_clause(&lemma, id) {
                                return SolveResult::Unsat;
                            }
                        }
                        continue;
                    }
                }
            }
            if let Some(c) = conflict {
                conflicts_since_restart += 1;
                if !self.resolve_conflict(c) {
                    return SolveResult::Unsat;
                }
                continue;
            }

            if conflicts_since_restart >= max_conflicts {
                self.backtrack(0);
                restart_no += 1;
                conflicts_since_restart = 0;
                max_conflicts = luby(restart_no).saturating_mul(100);
                // Propagate, check and poll lemmas at level 0 before deciding (a theory may add
                // lemmas over new atoms only there).
                continue;
            }
            if self.learnts.len() as f64 >= learnt_limit {
                self.reduce_db();
                learnt_limit *= 1.1;
            }

            // Test the allowance before removing a candidate from the heap.
            // An unassigned variable lost at this point would disappear
            // from the search on the next call.
            if remaining == Some(0) && self.trail.len() < self.num_vars {
                self.backtrack_to_root();
                return SolveResult::Interrupted;
            }
            match self.pick_branch() {
                None => {
                    let model = (0..self.num_vars)
                        .map(|v| self.assigns[v] == Lbool::True)
                        .collect();
                    return SolveResult::Sat(model);
                }
                Some(dec) => {
                    if let Some(left) = &mut remaining {
                        *left -= 1;
                    }
                    self.new_decision_level();
                    self.enqueue(dec, Reason::Decision);
                }
            }
        }
    }
}

/// Proof hints for reverse unit propagation: the units in trail order, then `last`.
fn rup_hints(mut units: Vec<(u32, ClauseId)>, last: ClauseId) -> Vec<ClauseId> {
    units.sort_unstable();
    let mut hints: Vec<ClauseId> = units.into_iter().map(|(_, id)| id).collect();
    hints.push(last);
    hints
}

/// Restart multipliers 1, 1, 2, 1, 1, 2, 4, ... from Luby, Sinclair,
/// and Zuckerman, *Optimal Speedup of Las Vegas Algorithms*, section 3.
/// Each block contains two copies of the previous block followed by a
/// doubled final value. Its length therefore grows from n to 2n + 1.
fn luby(mut x: u64) -> u64 {
    let mut size = 1u64;
    let mut seq = 0u32;
    while size <= x {
        seq += 1;
        size = 2 * size + 1;
    }
    // A nonterminal index lies in one of the two identical copies.
    // Reduce modulo the old length until we hit a terminal power of two.
    while size - 1 != x {
        size = (size - 1) >> 1;
        seq -= 1;
        x %= size;
    }
    1u64 << seq
}

#[cfg(test)]
mod tests {
    #[test]
    fn restart_blocks() {
        let block = [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8];
        for (index, multiplier) in block.into_iter().enumerate() {
            assert_eq!(super::luby(u64::try_from(index).unwrap()), multiplier);
        }
    }
}
