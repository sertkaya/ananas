//! The search every problem shares: conflict-driven clause learning on top
//! of the closure's propagation.
//!
//! A `Solver` looks for an extension, under its semantics, that contains a
//! given set of assumed arguments. It decides one argument at a time, lets
//! the closure propagate, and on a conflict learns a clause, jumps back to
//! the level where that clause becomes unit, and asserts it. The learned
//! clauses hold for every extension containing the assumptions, so a solver
//! can be asked again with a larger set of assumptions and keep them.
//! Clauses can also be given, ones every extension sought must satisfy,
//! such as ``some argument outside this set is in'' when looking for a
//! larger extension; they too hold for every later call.

use std::collections::HashSet;
use std::time::Instant;
use crate::af::AF;
use crate::algorithms::activity::Activity;
use crate::algorithms::clauses::ClauseWork;
use crate::algorithms::closure::{assign_literal, backtrack_to_level, propagate_counting, pseudo_complete};
use crate::algorithms::learning::Analyzer;
use crate::algorithms::closure::Conflict;
use crate::algorithms::lit::{Lit, Reason, Semantics, Value};
use crate::algorithms::node::Node;
use crate::algorithms::scc::topological_components;
use crate::algorithms::stats::Stats;

/// The order a stable search makes its decisions in. Complete semantics
/// always uses the activity order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// Most active first
    Activity,
    /// By strongly connected component in topological order, sources first
    /// (with assumptions, their cone first), most active first within one
    Topological,
}

/// What a search with a conflict budget came to
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    /// An extension containing the assumptions
    Extension(HashSet<usize>),
    /// Proof that there is none
    NoExtension,
    /// The budget ran out first; the search can be resumed
    Unknown,
}

/// A conflict-driven search for extensions of one framework under one
/// semantics
pub struct Solver<'a> {
    af: &'a AF,
    node: Node,
    analyzer: Analyzer,
    activity: Activity,
    // Scratch space for `decide`: the undecided arguments it popped
    popped: Vec<usize>,
    // Under stable semantics, each argument's strongly connected
    // component, numbered in topological order, and the arguments ordered
    // as the activity heap orders inactive ones once no target is left:
    // by group, then most attackers, then id
    components: Vec<usize>,
    stable_order: Vec<usize>,
    // Each argument's saved phase: the value it last had before
    // backtracking undecided it, Undecided if it never had one
    phase: Vec<Value>,
    save_phases: bool,
    stats: Stats,
    verbose: bool,
    // Whether the arguments nothing attacks have been put in yet. They
    // belong to every extension, and go in with the first call's
    // assumptions at level 0.
    started: bool,
    // A search that ran out of budget: its assumptions, and the result of
    // the propagation it stopped after, which a call with the same
    // assumptions takes up again
    suspended: Option<(Vec<usize>, Result<(), Conflict>)>,
    // The number of conflicts at which the clause database is next reduced
    next_reduction: usize,
    // The number of conflicts at which the search next restarts, how many
    // restarts there have been, which sets the next interval, and the unit
    // the Luby sequence is scaled by
    next_restart: usize,
    restarts: usize,
    restart_unit: usize,
    // A fingerprint of the decisions made so far, in order: searches with
    // equal traces have, but for a vanishing chance, made the same
    // decisions, and being deterministic are in the same state
    trace: u64,
    // The decisions themselves, for the tests to check the trace against
    #[cfg(test)]
    decisions: Vec<Lit>,
    // The clauses given by `add_clause` that are not yet satisfied at level
    // 0, each with the position of the literal that satisfied it when last
    // looked at: under complete semantics the search must make them true
    // itself (see `decide`)
    required: Vec<(Vec<Lit>, usize)>,
    // Whether a given clause has been falsified at level 0, leaving no
    // extension
    refuted: bool,
}

// FNV-1a over 64 bits: the trace's start and multiplier
const TRACE_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const TRACE_PRIME: u64 = 0x0000_0100_0000_01b3;

// The search restarts after RESTART_UNIT times the Luby sequence's next
// term conflicts: short runs mostly, with ever longer ones in between, so
// that the learned clauses and activities steer fresh descents without
// the search ever being cut off for good.
const RESTART_UNIT: usize = 100;

/// The `i`th term (from 1) of the Luby sequence 1, 1, 2, 1, 1, 2, 4, 1, 1,
/// 2, 1, 1, 2, 4, 8, ...: each block is the sequence so far followed by the
/// next power of two
fn luby(i: usize) -> usize {
    let mut x = i - 1;
    // The smallest complete block (of size 2^(seq+1) - 1) containing x
    let (mut size, mut seq) = (1, 0);
    while size < x + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    // Descend into the half of the block x falls in, until x is its last
    // term, the power of two
    while size - 1 != x {
        size = (size - 1) >> 1;
        seq -= 1;
        x %= size;
    }
    1 << seq
}

/// The arguments by number of attackers, fewest first or, if `most_first`,
/// most first, and by id among equals: a counting sort, as frameworks can
/// have millions of arguments
fn by_attacker_count(af: &AF, most_first: bool) -> Vec<usize> {
    let n = af.argument_count();
    let max = (0..n).map(|a| af.attacker_count(a)).max().unwrap_or(0);
    // The start of each count's block, in the order the blocks go
    let mut start = vec![0; max + 2];
    for a in 0..n {
        let count = af.attacker_count(a);
        start[if most_first { max - count } else { count } + 1] += 1;
    }
    for i in 1..start.len() {
        start[i] += start[i - 1];
    }
    let mut order = vec![0; n];
    for a in 0..n {
        let count = af.attacker_count(a);
        let block = if most_first { max - count } else { count };
        order[start[block]] = a;
        start[block] += 1;
    }
    order
}

/// The arguments of `order` ordered by `group`, in their order in `order`
/// within a group: a counting sort
fn by_group(order: &[usize], group: &[usize]) -> Vec<usize> {
    let count = group.iter().max().map_or(0, |&g| g + 1);
    let mut start = vec![0; count + 1];
    for &a in order {
        start[group[a] + 1] += 1;
    }
    for i in 1..start.len() {
        start[i] += start[i - 1];
    }
    let mut sorted = vec![0; order.len()];
    for &a in order {
        sorted[start[group[a]]] = a;
        start[group[a]] += 1;
    }
    sorted
}

/// Whether `lit`, an `In` or `Out` literal, is true or false in `node`, or
/// `None` while its argument is undecided
fn lit_value(node: &Node, lit: Lit) -> Option<bool> {
    match (lit, node.value(lit.arg())) {
        (_, Value::Undecided) => None,
        (Lit::In(_), value) => Some(value == Value::In),
        (Lit::Out(_), value) => Some(value == Value::Out),
        (Lit::Def(_), _) => unreachable!("clauses have no Def literals"),
    }
}

// How many arguments as active as the best candidate `decide` pops before
// it turns to scanning the targets' attackers instead
const TIES_POPPED: usize = 16;

// Learned clauses are reduced for the first time after this many
// conflicts, and then after this many more plus REDUCTION_GROWTH per
// reduction so far, so that the database is allowed to grow slowly.
const FIRST_REDUCTION: usize = 2000;
const REDUCTION_GROWTH: usize = 300;
// A clause spanning no more decision levels than this is kept for good: it
// ties few blocks of assignments together, so it keeps becoming unit.
const GLUE_LBD: usize = 2;

impl<'a> Solver<'a> {
    /// A solver for `af` under `semantics`, in the topological order under
    /// stable semantics. If `verbose`, it prints its progress to stderr
    /// every thousand conflicts.
    pub fn new(af: &'a AF, semantics: Semantics, verbose: bool) -> Solver<'a> {
        Solver::with_order(af, semantics, verbose, Order::Topological)
    }

    /// A solver for `af` under `semantics`, deciding in `order` under
    /// stable semantics; see `decide`
    pub fn with_order(af: &'a AF, semantics: Semantics, verbose: bool, order: Order) -> Solver<'a> {
        // Equally active arguments come out of the heap as `decide`
        // prefers attackers of a target: fewest attackers first
        let mut activity = Activity::new(by_attacker_count(af, false));
        let (components, stable_order) = match (semantics, order) {
            (Semantics::Complete, _) => (Vec::new(), Vec::new()),
            (Semantics::Stable, Order::Activity) => (Vec::new(), by_attacker_count(af, true)),
            (Semantics::Stable, Order::Topological) => {
                let components = topological_components(af);
                activity.set_groups(components.clone());
                let order = by_group(&by_attacker_count(af, true), &components);
                (components, order)
            }
        };
        Solver {
            af,
            node: Node::new(af, semantics),
            analyzer: Analyzer::new(af.argument_count()),
            activity,
            popped: Vec::new(),
            components,
            stable_order,
            phase: vec![Value::Undecided; af.argument_count()],
            save_phases: true,
            stats: Stats::default(),
            verbose,
            started: false,
            suspended: None,
            next_reduction: FIRST_REDUCTION,
            next_restart: RESTART_UNIT * luby(1),
            restarts: 0,
            restart_unit: RESTART_UNIT,
            trace: TRACE_BASIS,
            #[cfg(test)]
            decisions: Vec::new(),
            required: Vec::new(),
            refuted: false,
        }
    }

    /// Require every extension sought, in this call and all later ones, to
    /// satisfy the clause `literals`, a disjunction of `In` and `Out`
    /// literals. The clause is added at level 0: literals false there are
    /// dropped, as they stay false, and a clause true there is not needed.
    /// It is stored with the learned clauses, so that it propagates and
    /// takes part in conflict analysis like them, but is never deleted.
    pub fn add_clause(&mut self, literals: &[Lit]) {
        self.suspended = None;
        self.backtrack(0);
        if self.refuted {
            return;
        }
        let mut open = Vec::new();
        for &lit in literals {
            match lit_value(&self.node, lit) {
                Some(true) => return,
                Some(false) => {}
                None if open.contains(&lit) => {}
                None => open.push(lit),
            }
        }
        match open.len() {
            0 => self.refuted = true,
            1 => {
                // A unit: asserted at level 0 for good, like a learned one
                let idx = self.node.clauses_mut().add_clause(open.clone(), 0);
                let result = assign_literal(open[0], Reason::Clause(idx), &mut self.node)
                    .and_then(|()| self.propagate());
                if result.is_err() {
                    self.refuted = true;
                }
            }
            _ => {
                // LBD 0: a glue clause, which reduction keeps
                self.node.clauses_mut().add_clause(open.clone(), 0);
                self.required.push((open, 0));
            }
        }
        self.stats.clauses = self.node.clauses().live_count();
    }

    /// Delete the less promising half of the learned clauses: the ones
    /// spanning the most decision levels, oldest first among equals. Kept
    /// regardless are glue clauses, and the clauses that are the reason
    /// for an assignment on the trail, which analysis may still need.
    fn reduce_clauses(&mut self) {
        let db = self.node.clauses();
        let mut locked = Vec::new();
        for &lit in self.node.trail() {
            if let Lit::In(a) | Lit::Out(a) = lit
                && let Reason::Clause(r) = self.node.reason(a)
            {
                locked.push(r);
            }
        }
        locked.sort_unstable();
        let mut removable: Vec<(usize, usize)> = db.refs()
            .filter(|&r| locked.binary_search(&r).is_err() && db.lbd(r) > GLUE_LBD && db.len(r) >= 2)
            .map(|r| (db.lbd(r), r))
            .collect();
        // Worst first: highest LBD, and among equals the oldest, which
        // starts first
        removable.sort_unstable_by_key(|&(lbd, r)| (std::cmp::Reverse(lbd), r));
        removable.truncate(removable.len() / 2);
        let mut doomed: Vec<usize> = removable.iter().map(|&(_, r)| r).collect();
        doomed.sort_unstable();
        let deleted = self.node.reduce_clauses(|r| doomed.binary_search(&r).is_ok());
        self.stats.reductions += 1;
        self.stats.deleted += deleted;
        self.stats.clauses = self.node.clauses().live_count();
    }

    /// Under the topological order, the share of the arguments in the
    /// largest strongly connected component; 1 otherwise, as then there is
    /// only one group
    pub fn largest_component_share(&self) -> f64 {
        let n = self.components.len();
        if n == 0 {
            return 1.0;
        }
        let mut size = vec![0usize; self.components.iter().max().map_or(0, |&c| c + 1)];
        for &c in &self.components {
            size[c] += 1;
        }
        size.into_iter().max().unwrap_or(0) as f64 / n as f64
    }

    /// The diagnostics gathered so far
    pub fn stats(&self) -> &Stats {
        &self.stats
    }

    /// A fingerprint of the decisions made so far, equal for searches
    /// that made the same ones
    pub fn trace(&self) -> u64 {
        self.trace
    }

    /// The decisions made so far
    #[cfg(test)]
    pub fn decisions(&self) -> &[Lit] {
        &self.decisions
    }

    /// Reduce the clause database for the first time after `conflicts`
    /// conflicts instead of the default, to exercise reductions on small
    /// frameworks
    #[cfg(test)]
    pub fn set_first_reduction(&mut self, conflicts: usize) {
        self.next_reduction = conflicts;
    }

    /// Restart after every `unit` times the Luby sequence conflicts
    /// instead of the default unit, to exercise restarts on small
    /// frameworks
    #[cfg(test)]
    pub fn set_restart_unit(&mut self, unit: usize) {
        self.restart_unit = unit;
        self.next_restart = unit * luby(1);
    }

    /// Look at every clause a falsified watch names, true blocker or not:
    /// the search before blocking literals, as a reference for testing them
    #[cfg(test)]
    pub fn set_blocking(&mut self, on: bool) {
        self.node.clauses_mut().set_blocking(on);
    }

    /// Decide every argument in once no target is left, instead of by its
    /// saved phase, as a reference for testing phase saving
    #[cfg(test)]
    pub fn set_phase_saving(&mut self, on: bool) {
        self.save_phases = on;
    }

    /// Find an extension that contains `assumptions` -- and everything
    /// assumed in earlier calls, since the clauses learned since then are
    /// only known to hold for extensions containing those. Returns `None`
    /// if there is no such extension.
    pub fn solve(&mut self, assumptions: &[usize]) -> Option<HashSet<usize>> {
        match self.solve_limited(assumptions, usize::MAX) {
            Outcome::Extension(extension) => Some(extension),
            Outcome::NoExtension => None,
            Outcome::Unknown => unreachable!("an unlimited search does not run out"),
        }
    }

    /// As `solve`, but stop at the first conflict after `budget` more units
    /// of propagation work (see `Stats::work`): a measure of search time
    /// that, unlike time, makes the same run every time, and unlike
    /// conflicts, weighs alike searches whose conflicts cost differently.
    /// The search is suspended where it stopped, after dealing with that
    /// conflict: called again with the same assumptions it continues from
    /// there, making exactly the decisions it would have made without the
    /// budget. (Resuming with a restart instead changed the search enough
    /// to double the work crusti_200_0.1_127_15 DC-ST needed.) Called with
    /// other assumptions, it starts again from level 0, keeping its learned
    /// clauses, activities and phases.
    pub fn solve_limited(&mut self, assumptions: &[usize], budget: usize) -> Outcome {
        let af = self.af;
        if self.refuted {
            return Outcome::NoExtension;
        }
        let started_at = Instant::now();
        let stop_at = self.stats.work.saturating_add(budget);
        let mut result = match self.suspended.take() {
            Some((suspended_on, result)) if suspended_on == assumptions => result,
            _ => {
                self.backtrack(0);
                let mut seeds = assumptions.to_vec();
                if !self.started {
                    self.started = true;
                    seeds.extend((0..af.argument_count()).filter(|&a| af.attacker_count(a) == 0));
                    if !self.components.is_empty() && !assumptions.is_empty() {
                        self.cone_first(assumptions);
                    }
                }
                self.stats.propagations += 1;
                pseudo_complete(seeds, &mut self.node, af)
            }
        };

        loop {
            match result {
                Err(conflict) => {
                    let started = Instant::now();
                    let learned = self.analyzer.analyze(conflict, &self.node, af, &mut self.activity)
                        .expect("decisions are only made on undecided arguments");
                    self.activity.decay();
                    self.stats.analysing += started.elapsed();
                    self.stats.record_learned(&learned, self.node.decision_level());
                    if self.verbose && self.stats.conflicts.is_multiple_of(1000) {
                        eprintln!(
                            "[progress] t={:.1}s {} level={}",
                            started_at.elapsed().as_secs_f64(),
                            self.stats,
                            self.node.decision_level()
                        );
                    }
                    if learned.literals.is_empty() {
                        // Contradictory at level 0: the assumptions
                        // themselves rule out every extension.
                        return Outcome::NoExtension;
                    }
                    // Back to where the clause has exactly one literal not
                    // yet false, and make that one true. A unit clause has
                    // no watches, and its literal, asserted at level 0, is
                    // never undone. Now and then the search restarts
                    // instead, back to level 0 for a fresh descent under
                    // the activities and clauses learned since. The clause
                    // is then only stored: its other literals are no longer
                    // false, so it justifies nothing yet, and its watches
                    // will catch it when it becomes unit again.
                    let started = Instant::now();
                    let restart = self.stats.conflicts >= self.next_restart
                        && learned.assertion_level > 0;
                    if restart {
                        self.restarts += 1;
                        self.stats.restarts = self.restarts;
                        self.next_restart = self.stats.conflicts + self.restart_unit * luby(self.restarts + 1);
                    }
                    let level = if restart { 0 } else { learned.assertion_level };
                    self.backtrack(level);
                    self.stats.backtracking += started.elapsed();
                    let first = learned.literals[0];
                    let idx = self.node.clauses_mut().add_clause(learned.literals, learned.lbd);
                    self.stats.clauses = self.node.clauses().live_count();
                    result = if restart {
                        Ok(())
                    } else {
                        assign_literal(first, Reason::Clause(idx), &mut self.node)
                            .and_then(|()| self.propagate())
                    };
                    if self.stats.work >= stop_at {
                        self.suspended = Some((assumptions.to_vec(), result));
                        return Outcome::Unknown;
                    }
                }
                Ok(()) => {
                    #[cfg(test)]
                    self.node.check_clauses();
                    #[cfg(test)]
                    self.node.check_targets();
                    if self.stats.conflicts >= self.next_reduction {
                        self.reduce_clauses();
                        #[cfg(test)]
                        self.node.check_clauses();
                        self.next_reduction = self.stats.conflicts
                            + FIRST_REDUCTION
                            + REDUCTION_GROWTH * self.stats.reductions;
                    }
                    let started = Instant::now();
                    let decision = self.decide();
                    self.stats.deciding += started.elapsed();
                    let Some(lit) = decision else {
                        return Outcome::Extension(self.node.arguments());
                    };
                    self.stats.decisions += 1;
                    let code = match lit {
                        Lit::In(a) => 2 * a as u64,
                        Lit::Out(a) => {
                            self.stats.out_decisions += 1;
                            2 * a as u64 + 1
                        }
                        Lit::Def(_) => unreachable!("decisions are on In and Out only"),
                    };
                    self.trace = (self.trace ^ code).wrapping_mul(TRACE_PRIME);
                    #[cfg(test)]
                    self.decisions.push(lit);
                    self.node.new_level();
                    result = assign_literal(lit, Reason::Decision, &mut self.node)
                        .and_then(|()| self.propagate());
                }
            }
        }
    }

    /// Propagate what is queued on the trail, timing it and counting what
    /// the learned clauses cost
    fn propagate(&mut self) -> Result<(), Conflict> {
        self.stats.propagations += 1;
        let started = Instant::now();
        let mut work = ClauseWork::default();
        let result = propagate_counting(&mut self.node, self.af, &mut work);
        self.stats.propagating += started.elapsed();
        self.stats.clause_visits += work.visits;
        self.stats.clause_blocked += work.blocked;
        self.stats.clause_literals_scanned += work.literals_scanned;
        self.stats.work += work.attacks_walked + work.visits + work.literals_scanned;
        result
    }

    /// Under stable semantics in the topological order, decide the cone of
    /// `args` first, as for assumptions (see `decide`): for a query that is
    /// not an assumption, such as an argument to be kept out by a clause
    pub fn focus(&mut self, args: &[usize]) {
        if !self.components.is_empty() {
            self.cone_first(args);
        }
    }

    /// Under stable semantics, regroup the arguments so that the cone of
    /// `assumptions` -- they and every argument with an attack path to
    /// them -- comes first, in topological order, and then the rest, in
    /// topological order
    fn cone_first(&mut self, assumptions: &[usize]) {
        let af = self.af;
        let mut in_cone = vec![false; af.argument_count()];
        let mut stack = Vec::new();
        for &a in assumptions {
            if !in_cone[a] {
                in_cone[a] = true;
                stack.push(a);
            }
        }
        while let Some(v) = stack.pop() {
            for &u in af.attackers(v) {
                if !in_cone[u] {
                    in_cone[u] = true;
                    stack.push(u);
                }
            }
        }
        let count = self.components.iter().max().map_or(0, |&c| c + 1);
        let groups: Vec<usize> = (0..af.argument_count())
            .map(|a| self.components[a] + if in_cone[a] { 0 } else { count })
            .collect();
        self.stable_order = by_group(&by_attacker_count(af, true), &groups);
        self.activity.set_groups(groups);
    }

    /// The next decision, or `None` if the assignment already is an
    /// extension.
    ///
    /// The targets are the arguments that must be defeated but are not yet
    /// attacked by the set: under complete semantics the undefeated
    /// attackers of members, under stable semantics also every argument
    /// that is out. While there are targets, the decision puts a usable
    /// attacker of one of them in, a defender of the set against that
    /// target; see `choose_defender`.
    ///
    /// Under stable semantics in the topological order (`Order`), the
    /// decisions go through the strongly connected components in
    /// topological order, sources first, activity choosing only within a
    /// component. An extension restricted to a
    /// source component is a stable extension of it, and fixes what the
    /// components below have to work with, so the search settles each
    /// component before its descendants, and a conflict below jumps back
    /// into an ancestor only when the ancestor's choice is at fault. With
    /// a query, its cone -- the components with an attack path to it --
    /// comes first: changing an ancestor of the query then does not undo
    /// work on unrelated parts of the framework. (crusti_350_0.5_255_*:
    /// all eight DC-ST and SE-ST queries, timeouts at 1200s before, now in
    /// 54-143s. But crusti_200_0.1_127_15, DC-ST and SE-ST, both NO, went
    /// from 211s and 292s to timeouts at 600s: refuting a local
    /// contradiction wants activity to home in on it, which is why the
    /// stable problems run both orders as a portfolio; see `stable.rs`.
    /// Complete semantics, where activity already follows the query, keeps
    /// the activity order: the topological one made DC-CO several times
    /// slower.)
    ///
    /// Under stable semantics, once no target is left, an argument that is
    /// still undecided has to be either in or attacked. The choice is the
    /// most active one, and among equals the one with the most attackers:
    /// the one most likely to fail in, so that what it fails on is learned
    /// early. (Measured on the ICCMA'25 stable samples; fewest attackers
    /// first was worse.) It gets its saved phase, the value it had before
    /// the search last backtracked over it, and is put in if it never had
    /// one: a restart or backjump then rebuilds the part of the extension
    /// that did not take part in the conflict, as SAT solvers' phase saving
    /// does. (On SE-ST st_542, 562s without phases, 60s with. Saving the
    /// phases for the decisions on attackers of targets too was much worse:
    /// most decisions turned out.)
    ///
    /// Under complete semantics, once no target is left, the set is a
    /// complete extension, and the search would stop there, unless a given
    /// clause is not yet satisfied: then one of its undecided literals is
    /// decided, the most active (see `unsatisfied_required`). Under stable
    /// semantics every argument gets decided, and propagation sees to the
    /// given clauses.
    fn decide(&mut self) -> Option<Lit> {
        if self.node.targets().is_empty() {
            return match self.node.semantics() {
                Semantics::Complete => self.unsatisfied_required(),
                Semantics::Stable => self.most_active_undecided().map(|a| match self.phase[a] {
                    Value::Out if self.save_phases => Lit::Out(a),
                    _ => Lit::In(a),
                }),
            };
        }
        Some(Lit::In(self.choose_defender()))
    }

    /// The argument to put in: a usable attacker of some target, which
    /// defends the set against it. The most active one, so that the search
    /// stays with the arguments its recent conflicts were about and the
    /// clauses it learns tie few decision levels together. Among equally
    /// active candidates -- all of them, until the first conflict -- the
    /// structural choice decides: the most constrained target, the one with
    /// the fewest usable attackers, and of those the one with the fewest
    /// attackers of its own, hence the least likely to need defending in
    /// turn. Ties go to the smaller id, so that the search does not depend
    /// on how the framework is stored.
    ///
    /// The heap hands out arguments most active first, so the search pops
    /// until it finds one that attacks a target, and goes on through the
    /// arguments just as active, each looked at by a scan of its victims.
    /// The heap orders equals as this choice prefers them, fewest attackers
    /// first, so an attacker of a target with only two usable attackers,
    /// the fewest there can be, ends the search at once. When the equally active
    /// arguments are many -- typically those never involved in a conflict
    /// -- the targets' attackers are scanned instead. Arguments popped
    /// while undecided go back in, the decided ones return to the heap
    /// when backtracking undecides them.
    fn choose_defender(&mut self) -> usize {
        let node = &self.node;
        let af = self.af;
        // (usable attackers of its most constrained target, attackers, id)
        // of the best candidate so far, the lowest being best, and its
        // activity
        let mut best: Option<(usize, usize, usize)> = None;
        let mut best_activity = 0.0;
        let mut best_group = 0;
        let mut ties = 0;
        let mut ties_left = false;
        let mut popped = std::mem::take(&mut self.popped);
        let (mut pops, mut victims) = (0, 0);
        while let Some(c) = self.activity.pop() {
            pops += 1;
            if node.value(c) != Value::Undecided {
                continue;
            }
            popped.push(c);
            if best.is_some() {
                if self.activity.group(c) > best_group || self.activity.of(c) < best_activity {
                    break;
                }
                ties += 1;
                if ties > TIES_POPPED {
                    ties_left = true;
                    break;
                }
            }
            // The most constrained target `c` defends against. The count
            // is maintained by the closure, so a read rather than a scan;
            // after propagation it is exact and at least two: with fewer
            // the closure would have forced the last one in or failed.
            victims += af.victims(c).len();
            let count = af.victims(c)
                .filter(|&&b| node.known_defeated(b) && !node.defeat_propagated(b))
                .map(|&b| node.usable_defenders_count(b))
                .min();
            if let Some(count) = count {
                let key = (count, af.attacker_count(c), c);
                if best.is_none_or(|best| key < best) {
                    best = Some(key);
                    best_activity = self.activity.of(c);
                    best_group = self.activity.group(c);
                }
                // No count is lower, and the equally active arguments
                // still to come rank behind `c` on the rest of the key
                if count == 2 {
                    break;
                }
            }
        }
        self.stats.heap_pops += pops;
        self.stats.heap_undecided += popped.len();
        self.stats.victims_scanned += victims;
        for &c in &popped {
            self.activity.insert(c);
        }
        popped.clear();
        self.popped = popped;
        // Every target has at least two usable attackers, all undecided,
        // and every undecided argument is in the heap
        let mut best = best.expect("a target has an undecided attacker");
        if ties_left {
            for &b in node.targets() {
                let count = node.usable_defenders_count(b);
                if count > best.0 {
                    continue;
                }
                self.stats.victims_scanned += af.attacker_count(b);
                for &c in af.attackers(b) {
                    if node.value(c) == Value::Undecided
                        && self.activity.group(c) == best_group
                        && self.activity.of(c) == best_activity
                    {
                        best = best.min((count, af.attacker_count(c), c));
                    }
                }
            }
        }
        best.2
    }

    /// Under stable semantics, once no target is left: of the undecided
    /// arguments in the first group, the most active, among equals the one
    /// with the most attackers, then the smallest id. The heap yields
    /// equals by fewest attackers, so all of the most active ones are
    /// popped to find it -- unless they are inactive, never involved in a
    /// conflict.
    fn most_active_undecided(&mut self) -> Option<usize> {
        if self.node.undecided_count() == 0 {
            return None;
        }
        let node = &self.node;
        let af = self.af;
        let mut best: Option<usize> = None;
        let mut popped = std::mem::take(&mut self.popped);
        while let Some(c) = self.activity.pop() {
            self.stats.heap_pops += 1;
            if node.value(c) != Value::Undecided {
                continue;
            }
            popped.push(c);
            match best {
                // Then every undecided argument of its group is as
                // inactive, and the order they are wanted in is known in
                // advance
                None if self.activity.of(c) == 0.0 => {
                    best = self.stable_order.iter().copied().find(|&a| node.value(a) == Value::Undecided);
                    break;
                }
                None => best = Some(c),
                Some(b) if self.activity.group(c) > self.activity.group(b)
                    || self.activity.of(c) < self.activity.of(b) => break,
                Some(b) if af.attacker_count(c) > af.attacker_count(b) => best = Some(c),
                Some(_) => {}
            }
        }
        self.stats.heap_undecided += popped.len();
        for &c in &popped {
            self.activity.insert(c);
        }
        popped.clear();
        self.popped = popped;
        best
    }

    /// A literal to decide for a given clause that is not satisfied yet:
    /// its most active undecided literal, the first among equals; `None`
    /// if every given clause is satisfied. A clause not satisfied has at
    /// least two undecided literals, since propagation has run. Each clause
    /// remembers the literal that last satisfied it, which is looked at
    /// first.
    fn unsatisfied_required(&mut self) -> Option<Lit> {
        let node = &self.node;
        for (clause, witness) in &mut self.required {
            if lit_value(node, clause[*witness]) == Some(true) {
                continue;
            }
            if let Some(k) = clause.iter().position(|&l| lit_value(node, l) == Some(true)) {
                *witness = k;
                continue;
            }
            let mut best: Option<Lit> = None;
            for &lit in clause.iter() {
                if lit_value(node, lit).is_none()
                    && best.is_none_or(|b| self.activity.of(lit.arg()) > self.activity.of(b.arg()))
                {
                    best = Some(lit);
                }
            }
            return Some(best.expect("a clause not satisfied after propagation has an undecided literal"));
        }
        None
    }

    /// Backtrack to `level`, putting the arguments that become undecided
    /// back into the activity heap
    fn backtrack(&mut self, level: usize) {
        let keep = self.node.trail_len_at(level);
        for &lit in &self.node.trail()[keep..] {
            match lit {
                Lit::In(a) => {
                    self.activity.insert(a);
                    self.phase[a] = Value::In;
                }
                Lit::Out(a) => {
                    self.activity.insert(a);
                    self.phase[a] = Value::Out;
                }
                Lit::Def(_) => {}
            }
        }
        backtrack_to_level(level, &mut self.node, self.af);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algorithms::random_af::{random_af, Rng};

    #[test]
    fn test_by_attacker_count() {
        let mut rng = Rng::new(5);
        for _ in 0..50 {
            let n = 1 + rng.below(20);
            let af = random_af(&mut rng, n, 30);
            let mut fewest: Vec<usize> = (0..af.argument_count()).collect();
            fewest.sort_by_key(|&a| (af.attacker_count(a), a));
            assert_eq!(by_attacker_count(&af, false), fewest);
            let mut most: Vec<usize> = (0..af.argument_count()).collect();
            most.sort_by_key(|&a| (std::cmp::Reverse(af.attacker_count(a)), a));
            assert_eq!(by_attacker_count(&af, true), most);
        }
    }

    #[test]
    fn test_by_group() {
        let mut rng = Rng::new(6);
        for _ in 0..50 {
            let n = 1 + rng.below(30);
            let mut order: Vec<usize> = (0..n).collect();
            for i in (1..n).rev() {
                order.swap(i, rng.below(i + 1));
            }
            let group: Vec<usize> = (0..n).map(|_| rng.below(5)).collect();
            let mut expected = order.clone();
            expected.sort_by_key(|&a| group[a]);
            assert_eq!(by_group(&order, &group), expected);
        }
    }

    #[test]
    fn test_luby() {
        let terms: Vec<usize> = (1..=16).map(luby).collect();
        assert_eq!(terms, vec![1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, 1]);
    }

    // Restarting as early as the search allows, and reducing the clause
    // database every few conflicts, must not change any answer: on random
    // small frameworks the solver so configured agrees with brute force,
    // under both semantics. Restarts stay rare here -- the closure settles
    // tiny frameworks at level 1, where a restart is just the backjump --
    // so the differential test below is what exercises them in numbers.
    #[test]
    fn test_restarts_and_reductions_match_brute_force() {
        let mut rng = Rng::new(10);
        let mut restarts = 0;
        for round in 0..1500 {
            let n = 2 + rng.below(12);
            let percent = [10, 20, 35, 50][rng.below(4)];
            let af = random_af(&mut rng, n, percent);
            let subsets: Vec<HashSet<usize>> = (0..1u32 << n)
                .map(|bits| (0..n).filter(|&a| bits & (1 << a) != 0).collect())
                .collect();
            for semantics in [Semantics::Complete, Semantics::Stable] {
                let valid = |set: &HashSet<usize>| match semantics {
                    Semantics::Complete => af.is_complete(set),
                    Semantics::Stable => af.is_stable(set),
                };
                let extensions: Vec<&HashSet<usize>> = subsets.iter().filter(|set| valid(set)).collect();
                for query in 0..n {
                    let expected = extensions.iter().any(|set| set.contains(&query));
                    let mut solver = Solver::new(&af, semantics, false);
                    solver.set_restart_unit(1 + rng.below(2));
                    solver.set_first_reduction(3);
                    let answer = solver.solve(&[query]);
                    restarts += solver.stats().restarts;
                    match answer {
                        Some(extension) => {
                            assert!(expected, "round {round}, {semantics:?}, query {query}: YES wrongly\n{af}");
                            assert!(extension.contains(&query) && valid(&extension),
                                "round {round}, {semantics:?}, query {query}: {extension:?}\n{af}");
                        }
                        None => assert!(!expected, "round {round}, {semantics:?}, query {query}: NO wrongly\n{af}"),
                    }
                }
            }
        }
        // Often none at all: fine, the configuration is what is under test
        let _ = restarts;
    }

    // Under stable semantics, an argument decided once no target is left
    // gets its saved phase, so after a backjump or restart it may be
    // decided out. That happens mostly to an argument that was out by
    // propagation, the other half of a mutual attack, so the frameworks
    // here pair up all arguments in mutual attacks and add sparse random
    // ones. The answers agree with the same search deciding every such
    // argument in. One solver answers a
    // growing list of assumptions, so phases and clauses carry over
    // between calls.
    #[test]
    fn test_saved_phases_keep_answers() {
        let mut rng = Rng::new(11);
        let mut out_decisions = 0;
        let mut answers = [0, 0];
        for round in 0..200 {
            let n = 40 + rng.below(121);
            let percent = [1, 2, 3][rng.below(3)];
            let mut af = random_af(&mut rng, n, percent);
            for a in (0..n - 1).step_by(2) {
                af.add_attack(a, a + 1);
                af.add_attack(a + 1, a);
            }
            let mut saving = Solver::new(&af, Semantics::Stable, false);
            saving.set_restart_unit(1);
            let mut plain = Solver::new(&af, Semantics::Stable, false);
            plain.set_phase_saving(false);
            let mut assumed = Vec::new();
            for _ in 0..5 {
                assumed.push(rng.below(n));
                let answer = saving.solve(&assumed);
                let expected = plain.solve(&assumed);
                assert_eq!(answer.is_some(), expected.is_some(),
                    "round {round}, {assumed:?}: {answer:?} vs {expected:?}\n{af}");
                match answer {
                    Some(extension) => {
                        assert!(assumed.iter().all(|a| extension.contains(a)) && af.is_stable(&extension),
                            "round {round}, {assumed:?}: {extension:?}\n{af}");
                        answers[0] += 1;
                    }
                    None => {
                        answers[1] += 1;
                        break;
                    }
                }
            }
            out_decisions += saving.stats().out_decisions;
        }
        assert!(out_decisions > 500, "too few decisions put an argument out ({out_decisions})");
        assert!(answers[0] > 100 && answers[1] > 50, "answers too one-sided: {answers:?}");
    }

    // Given clauses, with In and Out literals, added between calls with
    // growing assumptions, under both semantics, with and without frequent
    // restarts and reductions: the search finds an extension containing the
    // assumptions and satisfying every clause given so far exactly when
    // brute force does. Under complete semantics the least complete
    // extension often fails a clause, and the search has to decide for it.
    #[test]
    fn test_given_clauses_match_brute_force() {
        let mut rng = Rng::new(41);
        let (mut yes, mut no, mut decided_for) = (0, 0, 0);
        for round in 0..1000 {
            let n = 2 + rng.below(9);
            let percent = [10, 20, 35][rng.below(3)];
            let af = random_af(&mut rng, n, percent);
            let semantics = [Semantics::Complete, Semantics::Complete, Semantics::Stable][rng.below(3)];
            let extensions: Vec<HashSet<usize>> = (0..1u32 << n)
                .map(|bits| (0..n).filter(|&a| bits & (1 << a) != 0).collect::<HashSet<usize>>())
                .filter(|set| match semantics {
                    Semantics::Complete => af.is_complete(set),
                    Semantics::Stable => af.is_stable(set),
                })
                .collect();
            let mut solver = Solver::new(&af, semantics, false);
            if rng.below(2) == 1 {
                solver.set_restart_unit(1);
                solver.set_first_reduction(2);
            }
            let (mut assumed, mut clauses): (Vec<usize>, Vec<Vec<Lit>>) = (Vec::new(), Vec::new());
            let satisfies = |set: &HashSet<usize>, clause: &[Lit]| clause.iter().any(|&l| match l {
                Lit::In(a) => set.contains(&a),
                _ => !set.contains(&l.arg()),
            });
            for _ in 0..4 {
                if rng.below(3) == 0 {
                    assumed.push(rng.below(n));
                }
                let clause: Vec<Lit> = (0..1 + rng.below(4))
                    .map(|_| if rng.below(4) == 0 { Lit::Out(rng.below(n)) } else { Lit::In(rng.below(n)) })
                    .collect();
                solver.add_clause(&clause);
                clauses.push(clause);
                let expected = extensions.iter()
                    .any(|e| assumed.iter().all(|a| e.contains(a)) && clauses.iter().all(|c| satisfies(e, c)));
                match solver.solve(&assumed) {
                    Some(extension) => {
                        assert!(expected, "round {round}, {assumed:?}, {clauses:?}: YES wrongly\n{af}");
                        assert!(extensions.contains(&extension) && assumed.iter().all(|a| extension.contains(a))
                            && clauses.iter().all(|c| satisfies(&extension, c)),
                            "round {round}, {assumed:?}, {clauses:?}: {extension:?}\n{af}");
                        yes += 1;
                        if semantics == Semantics::Complete {
                            let least = Solver::new(&af, semantics, false).solve(&assumed).unwrap();
                            decided_for += !clauses.iter().all(|c| satisfies(&least, c)) as usize;
                        }
                    }
                    None => {
                        assert!(!expected, "round {round}, {assumed:?}, {clauses:?}: NO wrongly\n{af}");
                        no += 1;
                        break;
                    }
                }
            }
        }
        assert!(yes > 600 && no > 300 && decided_for > 80, "too few cases: {yes} YES, {no} NO, {decided_for} decided for a clause");
    }

    // A search given a little work at a time, resumed every time it runs
    // out, is the same search as in one go: it answers the same, after
    // exactly as many decisions and conflicts, as resuming continues where
    // it was suspended. Both semantics, both stable orders, on frameworks
    // dense enough to conflict a lot.
    #[test]
    fn test_budgeted_search_keeps_answers() {
        let mut rng = Rng::new(14);
        let mut unknowns = 0;
        let mut answers = [0, 0];
        for round in 0..80 {
            let n = 60 + rng.below(61);
            let percent = [10, 15][rng.below(2)];
            let af = random_af(&mut rng, n, percent);
            let query = rng.below(n);
            for (semantics, order) in [
                (Semantics::Complete, Order::Activity),
                (Semantics::Stable, Order::Activity),
                (Semantics::Stable, Order::Topological),
            ] {
                let mut reference = Solver::with_order(&af, semantics, false, order);
                let expected = reference.solve(&[query]);
                let mut budgeted = Solver::with_order(&af, semantics, false, order);
                let answer = loop {
                    match budgeted.solve_limited(&[query], 1 + rng.below(3)) {
                        Outcome::Unknown => unknowns += 1,
                        Outcome::Extension(extension) => break Some(extension),
                        Outcome::NoExtension => break None,
                    }
                };
                assert_eq!(answer, expected,
                    "round {round}, {semantics:?}, {order:?}, query {query}: {answer:?} vs {expected:?}\n{af}");
                assert_eq!(
                    (budgeted.stats().decisions, budgeted.stats().conflicts),
                    (reference.stats().decisions, reference.stats().conflicts),
                    "round {round}, {semantics:?}, {order:?}: a different search\n{af}"
                );
                if let Some(extension) = &answer {
                    let valid = match semantics {
                        Semantics::Complete => af.is_complete(extension),
                        Semantics::Stable => af.is_stable(extension),
                    };
                    assert!(valid && extension.contains(&query), "round {round}: {extension:?}\n{af}");
                    answers[0] += 1;
                } else {
                    answers[1] += 1;
                }
            }
        }
        assert!(unknowns > 1000, "budgets too rarely ran out ({unknowns})");
        assert!(answers[0] >= 5 && answers[1] > 50, "answers too one-sided: {answers:?}");
    }

    // Deleting learned clauses and restarting change what the search does,
    // but not what it answers: with the database reduced every few
    // conflicts and a restart at every opportunity the solver agrees with
    // itself unreduced and never restarting, on random frameworks dense
    // enough for searches to have many conflicts at depth.
    #[test]
    fn test_reductions_and_restarts_keep_answers() {
        let mut rng = Rng::new(9);
        let mut reductions = 0;
        let mut restarts = 0;
        let mut conflicts = 0;
        let mut answers = [0, 0];
        for round in 0..120 {
            let n = 60 + rng.below(61);
            let percent = [10, 15][rng.below(2)];
            let af = random_af(&mut rng, n, percent);
            let query = rng.below(n);
            for semantics in [Semantics::Complete, Semantics::Stable] {
                let mut plain = Solver::new(&af, semantics, false);
                plain.set_restart_unit(usize::MAX / 1024);
                let expected = plain.solve(&[query]);
                let mut reducing = Solver::new(&af, semantics, false);
                reducing.set_first_reduction(5);
                reducing.set_restart_unit(1);
                let answer = reducing.solve(&[query]);
                assert_eq!(answer.is_some(), expected.is_some(),
                    "round {round}, {semantics:?}, query {query}: reduced {answer:?} vs {expected:?}\n{af}");
                if let Some(extension) = &answer {
                    let valid = match semantics {
                        Semantics::Complete => af.is_complete(extension),
                        Semantics::Stable => af.is_stable(extension),
                    };
                    assert!(valid && extension.contains(&query), "round {round}: {extension:?}\n{af}");
                    answers[0] += 1;
                } else {
                    answers[1] += 1;
                }
                reductions += reducing.stats().reductions;
                restarts += reducing.stats().restarts;
                conflicts += reducing.stats().conflicts;
            }
        }
        assert!(reductions > 50, "too few reductions ({reductions}) to mean much");
        assert!(restarts > 100, "too few restarts ({restarts}) to mean much");
        assert!(conflicts > 2000, "too few conflicts ({conflicts}) to mean much");
        // Random frameworks this dense refute most queries, so YES is rare
        assert!(answers[0] >= 5 && answers[1] > 50, "answers too one-sided: {answers:?}");
    }

    // Blocking literals only spare looking at satisfied clauses: with and
    // without them the answers agree, and the blockers do get used.
    #[test]
    fn test_blocking_keeps_answers() {
        let mut rng = Rng::new(13);
        let mut blocked = [0, 0];
        let mut answers = [0, 0];
        for round in 0..120 {
            let n = 60 + rng.below(61);
            let percent = [10, 15][rng.below(2)];
            let af = random_af(&mut rng, n, percent);
            let query = rng.below(n);
            for semantics in [Semantics::Complete, Semantics::Stable] {
                let mut solvers = [true, false].map(|on| {
                    let mut solver = Solver::new(&af, semantics, false);
                    solver.set_blocking(on);
                    solver.set_first_reduction(5);
                    solver.set_restart_unit(1);
                    solver
                });
                let with = solvers[0].solve(&[query]);
                let without = solvers[1].solve(&[query]);
                assert_eq!(with.is_some(), without.is_some(),
                    "round {round}, {semantics:?}, query {query}: {with:?} vs {without:?}\n{af}");
                if let Some(extension) = &with {
                    let valid = match semantics {
                        Semantics::Complete => af.is_complete(extension),
                        Semantics::Stable => af.is_stable(extension),
                    };
                    assert!(valid && extension.contains(&query), "round {round}: {extension:?}\n{af}");
                }
                answers[usize::from(with.is_none())] += 1;
                blocked[0] += solvers[0].stats().clause_blocked;
                blocked[1] += solvers[1].stats().clause_blocked;
            }
        }
        assert!(blocked[0] > 1000, "too few clauses skipped by a blocker ({})", blocked[0]);
        assert_eq!(blocked[1], 0, "a blocker was used while off");
        assert!(answers[0] >= 5 && answers[1] > 50, "answers too one-sided: {answers:?}");
    }
}
