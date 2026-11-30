//! Learned clauses -- disjunctions of in/out literals that every extension
//! sought satisfies -- and their propagation by two watched literals.
//!
//! Stored the way SAT solvers store them, since visiting clauses is much
//! of the search's time. Inside the store a literal is a 32-bit code, `2a`
//! for `In(a)` and `2a + 1` for `Out(a)`: negating it flips the low bit,
//! and its value is the argument's value with that bit XORed in (see
//! `Value`), which needs no branch. All clauses lie one after the other in
//! one array, each as its length, its literal block distance and its
//! literals, and a clause is named by the position where it starts, so
//! that visiting one reads one place in memory. A watch-list entry is two
//! such numbers.

use crate::algorithms::closure::{assign_literal, Conflict};
use crate::algorithms::lit::{Lit, Reason};
use crate::algorithms::node::Node;

/// A literal as stored in a clause
type Code = u32;

/// What `Node::code_value` gives for a true literal; for a false one,
/// `FALSE`; for an undecided one, anything else
pub const TRUE: u8 = 0;
pub const FALSE: u8 = 1;

/// The code of an `In` or `Out` literal. Clauses have no `Def` literals.
fn encode(lit: Lit) -> Code {
    match lit {
        Lit::In(a) => (a as Code) << 1,
        Lit::Out(a) => ((a as Code) << 1) | 1,
        Lit::Def(_) => unreachable!("clauses have no Def literals"),
    }
}

/// The literal with code `code`
fn decode(code: Code) -> Lit {
    let a = (code >> 1) as usize;
    if code & 1 == 0 { Lit::In(a) } else { Lit::Out(a) }
}

/// The words in front of a clause's literals: its length and its LBD
const HEADER: usize = 2;

/// How much work propagating the learned clauses did
#[derive(Debug, Default, Clone, Copy)]
pub struct ClauseWork {
    /// Clauses looked at because a watched literal became false
    pub visits: usize,
    /// Clauses skipped instead, as their blocking literal was true
    pub blocked: usize,
    /// Literals scanned while looking for a replacement watch
    pub literals_scanned: usize,
    /// Attacks walked: for each propagated literal, its argument's
    /// attackers and victims
    pub attacks_walked: usize,
}

/// An entry of a watch list: where the clause watching starts, and a
/// literal of it that satisfies it when true, so that the clause need not
/// be looked at -- its other watched literal, as of when the entry was made
#[derive(Debug, Clone, Copy)]
struct Watch {
    clause: Code,
    blocker: Code,
}

/// The clauses learned so far, each watching two of its literals
#[derive(Debug, Clone)]
pub struct ClauseDb {
    // Every clause, oldest first: its length, its LBD, then its literals.
    // The first two literals are watched: as long as neither is false, the
    // clause cannot be unit or falsified, so it need not be looked at.
    arena: Vec<Code>,
    // How many clauses there are
    live: usize,
    // For each literal code, the clauses watching that literal, to be
    // looked at when it becomes false
    watches: Vec<Vec<Watch>>,
    // Whether a true blocker spares looking at a clause. Off, the search
    // is the one before blocking literals, for comparing the two.
    blocking: bool,
}

/// The environment variable that, when set, turns blocking literals off
pub const NO_BLOCKING: &str = "ANANAS_NO_BLOCKING";

impl ClauseDb {
    /// An empty database for a framework of `argument_count` arguments
    pub fn new(argument_count: usize) -> ClauseDb {
        assert!(argument_count <= (Code::MAX >> 1) as usize, "too many arguments for 32-bit literal codes");
        ClauseDb {
            arena: Vec::new(),
            live: 0,
            watches: vec![Vec::new(); 2 * argument_count],
            blocking: std::env::var_os(NO_BLOCKING).is_none(),
        }
    }

    /// Use blocking literals or not, whatever the environment says
    #[cfg(test)]
    pub fn set_blocking(&mut self, on: bool) {
        self.blocking = on;
    }

    /// Delete every clause `doomed` says to, closing the gaps, and rebuild
    /// the watch lists from the survivors. Their currently watched literals
    /// stay watched: whatever held for them before holds after. Returns how
    /// many were deleted, and where each survivor started before and starts
    /// now, in order. The caller must not doom an empty or unit clause, and
    /// must rename the survivors wherever it names them -- `Node` does so
    /// for the reasons on its trail, which may not name a doomed clause.
    pub fn reduce(&mut self, doomed: impl Fn(usize) -> bool) -> (usize, Vec<(usize, usize)>) {
        let (mut read, mut write, mut deleted) = (0, 0, 0);
        let mut moved = Vec::new();
        while read < self.arena.len() {
            let size = HEADER + self.arena[read] as usize;
            if doomed(read) {
                deleted += 1;
            } else {
                self.arena.copy_within(read..read + size, write);
                moved.push((read, write));
                write += size;
            }
            read += size;
        }
        self.arena.truncate(write);
        self.live -= deleted;
        for list in &mut self.watches {
            list.clear();
        }
        for &(_, r) in &moved {
            if self.len(r) >= 2 {
                let (first, second) = (self.arena[r + HEADER], self.arena[r + HEADER + 1]);
                self.watch(first, r, second);
                self.watch(second, r, first);
            }
        }
        (deleted, moved)
    }

    /// Where each clause starts, oldest first
    pub fn refs(&self) -> impl Iterator<Item = usize> + '_ {
        let mut r = 0;
        std::iter::from_fn(move || {
            (r < self.arena.len()).then(|| {
                let here = r;
                r += HEADER + self.arena[r] as usize;
                here
            })
        })
    }

    /// The number of literals of the clause starting at `r`
    pub fn len(&self, r: usize) -> usize {
        self.arena[r] as usize
    }

    /// The literal block distance of the clause starting at `r` when it
    /// was learned
    pub fn lbd(&self, r: usize) -> usize {
        self.arena[r + 1] as usize
    }

    /// The literals of the clause starting at `r`
    pub fn literals(&self, r: usize) -> impl Iterator<Item = Lit> + '_ {
        self.codes(r).iter().map(|&c| decode(c))
    }

    fn codes(&self, r: usize) -> &[Code] {
        &self.arena[r + HEADER..r + HEADER + self.len(r)]
    }

    fn codes_mut(&mut self, r: usize) -> &mut [Code] {
        let len = self.len(r);
        &mut self.arena[r + HEADER..r + HEADER + len]
    }

    /// Store a learned clause with its literal block distance, watching its
    /// first two literals, and return where it starts. A clause of fewer
    /// than two literals gets no watches: it is either empty, or a unit the
    /// caller asserts at level 0 for good.
    pub fn add_clause(&mut self, literals: Vec<Lit>, lbd: usize) -> usize {
        let r = self.arena.len();
        Code::try_from(r + HEADER + literals.len()).expect("the clauses outgrew 32-bit positions");
        self.arena.push(literals.len() as Code);
        self.arena.push(Code::try_from(lbd).unwrap_or(Code::MAX));
        self.arena.extend(literals.iter().map(|&l| encode(l)));
        if literals.len() >= 2 {
            let (first, second) = (self.arena[r + HEADER], self.arena[r + HEADER + 1]);
            self.watch(first, r, second);
            self.watch(second, r, first);
        }
        self.live += 1;
        r
    }

    /// Have the clause starting at `r` watch `lit`: it will be looked at
    /// when `lit` becomes false, unless `blocker`, another of its literals,
    /// is true
    fn watch(&mut self, lit: Code, r: usize, blocker: Code) {
        self.watches[lit as usize].push(Watch { clause: r as Code, blocker });
    }

    /// Get the number of learned clauses
    pub fn live_count(&self) -> usize {
        self.live
    }
}

/// Look at every learned clause watching a literal that `assigned` has just
/// made false. A clause whose blocking literal is true is skipped without
/// being looked at at all; one whose other watched literal is true is left
/// alone, that literal becoming its blocker;
/// one with another literal that is not false moves its watch there; one
/// with neither is unit, and forces its remaining literal, or falsified.
///
/// Watches need no undoing on backtrack: a clause's two watched literals
/// are only ever both false at a conflict, which backtracking undoes, so
/// after any backtrack neither watched literal is false unless the other
/// is true and was assigned no later -- which is exactly what lets the
/// clause be ignored until a watched literal becomes false again. A true
/// blocker likewise holds from no higher a level than the watched literal
/// whose falsification it let pass: when the watch list is looked at, that
/// literal's level is the current one. Backtracking removes whole levels,
/// so it never undoes the blocker and keeps the false watch.
///
/// `work` is told how many clauses were looked at and how many literals
/// scanned for a replacement watch, for the diagnostics.
pub fn propagate_clauses(assigned: Lit, node: &mut Node, work: &mut ClauseWork) -> Result<(), Conflict> {
    if let Lit::Def(_) = assigned {
        return Ok(());
    }
    let falsified = encode(assigned) ^ 1;
    if node.clauses().watches[falsified as usize].is_empty() {
        // The common case while few clauses are learned, and on the path
        // every assignment takes.
        return Ok(());
    }
    let blocking = node.clauses().blocking;
    let mut list = std::mem::take(&mut node.clauses_mut().watches[falsified as usize]);
    let mut result = Ok(());
    let mut i = 0;
    while i < list.len() {
        let Watch { clause, blocker } = list[i];
        if blocking && node.code_value(blocker) == TRUE {
            work.blocked += 1;
            i += 1;
            continue;
        }
        work.visits += 1;
        let r = clause as usize;
        // Keep the literal just falsified second, so the first is the one
        // that may still save the clause.
        let first = {
            let codes = node.clauses_mut().codes_mut(r);
            if codes[0] == falsified {
                codes.swap(0, 1);
            }
            codes[0]
        };
        if node.code_value(first) == TRUE {
            list[i].blocker = first;
            i += 1;
            continue;
        }
        let codes = node.clauses().codes(r);
        let replacement = codes[2..].iter().position(|&c| node.code_value(c) != FALSE);
        work.literals_scanned += replacement.map_or(codes.len() - 2, |k| k + 1);
        if let Some(k) = replacement {
            let codes = node.clauses_mut().codes_mut(r);
            codes.swap(1, k + 2);
            let new_watch = codes[1];
            node.clauses_mut().watch(new_watch, r, first);
            list.swap_remove(i);
            continue;
        }
        if node.code_value(first) == FALSE {
            result = Err(Conflict::Clause(r));
            break;
        }
        // Unit: `first` is undecided and every other literal is false.
        assign_literal(decode(first), Reason::Clause(r), node)
            .expect("an undecided literal cannot clash");
        i += 1;
    }
    // Keep any watches added to the list in the meantime
    let slot = &mut node.clauses_mut().watches[falsified as usize];
    list.append(slot);
    *slot = list;
    result
}

#[cfg(test)]
impl Node {
    /// Check the learned clauses against the assignment: none is falsified,
    /// none is unit without having been propagated, and every assignment a
    /// clause forced is the clause's only literal that is not false
    pub fn check_clauses(&self) {
        use crate::algorithms::lit::Value;
        let refs: Vec<usize> = self.clauses().refs().collect();
        assert_eq!(refs.len(), self.clauses().live_count());
        for &r in &refs {
            let clause: Vec<Lit> = self.clauses().literals(r).collect();
            let trues = clause.iter().filter(|&&l| self.lit_value(l) == Some(true)).count();
            let undecideds = clause.iter().filter(|&&l| self.lit_value(l).is_none()).count();
            assert!(trues + undecideds > 0, "clause {r} {clause:?} is falsified");
            assert!(trues > 0 || undecideds > 1, "clause {r} {clause:?} is unit but not propagated");
            for &l in &clause {
                assert_eq!(self.code_value(encode(l)) == TRUE, self.lit_value(l) == Some(true));
                assert_eq!(self.code_value(encode(l)) == FALSE, self.lit_value(l) == Some(false));
            }
        }
        for a in 0..self.value_count() {
            if let (true, Reason::Clause(r)) = (self.value(a) != Value::Undecided, self.reason(a)) {
                assert!(refs.binary_search(&r).is_ok(), "{a}'s reason, clause {r}, was deleted");
                let clause: Vec<Lit> = self.clauses().literals(r).collect();
                let others_false = clause.iter()
                    .filter(|&&l| l.arg() != a)
                    .all(|&l| self.lit_value(l) == Some(false));
                let own_true = clause.iter().any(|&l| l.arg() == a && self.lit_value(l) == Some(true));
                assert!(others_false && own_true, "{a} is forced by clause {r} wrongly");
            }
        }
    }
}
