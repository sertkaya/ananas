//! Preferred semantics: SE-PR, and checking that an extension is preferred.
//!
//! A preferred extension is a maximal admissible set, equivalently a
//! maximal complete extension. `se_pr` follows Algorithm 2 of the KR'26
//! paper: it goes through the framework's strongly connected components,
//! sources first, and settles each with a search confined to it.
//! `ds_pr` grows its guesses the same way (`Rest::settle`).
//! `grow_to_preferred` and `is_preferred` instead put one question to a
//! complete-semantics `Solver` on the whole framework: is there a complete
//! extension that contains a complete extension `e` and some argument
//! outside it? It is asked with `e` as assumptions and the clause ``some
//! argument that could join `e` is in'' (`could_join`), which `add_clause`
//! makes every extension sought satisfy. Being a different algorithm,
//! `is_preferred` checks `se_pr`.

use std::collections::HashSet;
use std::time::Instant;
use crate::af::AF;
use crate::algorithms::lit::{Lit, Semantics};
use crate::algorithms::scc::topological_components;
use crate::algorithms::search::Solver;

/// Solve SE-PR: return a preferred extension of `af` (there always is one).
///
/// Algorithm 2 of the paper. The extension starts as the grounded one,
/// which is complete, and the framework still to be searched is what it
/// neither contains nor attacks. Then, as long as something is left: take
/// a source component C of the rest, and look for a non-empty complete
/// extension of C alone. If there is none, C contributes nothing to any
/// preferred extension (Lemma 1): it is dropped, and the arguments it
/// attacks can no longer be defended against it, so they stay as
/// self-attacking ones. If there is one, E, it is admissible in the rest,
/// since all of its attackers lie in C; it joins the extension with every
/// argument it then defends, and those and the arguments they attack leave
/// the rest (Lemma 2). Every step makes the rest smaller, and what is
/// collected is a preferred extension.
///
/// Only one search runs at a time, and only on a component: on crusti, a
/// tree of components, a few hundred small searches instead of one large
/// one. The components of the rest are found within the original ones:
/// the rest only loses arguments and attacks, so an original component's
/// remainder, once its ancestors are used up, has no attackers outside
/// it, and a source component of the remainder is one of the rest. If
/// `verbose`, prints each search on a component of at least `LOGGED`
/// arguments and the totals to stderr.
pub fn se_pr(af: &AF, verbose: bool) -> HashSet<usize> {
    if std::env::var_os(GROW).is_some() {
        return grow_to_preferred(af, verbose);
    }
    se_pr_counting(af, verbose).0
}

// The smallest component whose search `se_pr` reports when verbose
const LOGGED: usize = 20;

/// The environment variable that, when set, makes `se_pr` grow the
/// grounded extension instead (`grow_to_preferred`), for comparing the two
pub const GROW: &str = "ANANAS_PR_GROW";

/// `se_pr`, also returning how many components gave arguments (Lemma 2)
/// and how many were dropped (Lemma 1)
fn se_pr_counting(af: &AF, verbose: bool) -> (HashSet<usize>, usize, usize) {
    let mut rest = Rest::new(af);
    let grounded: Vec<usize> = (0..af.argument_count()).filter(|&a| rest.defended(a)).collect();
    rest.accept(grounded);
    let settled = rest.settle(verbose);
    if verbose {
        eprintln!(
            "[se_pr] {} arguments, {} components gave arguments, {} were dropped; \
             searches: decisions={} conflicts={}",
            rest.extension.len(),
            settled.accepted,
            settled.dropped,
            settled.decisions,
            settled.conflicts
        );
    }
    (rest.extension.into_iter().collect(), settled.accepted, settled.dropped)
}

/// What `Rest::settle` did: components that gave arguments (Lemma 2),
/// components dropped (Lemma 1), and the totals of its searches
struct Settled {
    accepted: usize,
    dropped: usize,
    decisions: usize,
    conflicts: usize,
}

/// What `se_pr` has collected, and the framework still to be searched
struct Rest<'a> {
    af: &'a AF,
    // The arguments of the rest: neither in the extension nor attacked by
    // it, nor in a dropped component
    alive: Vec<bool>,
    // Arguments of the rest that can never join: self-attacking, or
    // attacked by a dropped component
    blocked: Vec<bool>,
    // For each argument, how many of its attackers are in the rest
    attackers_left: Vec<usize>,
    extension: Vec<usize>,
}

impl<'a> Rest<'a> {
    fn new(af: &'a AF) -> Rest<'a> {
        let n = af.argument_count();
        Rest {
            af,
            alive: vec![true; n],
            blocked: (0..n).map(|a| af.attacks(a, a)).collect(),
            attackers_left: (0..n).map(|a| af.attacker_count(a)).collect(),
            extension: Vec::new(),
        }
    }

    /// Whether `a` is in the rest, can join, and every attacker of it has
    /// left the rest -- attacked by the extension, as nothing else removes
    /// an attacker of an argument that is not blocked
    fn defended(&self, a: usize) -> bool {
        self.alive[a] && !self.blocked[a] && self.attackers_left[a] == 0
    }

    /// Add `members`, a set of the rest that is admissible in it, to the
    /// extension, and with them every argument the extension then
    /// defends; remove them and every argument they attack from the rest
    fn accept(&mut self, members: Vec<usize>) {
        let af = self.af;
        let mut queue = members;
        while let Some(m) = queue.pop() {
            if !self.alive[m] {
                continue;
            }
            self.alive[m] = false;
            self.extension.push(m);
            for &v in af.victims(m) {
                if !self.alive[v] {
                    continue;
                }
                self.alive[v] = false;
                for &w in af.victims(v) {
                    self.attackers_left[w] -= 1;
                    if self.defended(w) {
                        queue.push(w);
                    }
                }
            }
        }
    }

    /// Settle the rest, Algorithm 2's loop: go through the original
    /// components in topological order, and within each, source component
    /// by source component of what is left of it, accept a non-empty
    /// complete extension of the source component (Lemma 2) or drop it
    /// (Lemma 1), until nothing is left. The extension must be admissible
    /// and contain every argument it defends; it ends up preferred in the
    /// framework whose blocked arguments attack themselves. If `verbose`,
    /// prints each search on a component of at least `LOGGED` arguments.
    fn settle(&mut self, verbose: bool) -> Settled {
        let af = self.af;
        let components = topological_components(af);
        let mut groups = vec![Vec::new(); components.iter().max().map_or(0, |&c| c + 1)];
        for (a, &c) in components.iter().enumerate() {
            groups[c].push(a);
        }
        let mut settled = Settled { accepted: 0, dropped: 0, decisions: 0, conflicts: 0 };
        let started = Instant::now();
        for group in &groups {
            loop {
                let remainder: Vec<usize> = group.iter().copied().filter(|&a| self.alive[a]).collect();
                if remainder.is_empty() {
                    break;
                }
                // A source component of the remainder: its arguments
                // numbered 0 in topological order
                let source: Vec<usize> = if remainder.len() == 1 {
                    remainder
                } else {
                    let order = topological_components(&self.induced(&remainder));
                    remainder.iter().zip(&order).filter(|&(_, &c)| c == 0).map(|(&a, _)| a).collect()
                };
                let candidates: Vec<Lit> = (0..source.len())
                    .filter(|&i| !self.blocked[source[i]])
                    .map(Lit::In)
                    .collect();
                let found = if candidates.is_empty() {
                    None
                } else {
                    let sub = self.induced(&source);
                    let mut solver = Solver::new(&sub, Semantics::Complete, false);
                    solver.add_clause(&candidates);
                    let found = solver.solve(&[]);
                    settled.decisions += solver.stats().decisions;
                    settled.conflicts += solver.stats().conflicts;
                    if verbose && source.len() >= LOGGED {
                        eprintln!(
                            "[se_pr step] t={:.1}s component of {} (of {} left in its group): {} decisions={} conflicts={}",
                            started.elapsed().as_secs_f64(),
                            source.len(),
                            group.iter().filter(|&&a| self.alive[a]).count(),
                            found.as_ref().map_or("none".to_string(), |e| format!("accepted {}", e.len())),
                            solver.stats().decisions,
                            solver.stats().conflicts
                        );
                    }
                    found
                };
                match found {
                    Some(extension) => {
                        settled.accepted += 1;
                        self.accept(extension.into_iter().map(|i| source[i]).collect());
                    }
                    None => {
                        settled.dropped += 1;
                        self.drop_component(&source);
                    }
                }
            }
        }
        settled
    }

    /// Drop `component`, a source component of the rest with no non-empty
    /// complete extension: the arguments it attacks stay, unable to join
    fn drop_component(&mut self, component: &[usize]) {
        let af = self.af;
        for &c in component {
            self.alive[c] = false;
        }
        for &c in component {
            for &v in af.victims(c) {
                self.attackers_left[v] -= 1;
                if self.alive[v] {
                    self.blocked[v] = true;
                }
            }
        }
    }

    /// The rest restricted to `args`, which no other argument of the rest
    /// attacks, in increasing order and numbered in that order; blocked
    /// arguments attack themselves
    fn induced(&self, args: &[usize]) -> AF {
        let af = self.af;
        let mut index = vec![usize::MAX; af.argument_count()];
        for (i, &a) in args.iter().enumerate() {
            index[a] = i;
        }
        let mut sub = AF::new(args.len());
        for (i, &a) in args.iter().enumerate() {
            for &v in af.victims(a) {
                if index[v] != usize::MAX {
                    sub.add_attack(i, index[v]);
                }
            }
            if self.blocked[a] {
                sub.add_attack(i, i);
            }
        }
        sub
    }
}

/// Solve SE-PR by growing: start from the grounded extension, the least
/// complete one, and ask for a complete extension strictly containing the
/// current one until there is none; the last one is preferred. One solver
/// does all the rounds: its assumptions only grow, and each round's clause
/// is satisfied by every later extension, so all it learned stays valid.
/// If `verbose`, prints the number of rounds and the search diagnostics to
/// stderr.
pub fn grow_to_preferred(af: &AF, verbose: bool) -> HashSet<usize> {
    let mut solver = Solver::new(af, Semantics::Complete, verbose);
    let grounded = solver.solve(&[]).expect("the grounded extension is complete");
    let (extension, rounds) = grow(&mut solver, af, grounded, verbose);
    if verbose {
        eprintln!("[se_pr] grown in {rounds} rounds to {} arguments", extension.len());
        eprintln!("[se_pr stats] {}", solver.stats());
    }
    extension
}

/// Grow `extension`, a complete extension satisfying `solver`'s clauses, to
/// one no complete extension satisfying them strictly contains, asking
/// `solver` round by round for a larger one. Returns it and the number of
/// rounds. The solver's assumptions grow, and each round's clause holds for
/// every later extension, so it keeps all it learns.
fn grow(solver: &mut Solver, af: &AF, mut extension: HashSet<usize>, verbose: bool) -> (HashSet<usize>, usize) {
    let mut rounds = 0;
    loop {
        rounds += 1;
        let candidates = could_join(af, &extension);
        if candidates.is_empty() {
            break;
        }
        solver.add_clause(&candidates);
        let mut assumptions: Vec<usize> = extension.iter().copied().collect();
        assumptions.sort_unstable();
        let found = solver.solve(&assumptions);
        if verbose {
            eprintln!(
                "[se_pr round] {rounds}: {} -> {} conflicts so far={}",
                extension.len(),
                found.as_ref().map_or("none".to_string(), |e| e.len().to_string()),
                solver.stats().conflicts
            );
        }
        match found {
            Some(larger) => {
                assert!(larger.len() > extension.len(), "the clause asks for a strictly larger extension");
                extension = larger;
            }
            None => break,
        }
    }
    (extension, rounds)
}

/// Decide DS-PR: is `arg` skeptically accepted with respect to the
/// preferred semantics, in every preferred extension of `af`? Returns a
/// preferred extension without `arg` if there is one -- the answer NO, with
/// its counterexample -- and `None` if there is none.
///
/// A loop of guesses and checks. Guess a complete extension without `arg`
/// that no earlier round has ruled out, and grow it to `maximal`, a
/// maximal admissible set without `arg`; check whether a complete
/// extension contains `maximal` and `arg`. If none does, `maximal` is
/// preferred: the answer is NO. If one does, every preferred extension
/// above `maximal` contains `arg`, and so `maximal` and all its subsets are
/// ruled out, by the clause ``some argument outside `maximal` is in''. When
/// there is nothing left to guess, the answer is YES. A preferred extension
/// without `arg` is never ruled out, being a subset of no `maximal` that is
/// not itself preferred; and each round rules out a new set, so the loop
/// ends. If `verbose`, prints each round to stderr.
///
/// The growing is Algorithm 2 (`Rest::settle`) from the guess, in the
/// framework where `arg` attacks itself, F': its admissible sets are those
/// of F without `arg`, so it ends at a preferred extension of F', a maximal
/// admissible set of F without `arg`. Any admissible set of F strictly
/// containing it contains `arg`, and so does the complete extension it
/// lies in: hence the check. (Growing instead by asking a solver for a
/// larger complete extension without `arg`, again and again, took
/// 2000--3200 rounds on the ICCMA gml frameworks, one small component at a
/// time.)
pub fn ds_pr(af: &AF, arg: usize, verbose: bool) -> Option<HashSet<usize>> {
    let mut guesses = Solver::new(af, Semantics::Complete, false);
    guesses.add_clause(&[Lit::Out(arg)]);
    let mut round = 0;
    while let Some(guess) = guesses.solve(&[]) {
        round += 1;
        let mut rest = Rest::new(af);
        rest.blocked[arg] = true;
        // The guess is complete in F, so it is admissible in F' and
        // contains every argument it defends
        let mut members: Vec<usize> = guess.into_iter().collect();
        members.sort_unstable();
        rest.accept(members);
        let settled = rest.settle(false);
        let maximal: HashSet<usize> = rest.extension.into_iter().collect();
        let mut with: Vec<usize> = maximal.iter().copied().collect();
        with.sort_unstable();
        with.push(arg);
        let above = Solver::new(af, Semantics::Complete, false).solve(&with);
        if verbose {
            eprintln!(
                "[ds_pr round] {round}: grown to {} arguments without the query, {} components gave arguments, \
                 {} were dropped, decisions={} conflicts={}; {}",
                maximal.len(),
                settled.accepted,
                settled.dropped,
                settled.decisions,
                settled.conflicts,
                if above.is_some() { "an extension above contains it, ruled out" } else { "preferred" }
            );
        }
        if above.is_none() {
            return Some(maximal);
        }
        let outside: Vec<Lit> = (0..af.argument_count())
            .filter(|&x| !maximal.contains(&x) && !af.attacks(x, x))
            .map(Lit::In)
            .collect();
        guesses.add_clause(&outside);
    }
    if verbose {
        eprintln!("[ds_pr] skeptically accepted after {round} rounds");
    }
    None
}

/// Whether `set` is a preferred extension of `af`: complete, and no
/// complete extension contains it and more
pub fn is_preferred(af: &AF, set: &HashSet<usize>) -> bool {
    if !af.is_complete(set) {
        return false;
    }
    let candidates = could_join(af, set);
    if candidates.is_empty() {
        return true;
    }
    let mut solver = Solver::new(af, Semantics::Complete, false);
    solver.add_clause(&candidates);
    let mut assumptions: Vec<usize> = set.iter().copied().collect();
    assumptions.sort_unstable();
    solver.solve(&assumptions).is_none()
}

/// `In(a)` for every argument `a` that a conflict-free superset of `set`
/// could add: not in `set`, not attacking itself, and neither attacking
/// nor attacked by a member of `set`. A complete extension strictly
/// containing a complete extension `set` contains at least one of them.
fn could_join(af: &AF, set: &HashSet<usize>) -> Vec<Lit> {
    (0..af.argument_count())
        .filter(|&a| !set.contains(&a) && !af.attacks(a, a) && !af.attacks_set(a, set) && !af.attacked_by_set(a, set))
        .map(Lit::In)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algorithms::random_af::{layered, random_af, Rng};

    /// Every preferred extension of `af`, by brute force: the complete
    /// extensions no other complete extension strictly contains
    fn preferred_extensions(af: &AF) -> Vec<HashSet<usize>> {
        let n = af.argument_count();
        let complete: Vec<HashSet<usize>> = (0..1u32 << n)
            .map(|bits| (0..n).filter(|&a| bits & (1 << a) != 0).collect::<HashSet<usize>>())
            .filter(|set| af.is_complete(set))
            .collect();
        complete.iter()
            .filter(|s| !complete.iter().any(|t| t.len() > s.len() && s.is_subset(t)))
            .cloned()
            .collect()
    }

    #[test]
    fn test_se_pr_matches_brute_force() {
        let mut rng = Rng::new(34);
        let (mut accepted, mut dropped) = (0, 0);
        for round in 0..1000 {
            let n = 2 + rng.below(11);
            let percent = [10, 20, 35, 50][rng.below(4)];
            let af = random_af(&mut rng, n, percent);
            let (found, a, d) = se_pr_counting(&af, false);
            assert!(preferred_extensions(&af).contains(&found), "round {round}: {found:?} is not preferred\n{af}");
            accepted += a;
            dropped += d;
        }
        assert!(accepted > 300 && dropped > 300, "too few steps: {accepted} components accepted, {dropped} dropped");
    }

    // Frameworks of several components, each with cycles, where the
    // components' remainders split up and are searched again
    #[test]
    fn test_se_pr_layered() {
        let mut rng = Rng::new(35);
        let (mut accepted, mut dropped, mut several) = (0, 0, 0);
        for round in 0..300 {
            let k = 2 + rng.below(5);
            let size = 3 + rng.below(8);
            let (inner, cross) = (5 + rng.below(30), 1 + rng.below(10));
            let af = layered(&mut rng, k, size, inner, cross);
            let (found, a, d) = se_pr_counting(&af, false);
            assert!(is_preferred(&af, &found), "round {round}: {found:?}\n{af}");
            if af.argument_count() <= 16 {
                assert!(preferred_extensions(&af).contains(&found), "round {round}: {found:?}\n{af}");
            }
            accepted += a;
            dropped += d;
            several += (a + d > k) as usize;
        }
        assert!(accepted > 200 && dropped > 200 && several > 50,
            "too few steps: {accepted} accepted, {dropped} dropped, {several} with remainders searched again");
    }

    #[test]
    fn test_ds_pr_matches_brute_force() {
        let mut rng = Rng::new(61);
        let (mut accepted, mut counterexamples, mut ruled_out) = (0, 0, 0);
        for round in 0..500 {
            let n = 2 + rng.below(10);
            let percent = [10, 20, 35, 50][rng.below(4)];
            let af = random_af(&mut rng, n, percent);
            let preferred = preferred_extensions(&af);
            for arg in 0..n {
                let expected = preferred.iter().all(|set| set.contains(&arg));
                match ds_pr(&af, arg, false) {
                    Some(counterexample) => {
                        assert!(!expected, "round {round}, arg {arg}: NO, but every preferred extension contains it\n{af}");
                        assert!(preferred.contains(&counterexample) && !counterexample.contains(&arg),
                            "round {round}, arg {arg}: {counterexample:?} is no counterexample\n{af}");
                        counterexamples += 1;
                    }
                    None => {
                        assert!(expected, "round {round}, arg {arg}: YES, but {:?} is preferred without it\n{af}",
                            preferred.iter().find(|s| !s.contains(&arg)));
                        accepted += 1;
                    }
                }
                // Cases needing a second round: some complete extension
                // without arg lies only below preferred ones with it
                let below_only = Solver::new(&af, Semantics::Complete, false).solve(&[]).unwrap();
                ruled_out += (!below_only.contains(&arg) && expected) as usize;
            }
        }
        assert!(accepted > 300 && counterexamples > 300 && ruled_out > 100,
            "too few cases: {accepted} accepted, {counterexamples} counterexamples, {ruled_out} with a guess ruled out");
    }

    // Frameworks of several components, where a guess is often ruled out
    // and the loop goes round more than once
    #[test]
    fn test_ds_pr_layered() {
        let mut rng = Rng::new(62);
        let mut answers = [0, 0];
        for round in 0..300 {
            // At most 15 arguments, for the brute force
            let k = 2 + rng.below(2);
            let size = 3 + rng.below(3);
            let (inner, cross) = (5 + rng.below(25), 2 + rng.below(10));
            let af = layered(&mut rng, k, size, inner, cross);
            let arg = rng.below(af.argument_count());
            let preferred = preferred_extensions(&af);
            let expected = preferred.iter().all(|set| set.contains(&arg));
            match ds_pr(&af, arg, false) {
                Some(counterexample) => {
                    assert!(!expected && preferred.contains(&counterexample) && !counterexample.contains(&arg),
                        "round {round}, arg {arg}: {counterexample:?}\n{af}");
                    answers[0] += 1;
                }
                None => {
                    assert!(expected, "round {round}, arg {arg}: YES wrongly\n{af}");
                    answers[1] += 1;
                }
            }
        }
        assert!(answers[0] > 50 && answers[1] > 50, "answers too one-sided: {answers:?}");
    }

    #[test]
    fn test_grow_to_preferred_matches_brute_force() {
        let mut rng = Rng::new(31);
        let mut grown = 0;
        for round in 0..600 {
            let n = 2 + rng.below(11);
            let percent = [10, 20, 35, 50][rng.below(4)];
            let af = random_af(&mut rng, n, percent);
            let preferred = preferred_extensions(&af);
            let found = grow_to_preferred(&af, false);
            assert!(preferred.contains(&found), "round {round}: {found:?} is not preferred\n{af}");
            let grounded = Solver::new(&af, Semantics::Complete, false).solve(&[]).unwrap();
            grown += (found != grounded) as usize;
        }
        assert!(grown > 200, "too few frameworks whose preferred extension is larger than the grounded one ({grown})");
    }

    #[test]
    fn test_is_preferred_matches_brute_force() {
        let mut rng = Rng::new(32);
        let (mut yes, mut no_complete) = (0, 0);
        for round in 0..400 {
            let n = 2 + rng.below(10);
            let percent = [10, 20, 35][rng.below(3)];
            let af = random_af(&mut rng, n, percent);
            let preferred = preferred_extensions(&af);
            for bits in 0..1u32 << n {
                let set: HashSet<usize> = (0..n).filter(|&a| bits & (1 << a) != 0).collect();
                let expected = preferred.contains(&set);
                assert_eq!(is_preferred(&af, &set), expected, "round {round}: {set:?}\n{af}");
                yes += expected as usize;
                no_complete += (!expected && af.is_complete(&set)) as usize;
            }
        }
        assert!(yes > 400 && no_complete > 100, "too few cases: {yes} preferred, {no_complete} complete but not preferred");
    }

    // On frameworks of several components the growing takes several
    // rounds, with learned clauses carried from round to round
    #[test]
    fn test_grow_to_preferred_layered() {
        let mut rng = Rng::new(33);
        for round in 0..200 {
            let k = 2 + rng.below(4);
            let size = 4 + rng.below(6);
            let (inner, cross) = (2 + rng.below(9), 1 + rng.below(6));
            let af = layered(&mut rng, k, size, inner, cross);
            let found = grow_to_preferred(&af, false);
            assert!(is_preferred(&af, &found), "round {round}: {found:?}\n{af}");
            if af.argument_count() <= 16 {
                assert!(preferred_extensions(&af).contains(&found), "round {round}: {found:?}\n{af}");
            }
        }
    }
}
