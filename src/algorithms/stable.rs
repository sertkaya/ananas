//! Stable semantics: DC-ST, DS-ST and SE-ST.

use std::collections::HashSet;
use crate::af::AF;
use crate::algorithms::lit::{Lit, Semantics};
use crate::algorithms::search::{Order, Outcome, Solver};

/// Decide DC-ST: is `arg` credulously accepted with respect to the stable
/// semantics? Returns a stable extension of `af` containing `arg` if one
/// exists, `None` otherwise. If `verbose`, prints search diagnostics to
/// stderr.
pub fn dc_st(af: &AF, arg: usize, verbose: bool) -> Option<HashSet<usize>> {
    stable(af, &[arg], verbose, "dc_st")
}

/// Decide DS-ST: is `arg` skeptically accepted with respect to the stable
/// semantics, in every stable extension of `af`? Returns a stable extension
/// without `arg` if there is one -- the answer NO, with its counterexample
/// -- and `None` if there is none, also when `af` has no stable extension
/// at all. One search, kept from `arg` by the clause `Out(arg)` and
/// deciding `arg`'s cone first, as DC-ST does. If `verbose`, prints search
/// diagnostics to stderr.
pub fn ds_st(af: &AF, arg: usize, verbose: bool) -> Option<HashSet<usize>> {
    let mut search = Solver::new(af, Semantics::Stable, verbose);
    search.focus(&[arg]);
    search.add_clause(&[Lit::Out(arg)]);
    let answer = search.solve(&[]);
    if verbose {
        eprintln!("[ds_st stats] {}", search.stats());
    }
    answer
}

/// Solve SE-ST: return some stable extension of `af`, or `None` if it has
/// none. If `verbose`, prints search diagnostics to stderr.
pub fn se_st(af: &AF, verbose: bool) -> Option<HashSet<usize>> {
    stable(af, &[], verbose, "se_st")
}

/// The environment variable that, when set, brings back the portfolio of
/// both orders in place of the topological search alone
pub const PORTFOLIO: &str = "ANANAS_PORTFOLIO";

/// Find a stable extension containing `assumptions` with the topological
/// search alone or, if `PORTFOLIO` is set, with the portfolio. The
/// portfolio paid off only where the activity order happens to be much
/// faster, and which queries those are changed when the frameworks were
/// renumbered at random. On the whole of ICCMA'25 and ICCMA'23, DC-ST and
/// SE-ST, the topological search alone solved one query fewer (1244 of
/// 2604), with 1.8% less PAR2 and 4-34% less time on the queries both
/// solved: the portfolio spends half its turns on the losing search.
fn stable(af: &AF, assumptions: &[usize], verbose: bool, name: &str) -> Option<HashSet<usize>> {
    if std::env::var_os(PORTFOLIO).is_some() {
        portfolio(af, assumptions, SLICE, Order::Topological, verbose, name).answer
    } else {
        alone(af, assumptions, Order::Topological, verbose, name)
    }
}

/// Find a stable extension containing `assumptions` with one search in
/// the given order
fn alone(af: &AF, assumptions: &[usize], order: Order, verbose: bool, name: &str) -> Option<HashSet<usize>> {
    let mut search = Solver::with_order(af, Semantics::Stable, verbose, order);
    let answer = search.solve(assumptions);
    if verbose {
        eprintln!("[{name}] the {order:?} search alone");
        eprintln!("[{name} stats] {}", search.stats());
    }
    answer
}

// The propagation work each search of the portfolio gets per turn, about
// a tenth of a second
const SLICE: usize = 50_000_000;
// With a strongly connected component this large a share of the
// framework, the topological order is the activity order, and the
// portfolio would run the same search twice
const ONE_COMPONENT: f64 = 0.9;

/// What the portfolio found, and how
#[cfg_attr(not(test), allow(dead_code))] // how is for the tests
struct Portfolio {
    answer: Option<HashSet<usize>>,
    // The order of the search that answered
    winner: Order,
    // Whether the second search was dropped as a duplicate of the first
    duplicate: bool,
}

/// Whether two searches have made the same decisions so far, and so,
/// being deterministic, are in the same state
fn coincide(a: &Solver, b: &Solver) -> bool {
    a.trace() == b.trace() && a.stats().decisions == b.stats().decisions
}

/// Find a stable extension containing `assumptions` with two searches
/// taking turns in one thread: one deciding in topological order, one by
/// activity alone. Neither order wins everywhere -- building an extension
/// component by component wants the first, refuting a contradiction deep
/// in the framework the second -- and mixing them in one search spoiled
/// both. As separate searches, each with its own clauses, activities and
/// phases, resumed where it stopped, the pair costs at most about twice
/// the faster one. Since twice the faster one was more, over the whole
/// benchmarks, than the topological search alone, it runs only with
/// `PORTFOLIO` set (see `stable`); it stays for comparison and for a
/// variant with one thread per order.
///
/// The search in order `first` takes the first turn, so that queries it
/// settles within one turn never start the other one; `stable` starts
/// with the topological search. Each turn gets `slice` units of
/// propagation work: work, not conflicts, because a conflict can cost one
/// order twice what it costs the other. A search suspended at the end of
/// its turn resumes exactly where it stopped, so switching costs nothing,
/// and equal slices keep the total at about twice the faster search.
/// (Doubling slices, the usual schedule when switching costs a restart,
/// let the second search finish only after the first had spent up to
/// twice its time again: 3.1 times the activity search alone on
/// crusti_200_0.1_127_15 DC-ST.) (st_542 SE-ST, one component holding 94% of the
/// arguments, ran the identical search twice and timed out at 900s
/// instead of 62s; so a framework that is essentially one component gets
/// a single search.) The two orders can also coincide on frameworks of
/// several components: the activity order starts with all activities
/// tied, broken by argument id, and if the lowest ids lie in the first
/// component its conflicts keep it there. Two searches that made the same
/// decisions in their first turns are taken for the same search, and the
/// second is dropped. They can still part later, but rarely: of the
/// SE-ST and DC-ST queries of ICCMA'25 and ICCMA'23 whose searches were
/// alike after the first round, 16 ran the same search twice to the end
/// and one (crusti_g2io_200_0.1_127_46 DC-ST, ICCMA'23) parted in round
/// 18, where the search kept answered anyway; all other searches
/// differed after the first round.
fn portfolio(
    af: &AF,
    assumptions: &[usize],
    slice: usize,
    first: Order,
    verbose: bool,
    name: &str,
) -> Portfolio {
    let orders = match first {
        Order::Topological => [Order::Topological, Order::Activity],
        Order::Activity => [Order::Activity, Order::Topological],
    };
    let mut topological = Solver::with_order(af, Semantics::Stable, verbose, Order::Topological);
    if topological.largest_component_share() >= ONE_COMPONENT {
        let answer = topological.solve(assumptions);
        if verbose {
            eprintln!("[{name} portfolio] one component, a single search");
            eprintln!("[{name} stats] {}", topological.stats());
        }
        return Portfolio { answer, winner: Order::Topological, duplicate: false };
    }
    // The other search is only made once the first has had a turn
    let mut searches: [Option<Solver>; 2] = match first {
        Order::Topological => [Some(topological), None],
        Order::Activity => [None, Some(topological)],
    };
    let mut round = 0;
    let mut duplicate = false;
    let (answer, winner) = 'rounds: loop {
        for (i, order) in orders.into_iter().enumerate() {
            if duplicate && i == 1 {
                break;
            }
            let search = searches[i].get_or_insert_with(|| Solver::with_order(af, Semantics::Stable, verbose, order));
            match search.solve_limited(assumptions, slice) {
                Outcome::Extension(extension) => break 'rounds (Some(extension), order),
                Outcome::NoExtension => break 'rounds (None, order),
                Outcome::Unknown => {}
            }
        }
        round += 1;
        if round == 1 {
            let [Some(a), Some(b)] = &searches else { unreachable!("both searches have had a turn") };
            if coincide(a, b) {
                duplicate = true;
                searches[1] = None;
                if verbose {
                    eprintln!("[{name} portfolio] the searches coincide, the {:?} one goes on alone", orders[0]);
                }
            }
        }
    };
    if verbose {
        eprintln!("[{name} portfolio] answered by the {winner:?} search");
        for (order, search) in orders.iter().zip(&searches) {
            if let Some(search) = search {
                eprintln!("[{name} stats, {order:?}] {}", search.stats());
            }
        }
    }
    Portfolio { answer, winner, duplicate }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algorithms::random_af::{layered, random_af, Rng};

    /// Every stable extension of `af`, by brute force
    fn stable_extensions(af: &AF) -> Vec<HashSet<usize>> {
        let n = af.argument_count();
        (0..1u32 << n)
            .map(|bits| (0..n).filter(|&a| bits & (1 << a) != 0).collect())
            .filter(|set| af.is_stable(set))
            .collect()
    }

    #[test]
    fn test_ds_st_matches_brute_force() {
        let mut rng = Rng::new(51);
        let (mut accepted, mut counterexamples, mut none_stable) = (0, 0, 0);
        for round in 0..600 {
            let n = 2 + rng.below(9);
            let percent = [10, 20, 35, 50][rng.below(4)];
            let mut af = random_af(&mut rng, n, percent);
            if rng.below(2) == 1 {
                af = paired(af);
            }
            let stable = stable_extensions(&af);
            none_stable += stable.is_empty() as usize;
            for arg in 0..n {
                let expected = stable.iter().all(|set| set.contains(&arg));
                match ds_st(&af, arg, false) {
                    Some(counterexample) => {
                        assert!(!expected, "round {round}, arg {arg}: NO, but every stable extension contains it\n{af}");
                        assert!(af.is_stable(&counterexample) && !counterexample.contains(&arg),
                            "round {round}, arg {arg}: {counterexample:?} is no counterexample\n{af}");
                        counterexamples += 1;
                    }
                    None => {
                        assert!(expected, "round {round}, arg {arg}: YES, but {:?} is stable without it\n{af}",
                            stable.iter().find(|s| !s.contains(&arg)));
                        accepted += 1;
                    }
                }
            }
        }
        assert!(accepted > 300 && counterexamples > 300 && none_stable > 50,
            "too few cases: {accepted} accepted, {counterexamples} counterexamples, {none_stable} without stable extensions");
    }

    // On layered frameworks the cone of the query comes first; the answers
    // agree with DC-ST and SE-ST: arg is skeptically accepted exactly when
    // no stable extension leaves it out
    #[test]
    fn test_ds_st_layered() {
        let mut rng = Rng::new(52);
        let mut answers = [0, 0];
        for round in 0..300 {
            let k = 2 + rng.below(5);
            let size = 4 + rng.below(8);
            let (inner, cross) = (4 + rng.below(12), 2 + rng.below(8));
            let af = paired(layered(&mut rng, k, size, inner, cross));
            let arg = rng.below(af.argument_count());
            match ds_st(&af, arg, false) {
                Some(counterexample) => {
                    assert!(af.is_stable(&counterexample) && !counterexample.contains(&arg), "round {round}\n{af}");
                    answers[0] += 1;
                }
                None => {
                    // Every stable extension contains arg: none attacks it
                    if let Some(extension) = se_st(&af, false) {
                        assert!(extension.contains(&arg), "round {round}: YES, but {extension:?} leaves {arg} out\n{af}");
                    }
                    for b in af.attackers(arg) {
                        assert!(dc_st(&af, *b, false).is_none(), "round {round}: attacker {b} of {arg} is credulously accepted\n{af}");
                    }
                    answers[1] += 1;
                }
            }
        }
        assert!(answers[0] > 50 && answers[1] > 50, "answers too one-sided: {answers:?}");
    }

    #[test]
    fn test_dc_st_even_cycle() {
        // 0 <-> 1: both {0} and {1} are stable
        let mut af = AF::new(2);
        af.add_attack(0, 1);
        af.add_attack(1, 0);
        assert_eq!(dc_st(&af, 0, false), Some(HashSet::from([0])));
        assert_eq!(dc_st(&af, 1, false), Some(HashSet::from([1])));
    }

    #[test]
    fn test_dc_st_odd_cycle_blocks_stability() {
        // 0 is unattacked, so it is in every complete extension, but the odd
        // cycle 1 -> 2 -> 3 -> 1 leaves no way to attack every outsider
        let mut af = AF::new(4);
        af.add_attack(1, 2);
        af.add_attack(2, 3);
        af.add_attack(3, 1);
        assert!(dc_st(&af, 0, false).is_none());
        assert!(se_st(&af, false).is_none());
    }

    // dc_st and se_st agree with brute force on random small frameworks:
    // dc_st answers YES exactly when some stable extension contains the
    // argument, se_st exactly when there is one at all, and what either
    // returns is stable.
    #[test]
    fn test_stable_matches_brute_force() {
        let mut rng = Rng::new(8);
        let mut yes = 0;
        for round in 0..600 {
            let n = 2 + rng.below(9);
            let percent = [10, 20, 35, 50][rng.below(4)];
            let af = random_af(&mut rng, n, percent);
            let stable = stable_extensions(&af);
            match se_st(&af, false) {
                Some(extension) => {
                    assert!(af.is_stable(&extension), "round {round}: {extension:?} is not stable\n{af}");
                    yes += 1;
                }
                None => assert!(stable.is_empty(), "round {round}: NO, but {:?} is stable\n{af}", stable[0]),
            }
            for arg in 0..n {
                let expected = stable.iter().any(|set| set.contains(&arg));
                match dc_st(&af, arg, false) {
                    Some(extension) => {
                        assert!(expected, "round {round}, arg {arg}: YES, but no stable extension contains it\n{af}");
                        assert!(extension.contains(&arg) && af.is_stable(&extension),
                            "round {round}, arg {arg}: returned {extension:?}, not a stable extension containing it\n{af}");
                    }
                    None => assert!(!expected, "round {round}, arg {arg}: NO, but a stable extension contains it\n{af}"),
                }
            }
        }
        assert!(yes > 100, "too few frameworks with a stable extension ({yes})");
    }

    /// `af` with its arguments paired up in mutual attacks, 0 <-> 1,
    /// 2 <-> 3, ..., which keeps stable extensions common
    fn paired(mut af: AF) -> AF {
        let n = af.argument_count();
        for a in (0..n.saturating_sub(1)).step_by(2) {
            af.add_attack(a, a + 1);
            af.add_attack(a + 1, a);
        }
        af
    }

    // A single search, in either order, agrees with brute force
    #[test]
    fn test_alone_matches_brute_force() {
        let mut rng = Rng::new(23);
        let mut yes = 0;
        for round in 0..300 {
            let n = 4 + rng.below(9);
            let percent = [10, 20, 35][rng.below(3)];
            let mut af = random_af(&mut rng, n, percent);
            if rng.below(2) == 1 {
                af = paired(af);
            }
            let stable = stable_extensions(&af);
            for query in std::iter::once(None).chain((0..n).map(Some)) {
                let assumptions: Vec<usize> = query.into_iter().collect();
                let expected = stable.iter().any(|set| assumptions.iter().all(|a| set.contains(a)));
                for order in [Order::Topological, Order::Activity] {
                    match alone(&af, &assumptions, order, false, "test") {
                        Some(extension) => {
                            assert!(expected, "round {round}, {assumptions:?}, {order:?}: YES wrongly\n{af}");
                            assert!(assumptions.iter().all(|a| extension.contains(a)) && af.is_stable(&extension),
                                "round {round}, {assumptions:?}, {order:?}: {extension:?}\n{af}");
                            yes += 1;
                        }
                        None => assert!(!expected, "round {round}, {assumptions:?}, {order:?}: NO wrongly\n{af}"),
                    }
                }
            }
        }
        assert!(yes > 500, "too few YES answers ({yes})");
    }

    // The portfolio with slices of a conflict or two agrees with brute
    // force. On frameworks this small almost every conflict learns a unit,
    // so slices rarely run out; the next test is where they do.
    #[test]
    fn test_portfolio_matches_brute_force() {
        let mut rng = Rng::new(13);
        for round in 0..300 {
            let n = 4 + rng.below(9);
            let percent = [10, 20, 35][rng.below(3)];
            let mut af = random_af(&mut rng, n, percent);
            if rng.below(2) == 1 {
                af = paired(af);
            }
            let stable = stable_extensions(&af);
            let slice = 1 + rng.below(2);
            for query in std::iter::once(None).chain((0..n).map(Some)) {
                let assumptions: Vec<usize> = query.into_iter().collect();
                let expected = stable.iter().any(|set| assumptions.iter().all(|a| set.contains(a)));
                let first = [Order::Topological, Order::Activity][rng.below(2)];
                match portfolio(&af, &assumptions, slice, first, false, "test").answer {
                    Some(extension) => {
                        assert!(expected, "round {round}, {assumptions:?}: YES wrongly\n{af}");
                        assert!(assumptions.iter().all(|a| extension.contains(a)) && af.is_stable(&extension),
                            "round {round}, {assumptions:?}: {extension:?}\n{af}");
                    }
                    None => assert!(!expected, "round {round}, {assumptions:?}: NO wrongly\n{af}"),
                }
            }
        }
    }

    // On frameworks of several components, with slices of a few
    // conflicts, the two searches hand over to each other, each resuming
    // where it stopped. Whichever search starts, and whichever answers, the
    // portfolio agrees with a single search run to the end, and what it
    // returns is stable. On frameworks this small the first search usually
    // answers -- it wins ties within a round -- so the first one is chosen
    // at random, and the second answers often enough only over many
    // queries.
    #[test]
    fn test_portfolio_keeps_answers() {
        let mut rng = Rng::new(15);
        let mut won = [0, 0];
        let mut second_answered = 0;
        let mut answers = [0, 0];
        for round in 0..600 {
            let k = 4 + rng.below(5);
            let size = 15 + rng.below(16);
            let (inner, cross) = (4 + rng.below(9), 2 + rng.below(7));
            let af = paired(layered(&mut rng, k, size, inner, cross));
            let query = rng.below(k * size);
            for assumptions in [vec![], vec![query]] {
                let expected = Solver::new(&af, Semantics::Stable, false).solve(&assumptions);
                let first = [Order::Topological, Order::Activity][rng.below(2)];
                let Portfolio { answer, winner: order, .. } = portfolio(&af, &assumptions, 1 + rng.below(3), first, false, "test");
                won[(order == Order::Activity) as usize] += 1;
                second_answered += (order != first) as usize;
                assert_eq!(answer.is_some(), expected.is_some(),
                    "round {round}, {assumptions:?}: {answer:?} vs {expected:?}\n{af}");
                if let Some(extension) = &answer {
                    assert!(assumptions.iter().all(|a| extension.contains(a)) && af.is_stable(extension),
                        "round {round}, {assumptions:?}: {extension:?}\n{af}");
                    answers[0] += 1;
                } else {
                    answers[1] += 1;
                }
            }
        }
        assert!(won[0] > 200 && won[1] > 200, "one search hardly ever answers: {won:?}");
        assert!(second_answered > 40, "the second search rarely answers ({second_answered})");
        assert!(answers[0] > 200 && answers[1] > 100, "answers too one-sided: {answers:?}");
    }

    // The portfolio drops the second search exactly when, run alone for
    // a turn each, the two orders make the same decisions. Layered
    // frameworks number their components in topological order, so the
    // activity order, its ties broken by id, often starts out as the
    // topological one does.
    #[test]
    fn test_portfolio_drops_only_duplicates() {
        let mut rng = Rng::new(21);
        let mut kept = 0;
        let mut dropped = 0;
        for round in 0..400 {
            let k = 2 + rng.below(4);
            let size = 15 + rng.below(16);
            let (inner, cross) = (4 + rng.below(9), 2 + rng.below(7));
            let af = paired(layered(&mut rng, k, size, inner, cross));
            let query = rng.below(k * size);
            for assumptions in [vec![], vec![query]] {
                let first = [Order::Topological, Order::Activity][rng.below(2)];
                let slice = 20 + rng.below(200);
                let found = portfolio(&af, &assumptions, slice, first, false, "test");
                let turns = [Order::Topological, Order::Activity].map(|order| {
                    let mut search = Solver::with_order(&af, Semantics::Stable, false, order);
                    let outcome = search.solve_limited(&assumptions, slice);
                    (matches!(outcome, Outcome::Unknown), search.decisions().to_vec())
                });
                let single = Solver::with_order(&af, Semantics::Stable, false, Order::Topological)
                    .largest_component_share() >= ONE_COMPONENT;
                if single || !(turns[0].0 && turns[1].0) {
                    // A single search, or answered within the first round
                    assert!(!found.duplicate, "round {round}, {assumptions:?}");
                    continue;
                }
                let same = turns[0].1 == turns[1].1;
                assert_eq!(found.duplicate, same, "round {round}, {assumptions:?}: {:?} vs {:?}\n{af}",
                    turns[0].1, turns[1].1);
                if same { dropped += 1 } else { kept += 1 }
            }
        }
        assert!(dropped > 50 && kept > 50, "dropped {dropped}, kept {kept}");
    }
}
