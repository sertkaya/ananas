//! Complete semantics: DC-CO.

use std::collections::HashSet;
use crate::af::AF;
use crate::algorithms::lit::Semantics;
use crate::algorithms::search::Solver;

/// Decide DC-CO: is `arg` credulously accepted with respect to the complete
/// semantics? Returns a complete extension of `af` containing `arg` if one
/// exists, `None` otherwise. If `verbose`, prints search diagnostics
/// (decisions, conflicts, learned clauses) to stderr as it runs -- useful
/// for investigating slow instances.
///
/// Only the cone of `arg` is searched: `arg` and every argument with an
/// attack path to it. Nothing outside attacks the cone, and complete
/// semantics is directional -- the complete extensions of the cone are
/// exactly the restrictions of those of `af` -- so `arg` is accepted in
/// `af` if and only if it is in the cone. The search there is the same
/// search, decision for decision, as in all of `af`, without the
/// propagation into the rest (crusti_225_0.2_127_15: 93s in all of `af`,
/// 59s in its cone of 5% of the arguments). An extension of the cone is
/// admissible in `af`, and is completed to the least complete extension of
/// `af` containing it.
pub fn dc_co(af: &AF, arg: usize, verbose: bool) -> Option<HashSet<usize>> {
    dc_co_with(af, arg, verbose, CONE_SHARE).0
}

// A cone holding this large a share of the arguments is searched in the
// framework itself, as a copy would save little
const CONE_SHARE: f64 = 0.9;

/// `dc_co`, searching in the cone if it holds less than `max_share` of the
/// arguments. Returns the answer and the search's numbers of decisions and
/// conflicts.
fn dc_co_with(af: &AF, arg: usize, verbose: bool, max_share: f64) -> (Option<HashSet<usize>>, (usize, usize)) {
    let cone = cone(af, arg);
    if cone.len() as f64 >= max_share * af.argument_count() as f64 {
        let mut solver = Solver::new(af, Semantics::Complete, verbose);
        let result = solver.solve(&[arg]);
        if verbose {
            eprintln!("[dc_co stats] {}", solver.stats());
        }
        let counts = (solver.stats().decisions, solver.stats().conflicts);
        return (result, counts);
    }
    let (sub, index) = restrict(af, &cone);
    let mut solver = Solver::new(&sub, Semantics::Complete, verbose);
    let result = solver.solve(&[index[arg]]);
    if verbose {
        eprintln!("[dc_co] searched the cone of {} of {} arguments", cone.len(), af.argument_count());
        eprintln!("[dc_co stats] {}", solver.stats());
    }
    let counts = (solver.stats().decisions, solver.stats().conflicts);
    let extension = result.map(|found| {
        let admissible: Vec<usize> = found.into_iter().map(|a| cone[a]).collect();
        least_complete_extension(af, &admissible)
    });
    (extension, counts)
}

/// `arg` and every argument with an attack path to it, in increasing order
fn cone(af: &AF, arg: usize) -> Vec<usize> {
    let mut in_cone = vec![false; af.argument_count()];
    in_cone[arg] = true;
    let mut stack = vec![arg];
    while let Some(v) = stack.pop() {
        for &u in af.attackers(v) {
            if !in_cone[u] {
                in_cone[u] = true;
                stack.push(u);
            }
        }
    }
    (0..af.argument_count()).filter(|&a| in_cone[a]).collect()
}

/// `af` restricted to `args`, a set nothing outside attacks, given in
/// increasing order and numbered in that order; and the new number of each
/// argument of `af` (meaningless outside `args`). Keeping the order keeps
/// every tie-break of the search the same.
fn restrict(af: &AF, args: &[usize]) -> (AF, Vec<usize>) {
    let mut index = vec![usize::MAX; af.argument_count()];
    for (i, &a) in args.iter().enumerate() {
        index[a] = i;
    }
    let mut sub = AF::new(args.len());
    for (i, &c) in args.iter().enumerate() {
        // All of `c`'s attackers are in `args`
        for &b in af.attackers(c) {
            sub.add_attack(index[b], i);
        }
    }
    (sub, index)
}

/// The least complete extension of `af` containing `admissible`: the
/// closure adds every argument the set defends until nothing more is
/// defended. An admissible set attacks every attacker of its members, so
/// no argument ever needs a defender and no decision is made.
fn least_complete_extension(af: &AF, admissible: &[usize]) -> HashSet<usize> {
    Solver::new(af, Semantics::Complete, false)
        .solve(admissible)
        .expect("an admissible set is contained in a complete extension")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algorithms::random_af::{layered, random_af, Rng};

    #[test]
    fn test_dc_co_trivial() {
        // 0 has no attackers, so it's unconditionally in -- resolved at the
        // root, no search needed.
        let af = AF::new(1);
        let extension = dc_co(&af, 0, false).expect("0 has no attackers, must be accepted");
        assert!(extension.contains(&0));
    }

    #[test]
    fn test_dc_co_none() {
        // Odd cycle 0 -> 1 -> 2 -> 0: no complete extension can contain 0.
        let mut af = AF::new(3);
        af.add_attack(0, 1);
        af.add_attack(1, 2);
        af.add_attack(2, 0);
        assert!(dc_co(&af, 0, false).is_none());
    }

    #[test]
    fn test_dc_co_branching() {
        // 1 attacks 0 (our target); 2 and 3 both attack 1 and mutually
        // attack each other, so neither is unconditionally in -- the search
        // must pick one of them as a hypothesis to defeat 1.
        let mut af = AF::new(4);
        af.add_attack(1, 0);
        af.add_attack(2, 1);
        af.add_attack(3, 1);
        af.add_attack(2, 3);
        af.add_attack(3, 2);

        let extension = dc_co(&af, 0, false).expect("1 can be defeated by either 2 or 3");
        assert!(extension.contains(&0));
        assert!(extension.contains(&2) || extension.contains(&3));
        assert!(!(extension.contains(&2) && extension.contains(&3)));
    }

    // dc_co agrees with brute force on random small frameworks: it answers
    // YES exactly when some complete extension contains the argument, and
    // the extension it returns is complete and contains it.
    #[test]
    fn test_dc_co_matches_brute_force() {
        let mut rng = Rng::new(2);
        for round in 0..400 {
            let n = 2 + rng.below(9);
            let percent = [10, 20, 35, 50][rng.below(4)];
            let af = random_af(&mut rng, n, percent);
            let complete: Vec<HashSet<usize>> = (0..1u32 << n)
                .map(|bits| (0..n).filter(|&a| bits & (1 << a) != 0).collect())
                .filter(|set| af.is_complete(set))
                .collect();
            for arg in 0..n {
                let expected = complete.iter().any(|set| set.contains(&arg));
                // As decided, always in the cone, and never in the cone
                for answer in [dc_co(&af, arg, false), dc_co_with(&af, arg, false, 1.1).0, dc_co_with(&af, arg, false, 0.0).0] {
                    match answer {
                        Some(extension) => {
                            assert!(expected, "round {round}, arg {arg}: YES, but no complete extension contains it\n{af}");
                            assert!(extension.contains(&arg) && af.is_complete(&extension),
                                "round {round}, arg {arg}: returned {extension:?}, not a complete extension containing it\n{af}");
                        }
                        None => assert!(!expected, "round {round}, arg {arg}: NO, but a complete extension contains it\n{af}"),
                    }
                }
            }
        }
    }

    // Searching in the cone is the same search as in the whole framework,
    // decision for decision and conflict for conflict, on frameworks whose
    // components come in layers, so that cones are often small; and its
    // witness is a complete extension of the whole framework.
    #[test]
    fn test_cone_is_the_same_search() {
        let mut rng = Rng::new(16);
        let mut smaller = 0;
        let mut answers = [0, 0];
        for round in 0..300 {
            let k = 3 + rng.below(6);
            let size = 6 + rng.below(15);
            let (inner, cross) = (5 + rng.below(20), 1 + rng.below(6));
            let af = layered(&mut rng, k, size, inner, cross);
            let arg = rng.below(k * size);
            smaller += (cone(&af, arg).len() < k * size) as usize;
            let (whole, whole_counts) = dc_co_with(&af, arg, false, 0.0);
            let (in_cone, cone_counts) = dc_co_with(&af, arg, false, 1.1);
            assert_eq!(whole.is_some(), in_cone.is_some(), "round {round}, arg {arg}\n{af}");
            assert_eq!(whole_counts, cone_counts, "round {round}, arg {arg}: a different search\n{af}");
            if let Some(extension) = &in_cone {
                assert!(extension.contains(&arg) && af.is_complete(extension), "round {round}: {extension:?}\n{af}");
            }
            answers[in_cone.is_some() as usize] += 1;
        }
        assert!(smaller > 200, "cones too rarely smaller than the framework ({smaller})");
        assert!(answers[0] > 30 && answers[1] > 30, "answers too one-sided: {answers:?}");
    }

    // The completion of an admissible set is the least complete extension
    // containing it, for every admissible set of small random frameworks.
    #[test]
    fn test_least_complete_extension() {
        let mut rng = Rng::new(17);
        for round in 0..300 {
            let n = 2 + rng.below(9);
            let percent = [10, 20, 35, 50][rng.below(4)];
            let af = random_af(&mut rng, n, percent);
            let subsets: Vec<HashSet<usize>> = (0..1u32 << n)
                .map(|bits| (0..n).filter(|&a| bits & (1 << a) != 0).collect())
                .collect();
            let complete: Vec<&HashSet<usize>> = subsets.iter().filter(|set| af.is_complete(set)).collect();
            for admissible in subsets.iter().filter(|set| af.is_admissible(set)) {
                let seeds: Vec<usize> = admissible.iter().copied().collect();
                let least = least_complete_extension(&af, &seeds);
                assert!(af.is_complete(&least) && admissible.is_subset(&least),
                    "round {round}: {least:?} from {admissible:?}\n{af}");
                for other in complete.iter().filter(|other| admissible.is_subset(other)) {
                    assert!(least.is_subset(other), "round {round}: {least:?} is not below {other:?}\n{af}");
                }
            }
        }
    }
}
