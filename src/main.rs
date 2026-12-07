use clap::{Parser, ValueEnum};
use std::fs::File;
use execution_time::ExecutionTime;

mod af;
mod algorithms;
mod io;

use std::collections::HashSet;
use crate::algorithms::complete::dc_co;
use crate::algorithms::preferred::{ds_pr, is_preferred, se_pr};
use crate::algorithms::stable::{dc_st, ds_st, se_st};
use crate::io::af_parser::read_af;

#[derive(Clone, Copy, ValueEnum)]
enum Problem {
    #[value(name = "DC-CO")]
    DcCo,
    #[value(name = "DC-ST")]
    DcSt,
    #[value(name = "DS-PR")]
    DsPr,
    #[value(name = "DS-ST")]
    DsSt,
    #[value(name = "SE-ST")]
    SeSt,
    #[value(name = "SE-PR")]
    SePr,
    /// Verify that a given extension is complete
    #[value(name = "VE-CO")]
    VeCo,
    /// Verify that a given extension is stable
    #[value(name = "VE-ST")]
    VeSt,
    /// Verify that a given extension is preferred
    #[value(name = "VE-PR")]
    VePr,
}

#[derive(Parser)]
struct Params {
    /// Path to the input argumentation framework
    #[arg(short = 'i', long = "input", value_name = "FILE")]
    input_file: std::path::PathBuf,

    /// The reasoning problem to solve
    #[arg(short = 'p', long = "problem", value_enum)]
    problem: Problem,

    /// The argument to decide credulous acceptance for (1-indexed, as in
    /// the input file); required for DC-CO, DC-ST, DS-PR and DS-ST
    #[arg(
        short = 'a',
        long = "argument",
        required_if_eq("problem", "DC-CO"),
        required_if_eq("problem", "DC-ST"),
        required_if_eq("problem", "DS-PR"),
        required_if_eq("problem", "DS-ST")
    )]
    argument: Option<usize>,

    /// Path to a file containing the extension to verify, in ICCMA solver
    /// output format: a first line "YES", then a second line "w " followed
    /// by a blank-separated list of argument ids (1-indexed, as in the
    /// input file); required for VE-CO, VE-ST and VE-PR
    #[arg(
        short = 'e',
        long = "extension",
        value_name = "FILE",
        required_if_eq("problem", "VE-CO"),
        required_if_eq("problem", "VE-ST"),
        required_if_eq("problem", "VE-PR")
    )]
    extension: Option<std::path::PathBuf>,

    /// Print search diagnostics (decisions, conflicts, learned clauses) to
    /// stderr as the solver runs
    #[arg(short = 'v', long = "verbose")]
    verbose: bool,
}

/// Print an extension in ICCMA format -- "YES" and a line "w" with its
/// arguments, 1-indexed -- or "NO" if there is none
fn print_extension(extension: Option<HashSet<usize>>) {
    match extension {
        Some(extension) => {
            println!("YES");
            println!("{}", witness_line(extension));
        }
        None => println!("NO"),
    }
}

/// Print the answer to a skeptical problem in ICCMA format: "NO" and a
/// line "w" with a counterexample, an extension without the argument, or
/// "YES" if there is none
fn print_counterexample(counterexample: Option<HashSet<usize>>) {
    match counterexample {
        Some(extension) => {
            println!("NO");
            println!("{}", witness_line(extension));
        }
        None => println!("YES"),
    }
}

/// "w" and the arguments of `extension`, 1-indexed and in increasing order
fn witness_line(extension: HashSet<usize>) -> String {
    let mut extension: Vec<usize> = extension.into_iter().map(|a| a + 1).collect();
    extension.sort_unstable();
    let ids: Vec<String> = extension.iter().map(|a| a.to_string()).collect();
    format!("w {}", ids.join(" "))
}

fn main() -> std::io::Result<()> {
    let params = Params::parse();
    let input_af = File::open(params.input_file)?;

    // Start the timer
    let timer = ExecutionTime::start();
    let af = read_af(input_af);
    if params.verbose {
        println!("Parsing time: {}", timer.get_elapsed_time());
    }

    match params.problem {
        Problem::DsPr | Problem::DsSt => {
            let argument = match params.argument {
                Some(0) | None => panic!("Argument id must be >= 1"),
                Some(arg) => arg - 1,
            };
            let solve_timer = ExecutionTime::start();
            let result = match params.problem {
                Problem::DsPr => ds_pr(&af, argument, params.verbose),
                Problem::DsSt => ds_st(&af, argument, params.verbose),
                _ => unreachable!(),
            };
            if params.verbose {
                println!("Solving time: {}", solve_timer.get_elapsed_time());
            }
            print_counterexample(result);
        }
        Problem::DcCo | Problem::DcSt | Problem::SeSt => {
            let argument = params.argument.map(|arg| {
                if arg == 0 {
                    panic!("Argument id must be >= 1");
                }
                arg - 1
            });
            let solve_timer = ExecutionTime::start();
            let result = match params.problem {
                Problem::DcCo => dc_co(&af, argument.unwrap(), params.verbose),
                Problem::DcSt => dc_st(&af, argument.unwrap(), params.verbose),
                Problem::SeSt => se_st(&af, params.verbose),
                _ => unreachable!(),
            };
            if params.verbose {
                println!("Solving time: {}", solve_timer.get_elapsed_time());
            }
            print_extension(result);
        }
        Problem::SePr => {
            let solve_timer = ExecutionTime::start();
            let result = se_pr(&af, params.verbose);
            if params.verbose {
                println!("Solving time: {}", solve_timer.get_elapsed_time());
            }
            print_extension(Some(result));
        }
        Problem::VeCo | Problem::VeSt | Problem::VePr => {
            let extension_file = params.extension.unwrap();
            let content = std::fs::read_to_string(extension_file)?;
            let mut lines = content.lines();
            let first = lines
                .next()
                .expect("Extension file must have a first line \"YES\"");
            if first.trim() != "YES" {
                panic!("Extension file's first line must be \"YES\"");
            }
            let second = lines
                .next()
                .expect("Extension file must have a second line starting with \"w\"");
            let mut tokens = second.split_whitespace();
            if tokens.next() != Some("w") {
                panic!("Extension file's second line must start with \"w\"");
            }
            let mut set = HashSet::new();
            for token in tokens {
                let arg: usize = token
                    .parse()
                    .expect("Extension file's second line must contain whitespace-separated argument ids after \"w\"");
                if arg == 0 || arg > af.argument_count() {
                    panic!("Argument id must be between 1 and {}", af.argument_count());
                }
                set.insert(arg - 1);
            }
            let result = match params.problem {
                Problem::VeCo => af.is_complete(&set),
                Problem::VeSt => af.is_stable(&set),
                Problem::VePr => is_preferred(&af, &set),
                _ => unreachable!(),
            };
            println!("{}", if result { "YES" } else { "NO" });
        }
    }

    Ok(())
}
