use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{Read as _, Write as _};
use std::process::{Child, Command, Stdio};

use super::abstraction::opaque_clause;
use super::solver::{Reply, units};
use super::{Application, Checked, NARROW_STACK};
use crate::smt::constant;
use crate::smt::validate::{BITS, MEMORY};

/// Besides the resource limit, which the Horn engine does not always heed. A stopped
/// query leaves the equations' verdict, so the bound can only turn a proof into that.
pub(super) const HORN_SECONDS: u32 = 120;
pub(super) const HORN_MEGABYTES: u32 = 2048;

/// Horn clauses being solved by a z3 process of their own, which the bounds above stop.
pub(super) struct Asked {
    child: Child,
    written: bool,
}

impl Asked {
    pub(super) fn start(text: &str, rlimit: u64, seconds: u32) -> Option<Self> {
        let mut child = Command::new("z3")
            .args([
                "-in",
                "-smt2",
                &format!("-T:{seconds}"),
                &format!("-memory:{HORN_MEGABYTES}"),
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .ok()?;
        let written = child.stdin.take().map(|mut stdin| {
            write!(
                stdin,
                "(set-option :rlimit {rlimit})\n{text}\n(get-info :rlimit)"
            )
        });
        Some(Self {
            child,
            written: matches!(written, Some(Ok(()))),
        })
    }

    pub(super) fn finished(&mut self) -> bool {
        !matches!(self.child.try_wait(), Ok(None))
    }

    /// Whether the clauses are satisfiable, and the work z3 counted.
    pub(super) fn reply(mut self) -> (Reply, u64) {
        let mut printed = String::new();
        let read = self
            .child
            .stdout
            .take()
            .map(|mut stdout| stdout.read_to_string(&mut printed));
        if self.child.wait().is_err() || !matches!(read, Some(Ok(_))) {
            return (Reply::Unknown("z3 did not finish".to_owned()), 0);
        }
        if !self.written {
            return (
                Reply::Unknown("z3 stopped reading the clauses".to_owned()),
                0,
            );
        }
        let mut answer = printed.trim();
        let mut counted = 0;
        if let Some((before, last)) = answer.rsplit_once('\n').or(Some(("", answer)))
            && let Some(count) = units(last.trim())
        {
            counted = count;
            answer = before.trim();
        }
        let reply = match answer {
            "sat" => Reply::Sat(Vec::new()),
            "unsat" => Reply::Unsat,
            other => Reply::Unknown(other.to_owned()),
        };
        (reply, counted)
    }
}

impl Drop for Asked {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// One relation per block between the two sides' entry states, satisfiable when some
/// invariant keeps every obligation the equations left open from failing, and whether
/// exactly then: slow computations and those of unmodeled operations are values of their
/// own in the clauses, which then admit more states than the function reaches. A relation takes only what its block or
/// a later one still reads.
pub(super) fn horn(
    application: &Application,
    checked: &[Checked],
    registers: &[u16],
) -> (String, bool) {
    let position: BTreeMap<usize, usize> = checked
        .iter()
        .enumerate()
        .map(|(position, block)| (block.index, position))
        .collect();
    // Each argument a block's relation may take: its entry symbol, and
    // where it sits in an edge's exit states.
    let arguments: Vec<Vec<(String, usize)>> = checked
        .iter()
        .map(|block| {
            let mut all = Vec::new();
            for (side, prefix) in ["b", "a"].into_iter().enumerate() {
                for (number, &register) in registers.iter().enumerate() {
                    let name = block.shared[side]
                        .get(&register)
                        .cloned()
                        .unwrap_or_else(|| format!("{prefix}{register}"));
                    // A symbol registers share is the argument where it holds the register
                    // it is named after, whose entry value the first block starts with.
                    if name[1..] == register.to_string()
                        && all.iter().all(|(known, _)| *known != name)
                    {
                        all.push((name, side * registers.len() + number));
                    }
                }
            }
            all.push(("m".to_owned(), 2 * registers.len()));
            all
        })
        .collect();
    let entries = |block: usize, texts: &[&str]| -> BTreeSet<String> {
        let (_, free) = checked[block].run.script.reached(texts, true);
        arguments[block]
            .iter()
            .filter(|(name, _)| free.contains(name.as_str()))
            .map(|(name, _)| name.clone())
            .collect()
    };
    let mut needed: Vec<BTreeSet<String>> = checked
        .iter()
        .enumerate()
        .map(|(block, checked)| {
            let mut texts: Vec<&str> = checked
                .open
                .iter()
                .map(|&number| checked.run.obligations[number].1.as_str())
                .collect();
            texts.extend(checked.run.edges.iter().map(|edge| edge.path.as_str()));
            entries(block, &texts)
        })
        .collect();
    loop {
        let mut grew = false;
        for block in 0..checked.len() {
            for edge in &checked[block].run.edges {
                let target = position[&edge.target];
                let exits: Vec<&str> = arguments[target]
                    .iter()
                    .filter(|(name, _)| needed[target].contains(name))
                    .map(|(_, at)| edge.exit[*at].as_str())
                    .collect();
                for name in entries(block, &exits) {
                    grew |= needed[block].insert(name);
                }
            }
        }
        if !grew {
            break;
        }
    }
    let taken = |block: usize| -> Vec<&(String, usize)> {
        arguments[block]
            .iter()
            .filter(|(name, _)| needed[block].contains(name))
            .collect()
    };
    let relation = |block: usize, values: &[&str]| -> String {
        if values.is_empty() {
            format!("block{}", checked[block].index)
        } else {
            format!("(block{} {})", checked[block].index, values.join(" "))
        }
    };
    let sort = |name: &str| if name == "m" { MEMORY } else { BITS };

    let mut text = String::from("(set-logic HORN)\n");
    let mut clauses = String::new();
    let mut counts = false;
    for (block, checked_block) in checked.iter().enumerate() {
        let sorts: Vec<&str> = taken(block).iter().map(|(name, _)| sort(name)).collect();
        writeln!(
            text,
            "(declare-fun block{} ({}) Bool)",
            checked_block.index,
            sorts.join(" ")
        )
        .expect("writing to a String");
    }
    let first = position[&0];
    let start: Vec<String> = taken(first)
        .iter()
        .map(|(name, _)| {
            if name == "m" {
                return "m".to_owned();
            }
            let register = name[1..].parse().expect("a register's entry symbol");
            // No bit of a register is undefined where the function starts.
            if super::poison::is(register) {
                constant(0)
            } else {
                application.entry(register)
            }
        })
        .collect();
    let mut entered = BTreeSet::new();
    for name in taken(first)
        .iter()
        .map(|(name, _)| name)
        .filter(|name| *name != "m")
    {
        let index: u16 = name[1..].parse().expect("a register's entry symbol");
        if super::poison::is(index) {
            continue;
        }
        match application.entry_pairs.get(&index) {
            Some((low, high)) => entered.extend([*low, *high]),
            None => {
                entered.insert(index);
            }
        }
    }
    let names: Vec<String> = entered.iter().map(|index| format!("r{index}")).collect();
    let mut variables: BTreeSet<&str> = names.iter().map(String::as_str).collect();
    let mut bounds = application.entry_facts(entered.iter());
    if let Some(sp) = application.narrow_stack
        && variables.contains(format!("r{sp}").as_str())
    {
        bounds.push(format!(
            "(bvuge r{sp} {}) (bvule r{sp} {})",
            constant(NARROW_STACK.0),
            constant(NARROW_STACK.1)
        ));
    }
    if let Some((sp, alignment)) = application.entry_alignment
        && variables.contains(format!("r{sp}").as_str())
    {
        bounds.push(format!(
            "(= (bvand r{sp} {}) {})",
            constant(alignment.modulus - 1),
            constant(alignment.residue)
        ));
    }
    let bound = if bounds.is_empty() {
        String::new()
    } else {
        format!("(and {})", bounds.join(" "))
    };
    variables.insert("m");
    let declared: String = variables
        .iter()
        .map(|name| format!("({name} {})", sort(name)))
        .collect();
    let head = relation(first, &start.iter().map(String::as_str).collect::<Vec<_>>());
    if bound.is_empty() {
        writeln!(clauses, "(assert (forall ({declared}) {head}))")
    } else {
        writeln!(
            clauses,
            "(assert (forall ({declared}) (=> {bound} {head})))"
        )
    }
    .expect("writing to a String");
    let mut exact = true;
    let mut push = |clause: &str, applies: bool| {
        exact &= !applies;
        match opaque_clause(clause) {
            Some(opaque) => {
                exact = false;
                clauses.push_str(&opaque);
            }
            None => clauses.push_str(clause),
        }
    };
    for (block, checked_block) in checked.iter().enumerate() {
        let names: Vec<&str> = taken(block).iter().map(|(name, _)| name.as_str()).collect();
        let held: Vec<&str> = checked_block
            .invariant
            .iter()
            .filter(|invariant| {
                let (_, free) = checked_block
                    .run
                    .script
                    .reached(&[invariant.as_str()], true);
                free.iter()
                    .all(|name| needed[block].contains(*name) || !is_entry(name))
            })
            .map(String::as_str)
            .collect();
        let holds = format!(
            "(and {} {} {})",
            relation(block, &names),
            checked_block.run.facts,
            held.join(" ")
        );
        for edge in &checked_block.run.edges {
            let target = position[&edge.target];
            let values: Vec<&str> = taken(target)
                .iter()
                .map(|(_, at)| edge.exit[*at].as_str())
                .collect();
            let body = format!("(and {holds} {})", edge.path);
            let (clause, count, applies) = checked_block
                .run
                .script
                .clause(&body, &relation(target, &values));
            push(&clause, applies);
            counts |= count;
        }
        for &number in &checked_block.open {
            let mismatch = &checked_block.run.obligations[number].1;
            let body = format!("(and {holds} {mismatch})");
            let (clause, count, applies) = checked_block.run.script.clause(&body, "false");
            push(&clause, applies);
            counts |= count;
        }
    }
    if counts {
        text.push_str(super::super::COUNT8);
    }
    text.push_str(&clauses);
    text.push_str("(check-sat)\n");
    (text, exact)
}

pub(super) fn is_entry(name: &str) -> bool {
    name == "m"
        || ["s", "b", "a"].iter().any(|prefix| {
            name.strip_prefix(prefix).is_some_and(|rest| {
                !rest.is_empty() && rest.bytes().all(|byte| byte.is_ascii_digit())
            })
        })
}
