use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{Read as _, Write as _};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use super::abstraction::opaque_clause;
use super::solver::{Reply, units};
use super::{Application, Checked};
use crate::{BITS, MEMORY};
use vlk_smt::smt::constant;

/// Besides the resource limit, which the Horn engine does not always heed. A stopped
/// query leaves the equations' verdict, so the bound can only turn a proof into that.
pub(super) const HORN_SECONDS: u32 = 120;
pub(super) const HORN_MEGABYTES: u32 = 2048;

/// Horn clauses being solved by a z3 process of their own, which the bounds above stop.
pub(super) struct Asked {
    child: Child,
    written: bool,
    clauses: String,
    rlimit: u64,
    until: Instant,
}

/// A z3 process given `text`, and whether it took all of it.
fn started(text: &str, seconds: u32) -> Option<(Child, bool)> {
    let mut child = Command::new("z3")
        .args([
            "-in",
            "-smt2",
            &format!("-T:{seconds}"),
            &format!("-memory:{HORN_MEGABYTES}"),
        ])
        .args(vlk_smt::smt::HORN_OPTIONS)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .ok()?;
    let written = child
        .stdin
        .take()
        .is_some_and(|mut stdin| stdin.write_all(text.as_bytes()).is_ok());
    Some((child, written))
}

/// What a z3 process prints until it ends.
fn printed(child: &mut Child) -> Option<String> {
    let mut printed = String::new();
    let read = child
        .stdout
        .take()
        .map(|mut stdout| stdout.read_to_string(&mut printed));
    (child.wait().is_ok() && matches!(read, Some(Ok(_)))).then_some(printed)
}

impl Asked {
    pub(super) fn start(text: &str, rlimit: u64, seconds: u32) -> Option<Self> {
        let asked =
            format!("(set-option :rlimit {rlimit})\n{text}\n(get-model)\n(get-info :rlimit)");
        let (child, written) = started(&asked, seconds)?;
        Some(Self {
            child,
            written,
            clauses: text.to_owned(),
            rlimit,
            until: Instant::now() + Duration::from_secs(seconds.into()),
        })
    }

    pub(super) fn finished(&mut self) -> bool {
        !matches!(self.child.try_wait(), Ok(None))
    }

    /// Whether the clauses are satisfiable, and the work z3 counted.
    pub(super) fn reply(mut self) -> (Reply, u64) {
        let Some(printed) = printed(&mut self.child) else {
            return (Reply::Unknown("z3 did not finish".to_owned()), 0);
        };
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
        let (answer, model) = answer.split_once('\n').unwrap_or((answer, ""));
        let reply = match answer.trim() {
            "sat" if self.satisfied(model) => Reply::Sat(Vec::new()),
            "sat" => Reply::Unknown("the relations z3 gave were not shown to hold".to_owned()),
            "unsat" => Reply::Unsat,
            other => Reply::Unknown(other.to_owned()),
        };
        (reply, counted)
    }

    /// Whether a second z3 shows, without its Horn engine, that no clause fails under the
    /// relations of `model`: the engine is known to call clauses satisfiable that are not.
    fn satisfied(&self, model: &str) -> bool {
        let Some(query) = broken(&self.clauses, model, self.rlimit) else {
            return false;
        };
        let left = self.until.saturating_duration_since(Instant::now());
        let seconds = u32::try_from(left.as_secs()).unwrap_or(HORN_SECONDS) + 1;
        let Some((mut child, written)) = started(&query, seconds) else {
            return false;
        };
        let asked = query.matches("(check-sat)").count();
        printed(&mut child).is_some_and(|printed| {
            written && printed.lines().count() == asked && printed.lines().all(|it| it == "unsat")
        })
    }
}

/// For each of `clauses`, a query for values that break it under the relations `model`
/// defines; none where either has something else than expected.
pub(super) fn broken(clauses: &str, model: &str, rlimit: u64) -> Option<String> {
    let mut defined = String::new();
    for relation in commands(model.trim().strip_prefix('(')?.strip_suffix(')')?)? {
        if !relation.starts_with("(define-fun ") {
            return None;
        }
        writeln!(defined, "{relation}").expect("writing to a String");
    }
    let mut asserted = Vec::new();
    for command in commands(clauses)? {
        if let Some(clause) = command.strip_prefix("(assert ") {
            asserted.push(clause.strip_suffix(')')?);
        } else if command.starts_with("(define-fun ") {
            writeln!(defined, "{command}").expect("writing to a String");
        } else if !["(set-logic ", "(declare-fun ", "(check-sat)"]
            .iter()
            .any(|known| command.starts_with(known))
        {
            return None;
        }
    }
    if asserted.is_empty() {
        return None;
    }
    let mut query = String::new();
    for clause in asserted {
        writeln!(
            query,
            "(reset)\n(set-option :rlimit {rlimit})\n{defined}(assert (not {clause}))\n(check-sat)"
        )
        .expect("writing to a String");
    }
    Some(query)
}

/// The commands of `text`, by their parentheses.
fn commands(text: &str) -> Option<Vec<&str>> {
    let mut commands = Vec::new();
    let (mut depth, mut start) = (0_usize, 0);
    for (at, byte) in text.bytes().enumerate() {
        match byte {
            b'(' => {
                if depth == 0 {
                    start = at;
                }
                depth += 1;
            }
            b')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    commands.push(&text[start..=at]);
                }
            }
            _ if depth == 0 && !byte.is_ascii_whitespace() => return None,
            _ => {}
        }
    }
    (depth == 0).then_some(commands)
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
    let mut entered = BTreeSet::new();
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
                entered.insert(register);
                format!("r{register}")
            }
        })
        .collect();
    let facts = super::entry::facts(application, &entered);
    entered.extend(facts.iter().flat_map(|fact| fact.registers()));
    let bounds: Vec<String> = facts
        .iter()
        .map(|fact| fact.term(|register| format!("r{register}")))
        .collect();
    let mut variables: Vec<String> = entered.iter().map(|index| format!("r{index}")).collect();
    variables.push("m".to_owned());
    let declared: String = variables
        .iter()
        .map(|name| format!("({name} {})", sort(name)))
        .collect();
    let head = relation(first, &start.iter().map(String::as_str).collect::<Vec<_>>());
    writeln!(
        clauses,
        "(assert (forall ({declared}) (=> (and true {}) {head})))",
        bounds.join(" ")
    )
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
