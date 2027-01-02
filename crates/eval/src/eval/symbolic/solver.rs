//! Persistent SMT-LIB transport with isolated assertions for each query.

mod session;

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::hash::Hash;
use std::rc::Rc;
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, channel};
use std::time::{Duration, Instant};

use session::{Line, Session};
use vlk_base::deadline::passed;
use vlk_base::error::{Error, Result};
use vlk_smt::smt::term::Format;

const CACHE_LIMIT_BYTES: usize = 8 * 1024 * 1024;

pub fn invalid(message: impl Into<String>) -> Error {
    Error::Symbolic(message.into())
}

fn insert_bounded<K: Eq + Hash, V>(
    cache: &mut FxHashMap<K, V>,
    cache_bytes: &mut usize,
    key: K,
    value: V,
    size: usize,
    entry_limit: usize,
) {
    if cache.len() >= entry_limit || (*cache_bytes).saturating_add(size) > CACHE_LIMIT_BYTES {
        cache.clear();
        *cache_bytes = 0;
    }
    cache.insert(key, value);
    *cache_bytes = (*cache_bytes).saturating_add(size);
}

/// A value for each input that the constraints of a path name, by the number in its name.
/// Inputs that it leaves out may have any.
pub(crate) type Assignment = BTreeMap<usize, u64>;

pub struct Solver {
    /// The one that answers; None once the questions have ended with an error.
    session: Option<Session>,
    sessions: usize,
    sender: Sender<Line>,
    /// The lines of the answers; a read of the pipe itself could not be given up.
    output: Receiver<Line>,
    /// The command of the running solver, then one that may take its place.
    commands: Vec<&'static str>,
    /// What another solver has to be told before a question.
    script: String,
    deadline: Option<Instant>,
    /// The inputs that each name stands for a function of, by the number in the name.
    inputs: Vec<Rc<[usize]>>,
    /// The names of the bits of numbers that each name is computed from, and what each of
    /// those stands for.
    encodings: Vec<Rc<[usize]>>,
    encoded: FxHashMap<usize, String>,
    definitions: FxHashMap<String, String>,
    definition_bytes: usize,
}

const SOLVERS: [&str; 2] = ["bitwuzla --lang smt2", "z3 -in"];

/// How long one solver works on a question before the other gets it too: each needs minutes for
/// some that the other answers at once.
const PATIENCE: Duration = Duration::from_secs(1);

const SETTINGS: &str = "(set-option :print-success false)
(set-option :global-declarations true)
(set-option :produce-models true)
(set-logic QF_BVFP)";

impl Solver {
    pub(crate) fn new() -> Result<Self> {
        if let Some(command) = std::env::var_os("VLK_SOLVER") {
            let Some(command) = command.to_str() else {
                return Err(invalid("VLK_SOLVER is not valid UTF-8"));
            };
            return Self::command(command);
        }
        for (index, command) in SOLVERS.iter().enumerate() {
            if let Ok(mut solver) = Self::command(command) {
                solver.commands = SOLVERS[index..].to_vec();
                return Ok(solver);
            }
        }
        Err(invalid(
            "no SMT solver available; install bitwuzla or z3, or set VLK_SOLVER",
        ))
    }

    pub(crate) fn command(command: &str) -> Result<Self> {
        let (sender, output) = channel();
        let mut solver = Self {
            session: None,
            sessions: 0,
            sender,
            output,
            commands: Vec::new(),
            script: format!("{SETTINGS}\n{}\n", vlk_smt::smt::COUNT8),
            deadline: None,
            inputs: Vec::new(),
            encodings: Vec::new(),
            encoded: FxHashMap::default(),
            definitions: FxHashMap::default(),
            definition_bytes: 0,
        };
        solver.session = Some(solver.start(command)?);
        solver.query([], None)?;
        Ok(solver)
    }

    /// Another session that knows what the running one does.
    fn start(&mut self, command: &str) -> Result<Session> {
        self.sessions += 1;
        let mut session = Session::start(command, self.sessions, self.sender.clone())?;
        session.send(&self.script)?;
        Ok(session)
    }

    /// Queries after this end with [`Error::TimedOut`] once `deadline` has passed.
    pub(crate) fn limit(&mut self, deadline: Option<Instant>) {
        self.deadline = deadline;
    }

    pub(crate) fn check_deadline(&self) -> Result<()> {
        passed(self.deadline)
    }

    /// The next line of a session, None where none comes in `patience`.
    fn next(&self, patience: Option<Duration>) -> Result<Option<Line>> {
        let end = patience.map(|patience| Instant::now() + patience);
        let end = end.into_iter().chain(self.deadline).min();
        let line = match end {
            None => self.output.recv().map_err(RecvTimeoutError::from),
            Some(end) => {
                let left = end.saturating_duration_since(Instant::now());
                self.output.recv_timeout(left)
            }
        };
        match line {
            Ok(line) => Ok(Some(line)),
            Err(_) => self.check_deadline().map(|()| None),
        }
    }

    fn line_within(&self, patience: Option<Duration>) -> Result<Option<String>> {
        let running = self.session.as_ref().map(|session| session.number);
        while let Some((number, line)) = self.next(patience)? {
            if Some(number) == running {
                return line
                    .map(Some)
                    .map_err(|error| invalid(format!("reading solver response: {error}")));
            }
        }
        Ok(None)
    }

    fn send(&mut self, command: &str) -> Result<()> {
        match &mut self.session {
            Some(session) => session.send(command),
            None => Err(invalid("solver session ended by an earlier error")),
        }
    }

    /// Tells the solver something that stays.
    fn declare(&mut self, command: &str) -> Result<()> {
        if self.commands.len() > 1 {
            self.script.push_str(command);
            self.script.push('\n');
        }
        self.send(command)
    }

    /// The answer to a question, `commands`, whether its assertions can be met.
    fn check(&mut self, commands: &str) -> Result<String> {
        self.send(commands)?;
        if self.commands.len() < 2 {
            return self.response();
        }
        match self.line_within(Some(PATIENCE)) {
            Ok(Some(answer)) if decided(&answer) => Ok(answer),
            Ok(None) => self.race(commands, true),
            _ => self.race(commands, false),
        }
    }

    /// Gives the question to the second solver too, unless the running one has failed
    /// (`works`) to it alone. The first that answers goes on with the questions to come.
    fn race(&mut self, commands: &str, works: bool) -> Result<String> {
        let mut running: Vec<Session> = self.session.take().filter(|_| works).into_iter().collect();
        match self.start(self.commands[1]) {
            Ok(mut second) => {
                second.send(commands)?;
                running.push(second);
            }
            Err(_) => self.commands.truncate(1),
        }
        while !running.is_empty() {
            let Some((number, line)) = self.next(None)? else {
                continue;
            };
            let Some(index) = running.iter().position(|one| one.number == number) else {
                continue;
            };
            let session = running.remove(index);
            if let Ok(answer) = line
                && decided(&answer)
            {
                if number == self.sessions && self.commands.len() > 1 {
                    self.commands.swap(0, 1);
                }
                self.session = Some(session);
                return Ok(answer);
            }
        }
        Err(invalid("no solver decides a question of this path"))
    }

    fn response(&self) -> Result<String> {
        let mut response = String::new();
        let mut depth = 0i64;
        let mut quoted = false;
        loop {
            let Some(line) = self.line_within(None)? else {
                continue;
            };
            if line.trim().is_empty() {
                continue;
            }
            for c in line.chars() {
                if c == '"' {
                    quoted = !quoted;
                    continue;
                }
                if quoted {
                    continue;
                }
                depth += match c {
                    '(' => 1,
                    ')' => -1,
                    _ => 0,
                };
            }
            response.push_str(&line);
            response.push('\n');
            if depth <= 0 {
                break;
            }
        }
        let response = response.trim().to_owned();
        if response.starts_with("(error") {
            return Err(invalid(format!("solver error: {response}")));
        }
        Ok(response)
    }

    pub(crate) fn define(&mut self, expression: Option<&str>) -> Result<String> {
        if let Some(expression) = expression
            && let Some(name) = self.definitions.get(expression)
        {
            return Ok(name.clone());
        }
        let name = format!("s{}", self.inputs.len());
        self.inputs.push(match expression {
            Some(expression) => self.inputs_of(expression),
            None => [self.inputs.len()].into(),
        });
        let encodings = union(expression.unwrap_or_default(), &self.encodings);
        self.encodings.push(encodings);
        let result = match expression {
            Some(expression) => self.declare(&format!(
                "(define-fun {name} () (_ BitVec 64) {expression})"
            )),
            None => self.declare(&format!("(declare-const {name} (_ BitVec 64))")),
        };
        result?;
        if let Some(expression) = expression {
            self.remember(expression.to_owned(), &name);
        }
        Ok(name)
    }

    /// A name for the bits of `number`, those of any NaN where it is none.
    pub(crate) fn encode(&mut self, number: &str, format: Format) -> Result<String> {
        let Format {
            exponent,
            significand,
        } = format;
        let conversion = format!("(_ to_fp {exponent} {significand})");
        let key = format!("({conversion} {number})");
        if let Some(name) = self.definitions.get(&key) {
            return Ok(name.clone());
        }
        let index = self.inputs.len();
        let name = format!("s{index}");
        let mut encodings = union(number, &self.encodings).to_vec();
        encodings.push(index);
        self.inputs.push(union(number, &self.inputs));
        self.encodings.push(encodings.into());
        let bits = exponent + significand;
        self.declare(&format!("(declare-const {name} (_ BitVec {bits}))"))?;
        self.encoded
            .insert(index, format!("(= ({conversion} {name}) {number})"));
        self.remember(key, &name);
        Ok(name)
    }

    fn remember(&mut self, expression: String, name: &str) {
        let size = expression.len().saturating_add(name.len());
        if size <= CACHE_LIMIT_BYTES {
            insert_bounded(
                &mut self.definitions,
                &mut self.definition_bytes,
                expression,
                name.to_owned(),
                size,
                65536,
            );
        }
    }

    /// The inputs that decide the value of `text`, in increasing order.
    fn inputs_of(&self, text: &str) -> Rc<[usize]> {
        union(text, &self.inputs)
    }

    /// The constraints that restrict the values of `text`. The others name other inputs, so
    /// where all of them together can be met they say nothing about it.
    pub(crate) fn relevant<'a>(&self, constraints: &'a [String], text: &str) -> Vec<&'a String> {
        let mut inputs: FxHashSet<usize> = self.inputs_of(text).iter().copied().collect();
        let mut others: Vec<_> = constraints
            .iter()
            .map(|constraint| (constraint, self.inputs_of(constraint)))
            .collect();
        let mut relevant = Vec::new();
        loop {
            let before = relevant.len();
            others.retain(|(constraint, named)| {
                let apart = named.iter().all(|input| !inputs.contains(input));
                if !apart {
                    inputs.extend(named.iter());
                    relevant.push(*constraint);
                }
                apart
            });
            if relevant.len() == before {
                return relevant;
            }
        }
    }

    /// An assignment that meets `constraints` and `condition`, None where there is none. One
    /// that meets the constraints alone changes only where the condition needs it.
    pub(crate) fn assignment(
        &mut self,
        constraints: &[String],
        condition: &str,
        held: Option<&Assignment>,
    ) -> Result<Option<Assignment>> {
        let constraints = match held {
            Some(_) => self.relevant(constraints, condition),
            None => constraints.iter().collect(),
        };
        let asserted = constraints.iter().map(|constraint| constraint.as_str());
        if self.query(asserted.chain([condition]), None)?.is_none() {
            return Ok(None);
        }
        let mut assignment = held.cloned().unwrap_or_default();
        let named = constraints.iter().flat_map(|constraint| names(constraint));
        let named: FxHashSet<usize> = named.chain(names(condition)).collect();
        let mut inputs: Vec<usize> = (named.into_iter())
            .flat_map(|name| self.inputs[name].iter().copied())
            .collect();
        inputs.sort_unstable();
        inputs.dedup();
        if inputs.is_empty() {
            return Ok(Some(assignment));
        }
        let listed: Vec<String> = inputs.iter().map(|input| format!("s{input}")).collect();
        self.send(&format!("(get-value ({}))", listed.join(" ")))?;
        let response = self.response()?;
        for (input, value) in inputs.into_iter().zip(values(&response)) {
            assignment.insert(input, value);
        }
        Ok(Some(assignment))
    }

    /// Whether `condition` holds under an assignment.
    pub(crate) fn holds(&mut self, condition: &str, assignment: &Assignment) -> Result<bool> {
        let inputs = self.inputs_of(condition);
        let given: Vec<String> = (inputs.iter())
            .map(|input| {
                let value = assignment.get(input).copied().unwrap_or_default();
                format!("(= s{input} {})", vlk_smt::smt::constant(value))
            })
            .collect();
        let asserted = given.iter().map(String::as_str).chain([condition]);
        Ok(self.query(asserted, None)?.is_some())
    }

    /// Solves `constraints`. Returns `None` where they contradict each other, otherwise
    /// the value of `term` in a model.
    pub(crate) fn query<'a>(
        &mut self,
        constraints: impl IntoIterator<Item = &'a str>,
        term: Option<&str>,
    ) -> Result<Option<u64>> {
        self.check_deadline()?;
        self.query_inner(constraints, term).inspect_err(|_| {
            self.session = None;
        })
    }

    fn query_inner<'a>(
        &mut self,
        constraints: impl IntoIterator<Item = &'a str>,
        term: Option<&str>,
    ) -> Result<Option<u64>> {
        // No scopes: a solver simplifies the assertions as a whole only where it
        // need not take some of them back.
        let mut commands = "(reset-assertions)\n".to_owned();
        let mut encodings = BTreeSet::new();
        for constraint in constraints {
            encodings.extend(union(constraint, &self.encodings).iter().copied());
            commands.push_str(&format!("(assert {constraint})\n"));
        }
        encodings.extend(
            union(term.unwrap_or_default(), &self.encodings)
                .iter()
                .copied(),
        );
        for encoding in encodings {
            commands.push_str(&format!("(assert {})\n", self.encoded[&encoding]));
        }
        commands.push_str("(check-sat)");
        let answer = self.check(&commands)?;
        match answer.as_str() {
            "unsat" => return Ok(None),
            "sat" => {}
            "unknown" => {
                self.send("(get-info :reason-unknown)")?;
                let reason = self.response()?;
                return Err(invalid(format!("solver returned unknown: {reason}")));
            }
            answer => {
                return Err(invalid(format!(
                    "solver did not decide satisfiability: {answer}"
                )));
            }
        }
        let Some(term) = term else {
            return Ok(Some(0));
        };
        self.send(&format!("(get-value ({term}))"))?;
        let response = self.response()?;
        match values(&response).last() {
            Some(value) => Ok(Some(value)),
            None => Err(invalid(format!("invalid 64-bit solver value: {response}"))),
        }
    }
}

/// What `lists` has for the names in `text` together, in increasing order.
fn union(text: &str, lists: &[Rc<[usize]>]) -> Rc<[usize]> {
    let named = names(text).map(|name| &lists[name]);
    let mut named: Vec<&Rc<[usize]>> = named.filter(|list| !list.is_empty()).collect();
    named.sort_unstable();
    named.dedup();
    match named[..] {
        [] => Rc::new([]),
        [list] => Rc::clone(list),
        _ => {
            let mut all: Vec<usize> = named.into_iter().flat_map(|one| &**one).copied().collect();
            all.sort_unstable();
            all.dedup();
            all.into()
        }
    }
}

/// The numbers in the names of a text that [`Solver::define`] gave.
fn names(text: &str) -> impl Iterator<Item = usize> {
    text.split(['(', ')', ' '])
        .filter_map(|word| word.strip_prefix('s')?.parse().ok())
}

/// The constants in an answer.
fn values(response: &str) -> impl Iterator<Item = u64> {
    let words = response.split(['(', ')', ' ', '\n', '\r', '\t']);
    words.filter_map(|word| {
        if let Some(hex) = word.strip_prefix("#x") {
            u64::from_str_radix(hex, 16).ok()
        } else if let Some(binary) = word.strip_prefix("#b") {
            u64::from_str_radix(binary, 2).ok()
        } else {
            word.strip_prefix("bv")?.parse().ok()
        }
    })
}

fn decided(answer: &str) -> bool {
    matches!(answer.trim(), "sat" | "unsat")
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_smt::smt::constant;

    #[cfg(unix)]
    #[test]
    fn a_solver_that_does_not_answer_is_given_up_at_the_deadline() {
        let mut solver =
            Solver::command("sh -c 'echo sat; while read -r line; do :; done'").unwrap();
        let wait = std::time::Duration::from_millis(20);
        solver.limit(Some(Instant::now() + wait));
        assert!(matches!(solver.query([], None), Err(Error::TimedOut)));
        assert!(solver.session.is_none());
        solver.limit(None);
        assert!(matches!(solver.query([], None), Err(Error::Symbolic(_))));
    }

    #[cfg(unix)]
    #[test]
    fn another_solver_takes_a_question_that_the_first_does_not_answer() {
        if !vlk_smt::smt::z3_available("solver protocol test") {
            return;
        }
        for first in [
            "sh -c 'echo sat; while read -r line; do :; done'",
            "sh -c 'echo sat; grep -m 2 check-sat; echo unsupported'",
        ] {
            let mut solver = Solver::command(first).unwrap();
            solver.commands = vec![first, "z3 -in"];
            let value = solver.define(None).unwrap();
            let met = format!("(= {value} {})", constant(7));
            let found = solver.query([met.as_str()], Some(&value)).unwrap();
            assert_eq!(found, Some(7), "{first}");
            assert_eq!(solver.commands, ["z3 -in", first]);
            assert_eq!(solver.query([met.as_str(), "false"], None).unwrap(), None);
        }
    }

    /// Those of the solvers that are installed.
    fn solvers() -> Vec<Solver> {
        let started = SOLVERS.map(|command| match Solver::command(command) {
            Ok(solver) => Some(solver),
            Err(error) if error.to_string().contains("cannot start") => {
                eprintln!("solver protocol test: {error}");
                None
            }
            Err(error) => panic!("{command}: {error}"),
        });
        started.into_iter().flatten().collect()
    }

    #[test]
    fn the_bits_of_a_number_have_a_name() {
        for mut solver in solvers() {
            let x = solver.define(None).unwrap();
            let twice = format!("(fp.add RNE ((_ to_fp 11 53) {x}) ((_ to_fp 11 53) {x}))");
            let double = Format {
                exponent: 11,
                significand: 53,
            };
            let sum = solver.encode(&twice, double).unwrap();
            assert_eq!(solver.encode(&twice, double).unwrap(), sum);
            let next = solver.define(Some(&format!("(bvadd {sum} {})", constant(1))));
            let next = next.unwrap();
            let met = format!("(= {next} {})", constant(5f64.to_bits() + 1));
            let found = solver.query([met.as_str()], Some(&x)).unwrap();
            assert_eq!(found, Some(2.5f64.to_bits()));
            let held = solver.assignment(&[met], "true", None).unwrap();
            assert_eq!(held, Some([(0, 2.5f64.to_bits())].into()));
        }
    }

    #[test]
    fn scopes_and_values() {
        for solver in solvers() {
            keeps_scopes_and_values(solver);
        }
    }

    fn keeps_scopes_and_values(mut solver: Solver) {
        let x = solver.define(None).unwrap();
        let expression = format!("(bvadd {x} #x0000000000000001)");
        let sum = solver.define(Some(&expression)).unwrap();
        assert_eq!(solver.define(Some(&expression)).unwrap(), sum);
        let y = solver.define(None).unwrap();
        assert_ne!(x, y);
        let all = format!("(= {x} #xffffffffffffffff)");
        assert_eq!(
            solver.query([all.as_str()], Some(&x)).unwrap(),
            Some(u64::MAX)
        );
        assert_eq!(solver.query(["false"], None).unwrap(), None);
        assert_eq!(solver.query([], None).unwrap(), Some(0));
        assert_eq!(solver.query([all.as_str()], None).unwrap(), Some(0));
        assert_eq!(solver.query([all.as_str()], Some(&sum)).unwrap(), Some(0));
        assert_eq!(solver.query(["false"], None).unwrap(), None);
        assert_eq!(solver.query([], None).unwrap(), Some(0));
        let y = solver
            .define(Some(&format!("(bvadd {x} (_ bv1 64))")))
            .unwrap();
        for value in [0, 42, u64::MAX, 42, 0] {
            let given = format!("(= {x} (_ bv{value} 64))");
            assert_eq!(
                solver.query([given.as_str()], Some(&y)).unwrap(),
                Some(value.wrapping_add(1))
            );
            assert_eq!(solver.query(["false"], None).unwrap(), None);
        }
    }

    #[test]
    fn an_assignment_changes_only_where_a_condition_needs_it() {
        if !vlk_smt::smt::z3_available("solver protocol test") {
            return;
        }
        let mut solver = Solver::command("z3 -in").unwrap();
        let [x, y, z] = [(); 3].map(|()| solver.define(None).unwrap());
        let sum = solver.define(Some(&format!("(bvadd {x} {y})"))).unwrap();
        let constraints = [
            format!("(= {sum} #x0000000000000005)"),
            format!("(bvugt {z} #x0000000000000007)"),
        ];
        let relevant = solver.relevant(&constraints, &format!("(= {x} {x})"));
        assert_eq!(relevant, [&constraints[0]]);
        let held = solver.assignment(&constraints, "true", None).unwrap();
        let held = held.expect("an assignment");
        for constraint in &constraints {
            assert!(solver.holds(constraint, &held).unwrap());
        }
        let condition = format!("(= {x} #x0000000000000009)");
        assert!(!solver.holds(&condition, &[(0, 1)].into()).unwrap());
        let moved = solver.assignment(&constraints, &condition, Some(&held));
        let moved = moved.unwrap().expect("another assignment");
        let expected = [(0, 9), (1, 5u64.wrapping_sub(9)), (2, held[&2])];
        assert_eq!(moved, expected.into());
        let never = format!("(and (= {x} #x0000000000000000) (= {y} {x}))");
        assert_eq!(
            solver
                .assignment(&constraints, &never, Some(&held))
                .unwrap(),
            None
        );
    }

    #[test]
    fn unknown_includes_the_solver_reason() {
        if !vlk_smt::smt::z3_available("solver protocol test") {
            return;
        }
        let mut solver = Solver::command("z3 -in").unwrap();
        let term = solver.define(None).unwrap();
        solver.send("(set-option :rlimit 1)").unwrap();
        let error = solver
            .query(
                [format!("(= (bvmul {term} {term}) #x0000000000000007)").as_str()],
                None,
            )
            .unwrap_err();
        assert!(error.to_string().contains("reason-unknown"), "{error}");
    }

    #[test]
    fn command_errors() {
        assert!(Solver::command("vlk-missing-smt-solver").is_err());
        assert!(Solver::command("'unclosed").is_err());
        assert!(Solver::command("").is_err());
        if !vlk_smt::smt::z3_available("solver protocol test") {
            return;
        }
        let mut solver = Solver::command("z3 -in").unwrap();
        assert!(solver.query(["(unknown-function)"], None).is_err());
    }
}
