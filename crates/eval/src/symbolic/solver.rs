//! Persistent SMT-LIB transport with isolated assertions for each query.

use rustc_hash::FxHashMap;
use std::hash::Hash;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::Instant;

use vlk_base::deadline::passed;
use vlk_base::error::{Error, Result};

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

pub struct Solver {
    child: Child,
    input: ChildStdin,
    /// The lines of the answers; a read of the pipe itself could not be given up.
    output: Receiver<std::io::Result<String>>,
    deadline: Option<Instant>,
    next: u64,
    failed: bool,
    definitions: FxHashMap<String, String>,
    definition_bytes: usize,
}

impl Solver {
    pub(crate) fn new() -> Result<Self> {
        if let Some(command) = std::env::var_os("VLK_SOLVER") {
            let Some(command) = command.to_str() else {
                return Err(invalid("VLK_SOLVER is not valid UTF-8"));
            };
            return Self::command(command);
        }
        for command in ["z3 -in", "bitwuzla --lang smt2 --incremental"] {
            if let Ok(solver) = Self::command(command) {
                return Ok(solver);
            }
        }
        Err(invalid(
            "no SMT solver available; install z3 or bitwuzla, or set VLK_SOLVER",
        ))
    }

    pub(crate) fn command(command: &str) -> Result<Self> {
        // A command line accepts quoted arguments, without invoking a shell.
        let mut words = Vec::new();
        let mut word = String::new();
        let mut quote = None;
        let mut escaped = false;
        for c in command.chars() {
            if escaped {
                word.push(c);
                escaped = false;
            } else if c == '\\' && quote != Some('\'') {
                escaped = true;
            } else if quote == Some(c) {
                quote = None;
            } else if quote.is_none() && matches!(c, '\'' | '"') {
                quote = Some(c);
            } else if quote.is_none() && c.is_whitespace() {
                if !word.is_empty() {
                    words.push(std::mem::take(&mut word));
                }
            } else {
                word.push(c);
            }
        }
        if quote.is_some() || escaped {
            return Err(invalid("unclosed quote or escape in VLK_SOLVER"));
        }
        if !word.is_empty() {
            words.push(word);
        }
        let Some(program) = words.first() else {
            return Err(invalid("VLK_SOLVER is empty"));
        };
        let mut child = match Command::new(program)
            .args(&words[1..])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
        {
            Ok(child) => child,
            Err(error) => return Err(invalid(format!("cannot start solver {program}: {error}"))),
        };
        let input = child.stdin.take().expect("solver stdin is piped");
        let lines = BufReader::new(child.stdout.take().expect("solver stdout is piped")).lines();
        let (sender, output) = channel();
        std::thread::spawn(move || lines.map(|line| sender.send(line)).all(|sent| sent.is_ok()));
        let mut solver = Self {
            child,
            input,
            output,
            deadline: None,
            next: 0,
            failed: false,
            definitions: FxHashMap::default(),
            definition_bytes: 0,
        };
        solver.send("(set-option :print-success false)\n(set-option :global-declarations true)\n(set-option :produce-models true)\n(set-logic QF_BV)")?;
        solver.send(vlk_smt::smt::COUNT8)?;
        solver.query(&[], None, None)?;
        Ok(solver)
    }

    /// Queries after this end with [`Error::TimedOut`] once `deadline` has passed.
    pub(crate) fn limit(&mut self, deadline: Option<Instant>) {
        self.deadline = deadline;
    }

    pub(crate) fn check_deadline(&self) -> Result<()> {
        passed(self.deadline)
    }

    fn line(&self) -> Result<String> {
        let line = match self.deadline {
            None => self.output.recv().map_err(RecvTimeoutError::from),
            Some(deadline) => self
                .output
                .recv_timeout(deadline.saturating_duration_since(Instant::now())),
        };
        match line {
            Ok(Ok(line)) => Ok(line),
            Ok(Err(error)) => Err(invalid(format!("reading solver response: {error}"))),
            Err(RecvTimeoutError::Timeout) => Err(Error::TimedOut),
            Err(RecvTimeoutError::Disconnected) => {
                Err(invalid("solver closed stdout unexpectedly"))
            }
        }
    }

    fn send(&mut self, command: &str) -> Result<()> {
        if let Err(error) = writeln!(self.input, "{command}").and_then(|()| self.input.flush()) {
            return Err(invalid(format!("writing to solver: {error}")));
        }
        Ok(())
    }

    fn response(&self) -> Result<String> {
        let mut response = String::new();
        let mut depth = 0i64;
        let mut quoted = false;
        loop {
            let line = self.line()?;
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
        let name = format!("s{}", self.next);
        let Some(next) = self.next.checked_add(1) else {
            return Err(invalid("solver term count overflow"));
        };
        self.next = next;
        let result = match expression {
            Some(expression) => self.send(&format!(
                "(define-fun {name} () (_ BitVec 64) {expression})"
            )),
            None => self.send(&format!("(declare-const {name} (_ BitVec 64))")),
        };
        result?;
        if let Some(expression) = expression {
            let size = expression.len().saturating_add(name.len());
            if size <= CACHE_LIMIT_BYTES {
                insert_bounded(
                    &mut self.definitions,
                    &mut self.definition_bytes,
                    expression.to_owned(),
                    name.clone(),
                    size,
                    65536,
                );
            }
        }
        Ok(name)
    }

    /// Solves `constraints` with `extra`. Returns `None` where they contradict
    /// each other, otherwise the value of `term` in a model.
    pub(crate) fn query(
        &mut self,
        constraints: &[String],
        extra: Option<&str>,
        term: Option<&str>,
    ) -> Result<Option<u64>> {
        if self.failed {
            return Err(invalid("solver session ended by an earlier error"));
        }
        self.check_deadline()?;
        self.query_inner(constraints, extra, term).inspect_err(|_| {
            self.failed = true;
            let _ = self.child.kill();
            let _ = self.child.wait();
        })
    }

    fn query_inner(
        &mut self,
        constraints: &[String],
        extra: Option<&str>,
        term: Option<&str>,
    ) -> Result<Option<u64>> {
        // No scopes: a solver simplifies the assertions as a whole only where it
        // need not take some of them back.
        let mut commands = "(reset-assertions)\n".to_owned();
        for constraint in constraints.iter().map(String::as_str).chain(extra) {
            commands.push_str(&format!("(assert {constraint})\n"));
        }
        commands.push_str("(check-sat)");
        self.send(&commands)?;
        let answer = self.response()?;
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
        let tokens: Vec<&str> = response
            .split(['(', ')', ' ', '\n', '\r', '\t'])
            .filter(|s| !s.is_empty())
            .collect();
        let reversed_tokens = tokens.iter().enumerate().rev();
        for (index, token) in reversed_tokens {
            let value = if let Some(hex) = token.strip_prefix("#x") {
                u64::from_str_radix(hex, 16).ok()
            } else if let Some(binary) = token.strip_prefix("#b") {
                u64::from_str_radix(binary, 2).ok()
            } else if index > 0 && tokens[index - 1] == "_" {
                token
                    .strip_prefix("bv")
                    .and_then(|value| value.parse::<u64>().ok())
            } else {
                None
            };
            if let Some(value) = value {
                return Ok(Some(value));
            }
        }
        Err(invalid(format!("invalid 64-bit solver value: {response}")))
    }
}

impl Drop for Solver {
    fn drop(&mut self) {
        let _ = writeln!(self.input, "(exit)");
        let _ = self.input.flush();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn a_solver_that_does_not_answer_is_given_up_at_the_deadline() {
        let mut solver =
            Solver::command("sh -c 'echo sat; while read -r line; do :; done'").unwrap();
        let wait = std::time::Duration::from_millis(20);
        solver.limit(Some(Instant::now() + wait));
        assert!(matches!(
            solver.query(&[], None, None),
            Err(Error::TimedOut)
        ));
        assert!(solver.child.try_wait().unwrap().is_some());
        solver.limit(None);
        assert!(matches!(
            solver.query(&[], None, None),
            Err(Error::Symbolic(_))
        ));
    }

    #[test]
    fn scopes_and_values() {
        if !vlk_smt::smt::z3_available("solver protocol test") {
            return;
        }
        let mut solver = Solver::command("z3 -in").unwrap();
        let x = solver.define(None).unwrap();
        let expression = format!("(bvadd {x} #x0000000000000001)");
        let sum = solver.define(Some(&expression)).unwrap();
        assert_eq!(solver.define(Some(&expression)).unwrap(), sum);
        let y = solver.define(None).unwrap();
        assert_ne!(x, y);
        assert_eq!(
            solver
                .query(&[format!("(= {x} #xffffffffffffffff)")], None, Some(&x))
                .unwrap(),
            Some(u64::MAX)
        );
        assert_eq!(
            solver.query(&["false".to_owned()], None, None).unwrap(),
            None
        );
        assert_eq!(solver.query(&[], None, None).unwrap(), Some(0));
        let constraints = vec![format!("(= {x} #xffffffffffffffff)")];
        assert_eq!(solver.query(&constraints, None, None).unwrap(), Some(0));
        assert_eq!(solver.query(&constraints, None, None).unwrap(), Some(0));
        assert_eq!(
            solver.query(&constraints, None, Some(&sum)).unwrap(),
            Some(0)
        );
        assert_eq!(
            solver.query(&["false".to_owned()], None, None).unwrap(),
            None
        );
        assert_eq!(solver.query(&[], None, None).unwrap(), Some(0));
        let y = solver
            .define(Some(&format!("(bvadd {x} (_ bv1 64))")))
            .unwrap();
        for value in [0, 42, u64::MAX, 42, 0] {
            let constraints = [format!("(= {x} (_ bv{value} 64))")];
            assert_eq!(
                solver.query(&constraints, None, Some(&y)).unwrap(),
                Some(value.wrapping_add(1))
            );
            assert_eq!(
                solver.query(&["false".to_owned()], None, None).unwrap(),
                None
            );
        }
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
                &[format!("(= (bvmul {term} {term}) #x0000000000000007)")],
                None,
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
        assert!(
            solver
                .query(&["(unknown-function)".to_owned()], None, None)
                .is_err()
        );
    }
}
