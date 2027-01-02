//! A solver that runs as a process of its own.

use std::io::{BufRead, BufReader, Error, ErrorKind, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::Sender;

use super::invalid;
use vlk_base::error::Result;

pub(super) struct Session {
    child: Child,
    input: ChildStdin,
    /// What comes with each line of its answers.
    pub(super) number: usize,
}

/// A line of an answer, and the session it is from. An error is the last.
pub(super) type Line = (usize, std::io::Result<String>);

impl Session {
    pub(super) fn start(command: &str, number: usize, output: Sender<Line>) -> Result<Self> {
        let words = words(command)?;
        let Some(program) = words.first() else {
            return Err(invalid("VLK_SOLVER is empty"));
        };
        let mut child = Command::new(program)
            .args(&words[1..])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|error| invalid(format!("cannot start solver {program}: {error}")))?;
        let input = child.stdin.take().expect("solver stdin is piped");
        let lines = BufReader::new(child.stdout.take().expect("solver stdout is piped")).lines();
        let end = || Err(Error::new(ErrorKind::UnexpectedEof, "the solver has ended"));
        std::thread::spawn(move || {
            let mut lines = lines.chain(std::iter::once_with(end));
            lines.all(|line| output.send((number, line)).is_ok())
        });
        Ok(Self {
            child,
            input,
            number,
        })
    }

    pub(super) fn send(&mut self, command: &str) -> Result<()> {
        writeln!(self.input, "{command}")
            .and_then(|()| self.input.flush())
            .map_err(|error| invalid(format!("writing to solver: {error}")))
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The words of a command line, which accepts quoted arguments. No shell reads it.
fn words(command: &str) -> Result<Vec<String>> {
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
    Ok(words)
}
