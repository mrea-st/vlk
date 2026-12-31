//! Runs the analysis for a server in a process of its own, so that requests are answered
//! also where the analysis does not end or its process does.

use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::Duration;

use crate::error::{Error, Result};
use crate::serve::answer_lines;

/// How long the analysis may take to notice that the time of its request is over.
const NOTICING: Duration = Duration::from_secs(2);
/// How long it may go on after that. Opening a large file is not interrupted, and what
/// it finds is there for the next request.
const OVERRUN: Duration = Duration::from_secs(60);

/// What the relay has to know of the lines it passes on.
pub struct Protocol {
    /// The option that starts the server.
    pub option: &'static str,
    /// The time the requests of a line have; none where nothing answers them.
    pub limit: fn(&[u8]) -> Option<Duration>,
    /// The answer to a line whose requests failed for this reason.
    pub failed: fn(&[u8], &str) -> String,
}

/// Answers the lines of the standard input with what this program, started again to do the
/// work, answers to them.
pub fn relay(protocol: &Protocol) -> Result<()> {
    let program = std::env::current_exe().map_err(Error::Stdio)?;
    let mut worker = Worker::new(|| {
        let mut command = Command::new(&program);
        command.args([protocol.option, "--worker"]);
        command
    });
    answer_lines(|line| {
        let Some(limit) = (protocol.limit)(line) else {
            return Ok(None);
        };
        let answer = worker.ask(line, limit);
        Ok(Some(
            answer.unwrap_or_else(|reason| (protocol.failed)(line, &reason)),
        ))
    })
}

/// Does the work of one line, and ends this process where that takes far longer than it may.
pub(crate) fn within<T>(limit: Option<Duration>, work: impl FnOnce() -> T) -> T {
    let Some(limit) = limit else { return work() };
    let (working, ended) = channel::<()>();
    std::thread::spawn(move || {
        if ended.recv_timeout(limit + OVERRUN) == Err(RecvTimeoutError::Timeout) {
            std::process::exit(1);
        }
    });
    let result = work();
    drop(working);
    result
}

struct Worker<F> {
    command: F,
    running: Option<Running>,
}

struct Running {
    process: Child,
    input: Option<ChildStdin>,
    answers: Receiver<String>,
    /// Whether it still works on a request that was given up on.
    late: bool,
}

impl<F: Fn() -> Command> Worker<F> {
    fn new(command: F) -> Self {
        Self {
            command,
            running: None,
        }
    }

    /// The answer to `line`, or why there is none.
    fn ask(&mut self, line: &[u8], limit: Duration) -> std::result::Result<String, String> {
        let timed_out = format!("timed out after {} ms", limit.as_millis());
        if let Some(running) = self.running.as_mut().filter(|running| running.late) {
            match running.answers.recv_timeout(limit) {
                Ok(_) => running.late = false,
                Err(RecvTimeoutError::Timeout) => {
                    return Err(format!(
                        "{timed_out}: an earlier request, stopped {} s after its time, is still running",
                        OVERRUN.as_secs()
                    ));
                }
                Err(RecvTimeoutError::Disconnected) => self.running = None,
            }
        }
        // One that ended since its last answer is started again.
        let sent = self.running.as_mut().map(|running| running.send(line));
        if !matches!(sent, Some(Ok(()))) {
            self.running = None;
            let mut running = Running::start((self.command)())
                .map_err(|error| format!("cannot start the analysis: {error}"))?;
            running
                .send(line)
                .map_err(|error| format!("cannot reach the analysis: {error}"))?;
            self.running = Some(running);
        }
        let running = self.running.as_mut().expect("started");
        match running.answers.recv_timeout(limit + NOTICING) {
            Ok(answer) => Ok(answer),
            Err(RecvTimeoutError::Timeout) => {
                running.late = true;
                Err(timed_out)
            }
            Err(RecvTimeoutError::Disconnected) => {
                let status = running.process.wait();
                self.running = None;
                let status = status.map_or_else(|error| error.to_string(), |s| s.to_string());
                Err(format!(
                    "the analysis ended without an answer ({status}); the next request starts it again"
                ))
            }
        }
    }
}

impl Running {
    fn start(mut command: Command) -> std::io::Result<Self> {
        let mut process = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let input = process.stdin.take().expect("piped");
        let output = process.stdout.take().expect("piped");
        let (sender, answers) = channel();
        std::thread::spawn(move || {
            for line in BufReader::new(output).lines() {
                let Ok(line) = line else { break };
                if sender.send(line).is_err() {
                    break;
                }
            }
        });
        Ok(Self {
            process,
            input: Some(input),
            answers,
            late: false,
        })
    }

    fn send(&mut self, line: &[u8]) -> std::io::Result<()> {
        let input = self.input.as_mut().expect("open until dropped");
        input.write_all(line.trim_ascii_end())?;
        input.write_all(b"\n")?;
        input.flush()
    }
}

/// One that is not late ends with its input, after it saved what it found.
impl Drop for Running {
    fn drop(&mut self) {
        drop(self.input.take());
        if self.late {
            let _ = self.process.kill();
        }
        let _ = self.process.wait();
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    /// Repeats each line, but for those that tell it to end or to answer no more.
    fn echo() -> Worker<impl Fn() -> Command> {
        Worker::new(|| {
            let mut command = Command::new("sh");
            let script = r#"while read -r line; do case $line in
                end) exit 3;;
                stop) exec sleep 100;;
                *) echo "$line";;
            esac; done"#;
            command.args(["-c", script]);
            command
        })
    }

    #[test]
    fn a_request_after_one_that_ended_the_process_is_answered() {
        let mut worker = echo();
        let limit = Duration::from_secs(10);
        assert_eq!(worker.ask(b"one\n", limit).as_deref(), Ok("one"));
        let ended = worker.ask(b"end", limit).unwrap_err();
        assert!(ended.contains("exit status: 3"), "{ended}");
        assert_eq!(worker.ask(b"two", limit).as_deref(), Ok("two"));
    }

    #[test]
    fn requests_after_one_that_does_not_end_are_answered() {
        let mut worker = echo();
        let limit = Duration::from_millis(1);
        assert_eq!(
            worker.ask(b"stop", limit).unwrap_err(),
            "timed out after 1 ms"
        );
        let waiting = worker.ask(b"one", limit).unwrap_err();
        assert!(waiting.contains("an earlier request"), "{waiting}");
        let running = worker.running.as_mut().unwrap();
        running.process.kill().unwrap();
        let limit = Duration::from_secs(10);
        assert_eq!(worker.ask(b"two", limit).as_deref(), Ok("two"));
    }
}
