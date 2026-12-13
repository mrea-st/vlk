//! Bitwuzla, asked before z3 when `VLK_VALIDATE_BITWUZLA=1` and it is
//! installed: on some of the product's queries it finds models z3 searches
//! long for. Over the whole fixture set z3 alone decided more, sooner.

use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use super::Reply;

const END: &str = "vlk-end";

pub(super) struct Bitwuzla {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Drop for Bitwuzla {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Whether the checks ask Bitwuzla first.
#[must_use]
pub fn wanted() -> bool {
    std::env::var_os("VLK_VALIDATE_BITWUZLA").is_some_and(|value| value == "1")
}

impl Bitwuzla {
    /// None when Bitwuzla is not installed.
    pub(super) fn start(megabytes: Option<u32>) -> Option<Self> {
        let mut command = Command::new("bitwuzla");
        command.arg("--bv-output-format=16");
        if let Some(megabytes) = megabytes {
            command.arg(format!("--memory-limit={megabytes}"));
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .ok()?;
        let stdin = child.stdin.take()?;
        let stdout = BufReader::new(child.stdout.take()?);
        Some(Self {
            child,
            stdin,
            stdout,
        })
    }

    /// The reply to `query` within `milliseconds`, with the Booleans
    /// `names` in a model; none when the process stopped, as Bitwuzla does
    /// on any error.
    pub(super) fn values(
        &mut self,
        query: &str,
        milliseconds: u64,
        names: &[&str],
    ) -> Option<Reply> {
        let mut request = format!(
            "(reset)\n(set-option :time-limit-per {milliseconds})\n(set-option :produce-models true)\n\
             (set-logic ALL)\n{query}(check-sat)\n"
        );
        if !names.is_empty() {
            request.push_str(&format!("(get-value ({}))\n", names.join(" ")));
        }
        let lines = self.exchange(&request)?;
        let mut lines = lines.iter();
        Some(match lines.next().map(String::as_str) {
            Some("unsat") => Reply::Unsat,
            Some("sat") => {
                let text: Vec<&str> = lines.map(String::as_str).collect();
                let values = super::solver::booleans(&text.join(" "));
                if values.len() == names.len() {
                    Reply::Sat(values)
                } else {
                    Reply::Unknown(format!("no values: {}", text.join(" ")))
                }
            }
            other => Reply::Unknown(format!("bitwuzla: {}", other.unwrap_or_default())),
        })
    }

    /// The values of `symbols` in the model of the last query, which was satisfiable.
    pub(super) fn model(&mut self, symbols: &[String]) -> Option<String> {
        let lines = self.exchange(&format!("(get-value ({}))\n", symbols.join(" ")))?;
        let text = lines.join(" ");
        (!text.starts_with("(error")).then_some(text)
    }

    fn exchange(&mut self, request: &str) -> Option<Vec<String>> {
        writeln!(self.stdin, "{request}(echo \"{END}\")").ok()?;
        self.stdin.flush().ok()?;
        let mut lines = Vec::new();
        loop {
            let mut line = String::new();
            if self.stdout.read_line(&mut line).ok()? == 0 {
                return None;
            }
            match line.trim().trim_matches('"') {
                END => return Some(lines),
                line => lines.push(line.to_owned()),
            }
        }
    }
}

/// Each IEEE bit pattern taken of a float becomes any value of an unspecified function
/// of the float, so that only a proof carries over to the query itself.
pub(super) fn translate(query: &str) -> Option<(String, bool)> {
    if ["bv2nat", "forall", "exists", "lambda", " Int", "(Int"]
        .iter()
        .any(|word| query.contains(word))
    {
        return None;
    }
    let mut text = query
        .replace("(set-option :produce-models true)\n", "")
        // Bitwuzla takes `and` and `or` of two operands or more only.
        .replace("(and ", "(and true ")
        .replace("(or ", "(or false ");
    let mut widened = false;
    let mut declared = String::new();
    for (name, exponent, significand) in [("vlk.ieee32", 8, 24), ("vlk.ieee64", 11, 53)] {
        let mut rest = text.as_str();
        let mut out = String::with_capacity(text.len());
        let mut used = false;
        while let Some(at) = rest.find("(fp.to_ieee_bv ") {
            out.push_str(&rest[..at]);
            let argument = &rest[at + "(fp.to_ieee_bv ".len()..];
            let end = balanced(argument)?;
            if argument[..end].contains(&format!(" {exponent} {significand})")) {
                out.push_str(&format!("({name} "));
                used = true;
            } else {
                out.push_str("(fp.to_ieee_bv ");
            }
            rest = argument;
        }
        out.push_str(rest);
        text = out;
        if used {
            widened = true;
            declared.push_str(&format!(
                "(declare-fun {name} ((_ FloatingPoint {exponent} {significand})) (_ BitVec {}))\n",
                exponent + significand
            ));
        }
    }
    if text.contains("(fp.to_ieee_bv ") {
        return None;
    }
    declared.push_str(&text);
    Some((declared, widened))
}

fn balanced(text: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (at, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' if depth == 0 => return Some(at),
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(at + 1);
                }
            }
            ' ' | '\n' if depth == 0 => return Some(at),
            _ => {}
        }
    }
    None
}
