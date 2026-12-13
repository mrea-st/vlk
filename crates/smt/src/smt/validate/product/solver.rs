use rustc_hash::FxHashMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::time::Instant;

use super::bitwuzla::{self, Bitwuzla};
use super::horn::{Asked, HORN_SECONDS};
use crate::smt::validate::Strategy;

#[derive(Clone)]
pub(crate) enum Reply {
    Unsat,
    Sat(Vec<bool>),
    Unknown(String),
}

pub(crate) struct Solver {
    pub(super) child: std::process::Child,
    pub(super) stdin: std::process::ChildStdin,
    pub(super) stdout: BufReader<std::process::ChildStdout>,
    pub(super) stats: Stats,
    /// Keyed by the query's digest: the queries of one large function, kept whole, take
    /// gigabytes.
    pub(super) replies: FxHashMap<(Digest, Strategy, u64), Reply>,
    pub(super) horns: FxHashMap<(Digest, u64), Reply>,
    satisfied: Option<String>,
    /// The query Bitwuzla last found a model of, which it still holds.
    second_satisfied: Option<Digest>,
    /// When the process stops answering: z3 exits by itself then, and every
    /// query after it is undecided.
    deadline: Option<Instant>,
    megabytes: Option<u32>,
    /// A second process for samples, which need unsat cores: z3 keeps
    /// that option through a reset, and the tactics that reduce bit-vector
    /// sizes refuse to run with it.
    sampler: Option<Box<Solver>>,
    pub(super) bitwuzla: Second,
    /// Bitwuzla's undecided replies in a row: past `MISSES`, the
    /// function's queries are of a kind it is slow on, and it is asked no
    /// more.
    misses: usize,
    /// Whether a model of an abstracted query is taken only when it is one
    /// of the query itself.
    pub(super) exact: bool,
    /// Whether a model of an abstracted query that is not one of the query
    /// dropped invariant candidates.
    pub(super) guessed: bool,
    guesses: FxHashMap<(Digest, Strategy, u64), Reply>,
    /// Whether a query is first asked with every product and quotient
    /// abstracted.
    pub(super) wholly: bool,
    /// Horn clauses asked ahead of the check made again, with their key and start.
    ahead: Option<((Digest, u64), Instant, Asked)>,
    settled: bool,
    /// The query the sampling process holds, and how many guesses it has declared there.
    held: Option<(Digest, usize)>,
    /// The work z3 had counted at the last check since its last reset.
    counted: u64,
}

const MISSES: usize = 8;

pub(super) enum Second {
    Unstarted,
    Running(Bitwuzla),
    Missing,
}

#[derive(Debug, Clone, Default)]
pub struct Stats {
    pub blocks: usize,
    pub candidates: usize,
    /// Passes of the invariant inference over every edge.
    pub rounds: usize,
    /// Queries, undecided answers and seconds, by strategy: word-level,
    /// bounded, Horn, integer, Bitwuzla's answers before word-level
    /// ones, undecided when not taken, and the states found with guessed
    /// inputs, undecided when none is.
    pub queries: [usize; 6],
    pub undecided: [usize; 6],
    pub seconds: [f64; 6],
    /// The work z3 counted against the queries' resource limits, which
    /// is the same on any machine.
    pub units: u64,
}

impl Solver {
    pub(crate) fn start() -> Option<Self> {
        Self::start_until(None)
    }

    /// A process that answers until `deadline` and exits soon after it,
    /// and that a query stops on taking more memory than a bounded check
    /// is given.
    pub(crate) fn start_until(deadline: Option<Instant>) -> Option<Self> {
        Self::start_within(deadline, deadline.map(|_| MEGABYTES))
    }

    pub(super) fn start_within(deadline: Option<Instant>, megabytes: Option<u32>) -> Option<Self> {
        let mut command = Command::new("z3");
        command.args(["-in", "-smt2"]);
        if let Some(deadline) = deadline {
            let left = deadline.saturating_duration_since(Instant::now());
            command.arg(format!("-T:{}", left.as_secs() + 1));
        }
        if let Some(megabytes) = megabytes {
            command.arg(format!("-memory:{megabytes}"));
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .ok()?;
        let stdin = child.stdin.take()?;
        let stdout = BufReader::new(child.stdout.take()?);
        Some(Self {
            child,
            stdin,
            stdout,
            stats: Stats::default(),
            replies: FxHashMap::default(),
            horns: FxHashMap::default(),
            satisfied: None,
            second_satisfied: None,
            deadline,
            megabytes,
            sampler: None,
            bitwuzla: if bitwuzla::wanted() {
                Second::Unstarted
            } else {
                Second::Missing
            },
            misses: 0,
            exact: false,
            guessed: false,
            guesses: FxHashMap::default(),
            wholly: false,
            ahead: None,
            settled: false,
            held: None,
            counted: 0,
        })
    }

    /// Reads up to a marker echoed after the request, so that an error z3 prints is never
    /// taken as the reply to a later request. None when z3 has stopped; it then starts again.
    fn request(&mut self, request: &str) -> Option<Vec<String>> {
        let lines = self.exchange(request);
        if lines.is_none()
            && let Some(again) = Self::start_within(self.deadline, self.megabytes)
        {
            let mut old = std::mem::replace(self, again);
            self.stats = std::mem::take(&mut old.stats);
            self.replies = std::mem::take(&mut old.replies);
            self.horns = std::mem::take(&mut old.horns);
            self.exact = old.exact;
            self.guessed = old.guessed;
            self.guesses = std::mem::take(&mut old.guesses);
            self.wholly = old.wholly;
            self.ahead = old.ahead.take();
            self.settled = old.settled;
        }
        lines
    }

    pub(crate) fn expired(&self) -> bool {
        self.deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
    }

    fn exchange(&mut self, request: &str) -> Option<Vec<String>> {
        writeln!(self.stdin, "{request}\n(echo \"{END}\")").ok()?;
        self.stdin.flush().ok()?;
        let mut lines = Vec::new();
        loop {
            let mut line = String::new();
            if self.stdout.read_line(&mut line).ok()? == 0 {
                return None;
            }
            match line.trim() {
                END => return Some(lines),
                line => lines.push(line.to_owned()),
            }
        }
    }

    /// The reply to a request that ends in a check, whose counted work
    /// goes to the statistics.
    fn checked(&mut self, request: &str) -> Result<String, String> {
        let mut lines = self
            .request(&format!("{request}\n(get-info :rlimit)"))
            .ok_or("z3 stopped")?;
        if request.starts_with("(reset)") {
            self.counted = 0;
        }
        if let Some(units) = lines.last().and_then(|line| units(line)) {
            self.stats.units += units.saturating_sub(self.counted);
            self.counted = units;
            lines.pop();
        }
        if lines.iter().any(|line| line.starts_with("(error")) {
            return Err(lines.join(" "));
        }
        Ok(lines.join(" "))
    }

    fn reply(&mut self, request: &str) -> Result<String, String> {
        let lines = self.request(request).ok_or("z3 stopped")?;
        if lines.iter().any(|line| line.starts_with("(error")) {
            return Err(lines.join(" "));
        }
        Ok(lines.join(" "))
    }

    /// The reply to `query`, with the Booleans `names` in a model. A query
    /// asked again, its names being part of it, gets the reply it got.
    pub(super) fn values(
        &mut self,
        query: &str,
        rlimit: u64,
        strategy: Strategy,
        names: &[&str],
    ) -> Reply {
        let key = (digest(query, &names.join(" ")), strategy, rlimit);
        if let Some(reply) = self.replies.get(&key) {
            return reply.clone();
        }
        if !self.exact
            && let Some(reply) = self.guesses.get(&key)
        {
            return reply.clone();
        }
        // A proof of the abstraction stands. Its model's constants are given to the query;
        // when they do not satisfy it, the model still drops invariant candidates unless
        // [`Solver::exact`] is set, and a check that fails after such a guess is redone with it.
        if strategy == Strategy::WordLevel
            && let Some(abstracted) = super::abstraction::abstracted(query)
        {
            let started = Instant::now();
            let reply = match self.answer(&abstracted, rlimit, strategy, names) {
                Reply::Unsat => Some((Reply::Unsat, true)),
                Reply::Sat(guess) if !names.is_empty() => {
                    match self
                        .pinned(query)
                        .map(|pinned| self.answer(&pinned, rlimit, strategy, names))
                    {
                        Some(reply @ Reply::Sat(_)) => Some((reply, true)),
                        _ if self.exact => None,
                        _ => Some((Reply::Sat(guess), false)),
                    }
                }
                _ => None,
            };
            self.satisfied = None;
            self.stats.queries[0] += 1;
            self.stats.seconds[0] += started.elapsed().as_secs_f64();
            if let Some((reply, kept)) = reply {
                if kept {
                    self.replies.insert(key, reply.clone());
                } else {
                    self.guessed = true;
                    self.guesses.insert(key, reply.clone());
                }
                return reply;
            }
        }
        if strategy == Strategy::WordLevel
            && let Some(reply) = self.second(query, rlimit, names)
        {
            self.replies.insert(key, reply.clone());
            return reply;
        }
        if self.wholly
            && strategy == Strategy::WordLevel
            && let Some(wholly) = super::abstraction::abstracted_wholly(query)
        {
            let started = Instant::now();
            let reply = self.answer(&wholly, rlimit / 10, strategy, &[]);
            self.satisfied = None;
            self.stats.queries[0] += 1;
            self.stats.seconds[0] += started.elapsed().as_secs_f64();
            if matches!(reply, Reply::Unsat) {
                self.replies.insert(key, reply.clone());
                return reply;
            }
        }
        let started = Instant::now();
        let reply = self.answer(query, rlimit, strategy, names);
        let kind = match strategy {
            Strategy::WordLevel => 0,
            Strategy::Bounded => 1,
            Strategy::Integer => 3,
        };
        self.stats.queries[kind] += 1;
        self.stats.seconds[kind] += started.elapsed().as_secs_f64();
        if matches!(reply, Reply::Unknown(_)) {
            self.stats.undecided[kind] += 1;
        }
        self.replies.insert(key, reply.clone());
        reply
    }

    fn pinned(&mut self, query: &str) -> Option<String> {
        let constants: Vec<&str> = query
            .lines()
            .filter_map(|line| {
                let rest = line.strip_prefix("(declare-const ")?;
                let (name, sort) = rest.split_once(' ')?;
                sort.starts_with("(_ BitVec").then_some(name)
            })
            .collect();
        if constants.is_empty() {
            return None;
        }
        let text = self
            .reply(&format!("(get-value ({}))", constants.join(" ")))
            .ok()?;
        let values: Vec<&str> = text
            .split(|c: char| c.is_whitespace() || c == '(' || c == ')')
            .filter(|token| token.starts_with('#'))
            .collect();
        if values.len() != constants.len() {
            return None;
        }
        let mut pinned = query.to_owned();
        for (constant, value) in constants.iter().zip(values) {
            pinned.push_str(&format!("(assert (= {constant} {value}))\n"));
        }
        Some(pinned)
    }

    /// Whether the Horn clauses `text` are satisfiable. Clauses solved
    /// already, such as when equations checked again keep the same ones,
    /// get the reply they got.
    pub(super) fn horn(&mut self, text: &str, rlimit: u64) -> Reply {
        let key = (digest(text, ""), rlimit);
        if let Some(reply) = self.horns.get(&key) {
            return reply.clone();
        }
        self.horn_ahead(text, rlimit);
        match self.ahead.take() {
            Some((key, started, asked)) => self.horned(key, started, asked),
            None => Reply::Unknown(EXPIRED.to_owned()),
        }
    }

    /// Starts solving the Horn clauses `text` and returns at once.
    pub(super) fn horn_ahead(&mut self, text: &str, rlimit: u64) {
        let key = (digest(text, ""), rlimit);
        if self.horns.contains_key(&key) {
            return;
        }
        let seconds = match self.deadline {
            None => HORN_SECONDS,
            Some(deadline) => match deadline.checked_duration_since(Instant::now()) {
                Some(left) => {
                    HORN_SECONDS.min(u32::try_from(left.as_secs()).unwrap_or(u32::MAX) + 1)
                }
                None => return,
            },
        };
        self.ahead = Asked::start(text, rlimit, seconds).map(|asked| (key, Instant::now(), asked));
    }

    /// Whether clauses asked ahead have been found satisfiable, without waiting for z3.
    pub(super) fn horn_settled(&mut self) -> bool {
        if self
            .ahead
            .as_mut()
            .is_some_and(|(.., asked)| asked.finished())
        {
            self.horn_awaited();
        }
        self.settled
    }

    /// Waits for clauses asked ahead: whether they are satisfiable.
    pub(super) fn horn_awaited(&mut self) -> bool {
        if let Some((key, started, asked)) = self.ahead.take() {
            self.settled = matches!(self.horned(key, started, asked), Reply::Sat(_));
        }
        self.settled
    }

    pub(super) fn horn_dropped(&mut self) {
        self.ahead = None;
    }

    fn horned(&mut self, key: (Digest, u64), started: Instant, asked: Asked) -> Reply {
        let (reply, units) = asked.reply();
        self.stats.units += units;
        self.stats.queries[2] += 1;
        self.stats.seconds[2] += started.elapsed().as_secs_f64();
        if matches!(reply, Reply::Unknown(_)) {
            self.stats.undecided[2] += 1;
        }
        self.horns.insert(key, reply.clone());
        reply
    }

    pub(crate) fn answer(
        &mut self,
        query: &str,
        rlimit: u64,
        strategy: Strategy,
        names: &[&str],
    ) -> Reply {
        if self.expired() {
            return Reply::Unknown(EXPIRED.to_owned());
        }
        let original = query;
        let Some(query) = strategy.query(query) else {
            return Reply::Unknown(format!("no {strategy:?} form"));
        };
        self.satisfied = None;
        // z3's handler of Diophantine equations can run for hours on the
        // large constants of an integer query without counting the work
        // against the limit; it is left out of the integer strategy.
        let answer = match self.checked(&format!(
            "(reset)\n(set-option :rlimit {rlimit})\n(set-option :lp.dio {})\n{query}{}",
            strategy != Strategy::Integer,
            strategy.check()
        )) {
            Ok(answer) => answer,
            Err(printed) => return Reply::Unknown(printed),
        };
        match answer.as_str() {
            "unsat" => Reply::Unsat,
            "sat" if strategy == Strategy::Integer => {
                Reply::Unknown("a model over integers is not taken".to_owned())
            }
            "sat" => {
                self.satisfied = Some(original.to_owned());
                if names.is_empty() {
                    return Reply::Sat(Vec::new());
                }
                let text = match self.reply(&format!("(get-value ({}))", names.join(" "))) {
                    Ok(text) => text,
                    Err(printed) => return Reply::Unknown(printed),
                };
                let values = booleans(&text);
                if values.len() == names.len() {
                    Reply::Sat(values)
                } else {
                    Reply::Unknown(format!("no values: {text}"))
                }
            }
            answer => {
                let answer = answer.to_owned();
                let reason = self
                    .reply("(get-info :reason-unknown)")
                    .unwrap_or_else(|printed| printed);
                Reply::Unknown(format!("{answer} {reason}"))
            }
        }
    }

    /// A proof or a model is taken, except a model of a widened query, which need not be
    /// one of the query.
    pub(super) fn second(&mut self, query: &str, rlimit: u64, names: &[&str]) -> Option<Reply> {
        if self.expired() || self.misses >= MISSES || matches!(self.bitwuzla, Second::Missing) {
            return None;
        }
        let (text, widened) = bitwuzla::translate(query)?;
        if matches!(self.bitwuzla, Second::Unstarted) {
            self.bitwuzla = match Bitwuzla::start(self.megabytes) {
                Some(process) => Second::Running(process),
                None => Second::Missing,
            };
        }
        let Second::Running(process) = &mut self.bitwuzla else {
            return None;
        };
        // About as long as z3 takes for the same limit on these queries.
        let mut milliseconds = (rlimit / 10_000).max(100);
        if let Some(deadline) = self.deadline {
            let left = deadline
                .saturating_duration_since(Instant::now())
                .as_millis();
            milliseconds = milliseconds.min(u64::try_from(left).unwrap_or(u64::MAX).max(1));
        }
        self.second_satisfied = None;
        let started = Instant::now();
        let reply = process.values(&text, milliseconds, names);
        self.stats.queries[4] += 1;
        self.stats.seconds[4] += started.elapsed().as_secs_f64();
        self.misses = match &reply {
            Some(Reply::Unknown(_)) => self.misses + 1,
            _ => 0,
        };
        let taken = match reply {
            None => {
                self.bitwuzla = Second::Unstarted;
                None
            }
            Some(Reply::Unsat) => Some(Reply::Unsat),
            Some(Reply::Sat(values)) if !widened => {
                self.second_satisfied = Some(digest(query, ""));
                Some(Reply::Sat(values))
            }
            Some(_) => None,
        };
        if taken.is_none() {
            self.stats.undecided[4] += 1;
        }
        taken
    }

    /// A model of `query` with the first side's bit-vector inputs assumed to hold values drawn
    /// from `seed`; assumptions the query contradicts are left out, so the model is one of
    /// `query` itself.
    pub(crate) fn sample(
        &mut self,
        query: &str,
        rlimit: u64,
        names: &[&str],
        seed: u64,
    ) -> Option<Vec<bool>> {
        if self.expired() || names.is_empty() {
            return None;
        }
        let mut sampler = match self.sampler.take() {
            Some(sampler) => sampler,
            None => Box::new(Self::start_within(self.deadline, self.megabytes)?),
        };
        let started = Instant::now();
        let values = sampler.sample_here(query, rlimit, names, seed);
        self.stats.units += std::mem::take(&mut sampler.stats.units);
        self.sampler = Some(sampler);
        self.stats.queries[5] += 1;
        self.stats.seconds[5] += started.elapsed().as_secs_f64();
        if values.is_none() {
            self.stats.undecided[5] += 1;
        }
        values
    }

    fn sample_here(
        &mut self,
        query: &str,
        rlimit: u64,
        names: &[&str],
        seed: u64,
    ) -> Option<Vec<bool>> {
        let mut state = seed;
        let mut hints: Vec<String> = query
            .lines()
            .filter_map(|line| {
                let (symbol, sort) = line
                    .strip_prefix("(declare-const ")?
                    .strip_suffix(')')?
                    .split_once(' ')?;
                let width: u32 = sort
                    .strip_prefix("(_ BitVec ")?
                    .strip_suffix(')')?
                    .parse()
                    .ok()?;
                symbol.starts_with('a').then(|| {
                    // Small values and stack-like addresses besides any
                    // value, as constants and offsets in the code tend to be.
                    let value = match splitmix(&mut state) % 3 {
                        0 => splitmix(&mut state) & 0xff,
                        1 => 0x1000 + 8 * (splitmix(&mut state) & 0xff),
                        _ => splitmix(&mut state),
                    };
                    let value = value & (u64::MAX >> 64u32.saturating_sub(width));
                    format!("(= {symbol} (_ bv{value} {width}))")
                })
            })
            .collect();
        // z3 keeps the query between the tries of one sample and between samples of the same
        // query, so only the guesses are sent each time.
        let key = digest(query, &rlimit.to_string());
        let mut declared = match self.held {
            Some((held, declared)) if held == key => declared,
            _ => 0,
        };
        let mut load = if declared == 0 {
            format!(
                "(reset)\n(set-option :rlimit {rlimit})\n(set-option :produce-unsat-cores true)\n{query}"
            )
        } else {
            String::new()
        };
        // Each unsat core takes out at least one assumption; a few rounds
        // leave a consistent set or show sampling does not pay here.
        for _ in 0..5 {
            let first = declared;
            let guesses: String = hints
                .iter()
                .enumerate()
                .map(|(index, hint)| {
                    let index = first + index;
                    format!("(declare-const guess{index} Bool)(assert (= guess{index} {hint}))\n")
                })
                .collect();
            let assumed: Vec<String> = (first..first + hints.len())
                .map(|index| format!("guess{index}"))
                .collect();
            declared += hints.len().max(1);
            self.held = None;
            let answer = self
                .checked(&format!(
                    "{}{guesses}(check-sat-assuming ({}))",
                    std::mem::take(&mut load),
                    assumed.join(" ")
                ))
                .ok()?;
            self.held = Some((key, declared));
            match answer.as_str() {
                "sat" => {
                    let values = booleans(
                        &self
                            .reply(&format!("(get-value ({}))", names.join(" ")))
                            .ok()?,
                    );
                    return (values.len() == names.len()).then_some(values);
                }
                "unsat" => {
                    let core = self.reply("(get-unsat-core)").ok()?;
                    let core: Vec<usize> = core
                        .split(|c: char| c.is_whitespace() || c == '(' || c == ')')
                        .filter_map(|token| token.strip_prefix("guess")?.parse::<usize>().ok())
                        .filter_map(|index| index.checked_sub(first))
                        .collect();
                    if core.is_empty() {
                        return None;
                    }
                    hints = hints
                        .into_iter()
                        .enumerate()
                        .filter(|(index, _)| !core.contains(index))
                        .map(|(_, hint)| hint)
                        .collect();
                }
                _ => return None,
            }
        }
        None
    }

    /// The values of `symbols` in a model of `query`, which the solver
    /// found satisfiable. A reply recalled from an earlier ask leaves z3
    /// holding another query, which is then asked again.
    pub(crate) fn model(&mut self, query: &str, symbols: &[String]) -> String {
        if symbols.is_empty() {
            return String::new();
        }
        if self.second_satisfied == Some(digest(query, ""))
            && let Second::Running(process) = &mut self.bitwuzla
            && let Some(values) = process.model(symbols)
        {
            return values;
        }
        if self.satisfied.as_deref() != Some(query) {
            let wanted = digest(query, "");
            let asked = self
                .replies
                .iter()
                .find(|((asked, _, _), reply)| *asked == wanted && matches!(reply, Reply::Sat(_)))
                .map(|((_, strategy, rlimit), _)| (*strategy, *rlimit));
            let Some((strategy, rlimit)) = asked else {
                return "no model".to_owned();
            };
            if !matches!(self.answer(query, rlimit, strategy, &[]), Reply::Sat(_)) {
                return "no model".to_owned();
            }
        }
        self.reply(&format!("(get-value ({}))", symbols.join(" ")))
            .unwrap_or_else(|printed| printed)
    }
}

type Digest = [u8; 32];

fn digest(query: &str, names: &str) -> Digest {
    use sha2::Digest as _;
    let mut hasher = sha2::Sha256::new();
    hasher.update(query.as_bytes());
    hasher.update(names.as_bytes());
    hasher.finalize().into()
}

const EXPIRED: &str = "time limit";

/// z3 stops on a query that takes more, and the query is undecided. One query of the
/// Rust fixtures took five gigabytes within its minute.
const MEGABYTES: u32 = 1024;

const END: &str = "vlk-end";

impl Drop for Solver {
    fn drop(&mut self) {
        let _ = writeln!(self.stdin, "(exit)");
        let _ = self.stdin.flush();
        let _ = self.child.wait();
    }
}

/// The count in z3's `(:rlimit N)`.
pub(super) fn units(line: &str) -> Option<u64> {
    line.strip_prefix("(:rlimit ")?
        .strip_suffix(')')?
        .parse()
        .ok()
}

pub(super) fn booleans(text: &str) -> Vec<bool> {
    text.split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .filter_map(|token| match token {
            "true" => Some(true),
            "false" => Some(false),
            _ => None,
        })
        .collect()
}

/// The next value of a `SplitMix64` sequence.
fn splitmix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
