use rustc_hash::FxHashMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::time::Instant;

use super::horn::{Asked, HORN_SECONDS};
use crate::{Replies, Strategy};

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
    /// When the process stops answering: z3 exits by itself then, and every
    /// query after it is undecided.
    deadline: Option<Instant>,
    megabytes: Option<u32>,
    /// A second process for samples, which need unsat cores: z3 keeps
    /// that option through a reset, and the tactics that reduce bit-vector
    /// sizes refuse to run with it.
    sampler: Option<Box<Solver>>,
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
    /// Where replies are recalled from and kept.
    kept: Option<std::sync::Arc<dyn Replies>>,
    /// The equations that proved the model last checked, as `hints` writes them.
    pub(super) proof: Option<String>,
    /// What the model last checked takes on trust.
    pub(super) assumed: std::collections::BTreeSet<super::Assumption>,
}

#[derive(Debug, Clone, Default)]
pub struct Stats {
    pub blocks: usize,
    pub candidates: usize,
    /// Passes of the invariant inference over every edge.
    pub rounds: usize,
    /// Queries, undecided answers and seconds, by strategy: word-level,
    /// bounded, Horn, integer, and the states found with guessed inputs,
    /// undecided when none is.
    pub queries: [usize; 5],
    pub undecided: [usize; 5],
    pub seconds: [f64; 5],
    /// The work z3 counted against the queries' resource limits, which
    /// is the same on any machine.
    pub units: u64,
    /// The stages the check went through and when each began. The last one gave the verdict.
    pub stages: Vec<(&'static str, Instant)>,
}

impl Solver {
    pub(super) fn enter(&mut self, stage: &'static str) {
        self.stats.stages.push((stage, Instant::now()));
    }

    pub(crate) fn start() -> Option<Self> {
        Self::start_until(None)
    }

    /// The solver, recalling the replies `kept` holds and keeping its own there.
    pub(crate) fn keeping(mut self, kept: Option<std::sync::Arc<dyn Replies>>) -> Self {
        self.kept = kept;
        self
    }

    pub(super) fn keeps(&self) -> bool {
        self.kept.is_some()
    }

    /// The hint kept under `key`, or else the last one kept for `place`.
    pub(super) fn recalled_hint(&self, key: &Digest, place: &Digest) -> Option<String> {
        let kept = self.kept.as_ref()?;
        kept.recall(key).or_else(|| {
            let last = kept.recall(place)?;
            let mut key = Digest::default();
            for (byte, digits) in key.iter_mut().zip(last.as_bytes().chunks(2)) {
                *byte = u8::from_str_radix(std::str::from_utf8(digits).ok()?, 16).ok()?;
            }
            kept.recall(&key)
        })
    }

    pub(super) fn keep_hint(&self, key: &Digest, place: &Digest, hint: &str) {
        if let Some(kept) = &self.kept {
            kept.keep(key, hint);
            let key: String = key.iter().map(|byte| format!("{byte:02x}")).collect();
            // Recalled first, as a reply neither recalled nor new is not kept for the next run.
            if kept.recall(place).is_none_or(|last| last != key) {
                kept.keep(place, &key);
            }
        }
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
            deadline,
            megabytes,
            sampler: None,
            exact: false,
            guessed: false,
            guesses: FxHashMap::default(),
            wholly: false,
            ahead: None,
            settled: false,
            held: None,
            counted: 0,
            kept: None,
            proof: None,
            assumed: std::collections::BTreeSet::new(),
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
            self.kept = old.kept.take();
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
            let constants = if names.is_empty() {
                Vec::new()
            } else {
                bit_vector_constants(query)
            };
            let reply = match self.answer_pinning(&abstracted, rlimit, strategy, names, &constants)
            {
                (Reply::Unsat, _) => Some((Reply::Unsat, true)),
                (Reply::Sat(guess), values) if !names.is_empty() => {
                    match values
                        .and_then(|values| pinned(query, &constants, &values))
                        .map(|pinned| self.answer(&pinned, rlimit, strategy, names))
                    {
                        Some(reply @ Reply::Sat(_)) => Some((reply, true)),
                        _ if self.exact => None,
                        _ => Some((Reply::Sat(guess), false)),
                    }
                }
                _ => None,
            };
            // z3 holds a model of the query with its constants pinned, which is one of the
            // query, only after a reply kept as the query's.
            if !matches!(reply, Some((Reply::Sat(_), true))) {
                self.satisfied = None;
            } else if self.satisfied.is_some() {
                self.satisfied = Some(query.to_owned());
            }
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

    /// Whether the Horn clauses `text` are satisfiable. Clauses solved
    /// already, such as when equations checked again keep the same ones,
    /// get the reply they got.
    pub(super) fn horn(&mut self, text: &str, rlimit: u64) -> Reply {
        let key = (digest(text, ""), rlimit);
        if let Some(reply) = self.horns.get(&key) {
            return reply.clone();
        }
        if let Some(reply) = self.recalled_horn(key) {
            return reply;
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
        // Kept clauses are settled at once, as though z3 had answered them.
        if let Some(reply) = self.recalled_horn(key) {
            self.ahead = None;
            self.settled = matches!(reply, Reply::Sat(_));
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

    fn recalled_horn(&mut self, key: (Digest, u64)) -> Option<Reply> {
        let kept = self.kept.as_ref()?.recall(&horn_key(key))?;
        let (reply, _) = decoded(&kept)?;
        self.horns.insert(key, reply.clone());
        Some(reply)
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
        } else if let Some(kept) = &self.kept
            && let Some(text) = encoded(&reply, None)
        {
            kept.keep(&horn_key(key), &text);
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
        self.answer_pinning(query, rlimit, strategy, names, &[]).0
    }

    /// The reply to `query`, and with a model the text of the values `constants` take
    /// in it. A reply an earlier run kept for the same request is taken as it is.
    fn answer_pinning(
        &mut self,
        query: &str,
        rlimit: u64,
        strategy: Strategy,
        names: &[&str],
        constants: &[&str],
    ) -> (Reply, Option<String>) {
        if self.expired() {
            return (Reply::Unknown(EXPIRED.to_owned()), None);
        }
        let Some(request) = request(query, rlimit, strategy) else {
            return (Reply::Unknown(format!("no {strategy:?} form")), None);
        };
        self.satisfied = None;
        let key = kept_key(&["answer", &request, &names.join(" "), &constants.join(" ")]);
        if let Some(kept) = self.kept.as_ref().and_then(|kept| kept.recall(&key))
            && let Some(kept) = decoded(&kept)
        {
            return kept;
        }
        let (reply, values) = self.ask(&request, strategy, names, constants);
        // z3 may say it gave up rather than stop when the time runs out.
        let cut_short = matches!(reply, Reply::Unknown(_)) && self.expired();
        if let Some(kept) = &self.kept
            && !cut_short
            && let Some(text) = encoded(&reply, values.as_deref())
        {
            kept.keep(&key, &text);
        }
        if matches!(reply, Reply::Sat(_)) {
            self.satisfied = Some(query.to_owned());
        }
        (reply, values)
    }

    /// Asks z3 itself, which then holds the model of a satisfiable request.
    fn ask(
        &mut self,
        request: &str,
        strategy: Strategy,
        names: &[&str],
        constants: &[&str],
    ) -> (Reply, Option<String>) {
        let answer = match self.checked(request) {
            Ok(answer) => answer,
            Err(printed) => return (Reply::Unknown(printed), None),
        };
        let reply = match answer.as_str() {
            "unsat" => Reply::Unsat,
            "sat" if strategy == Strategy::Integer => Reply::Unknown(INTEGER_MODEL.to_owned()),
            "sat" if names.is_empty() => Reply::Sat(Vec::new()),
            "sat" => match self.reply(&format!("(get-value ({}))", names.join(" "))) {
                Ok(text) => {
                    let values = booleans(&text);
                    if values.len() == names.len() {
                        Reply::Sat(values)
                    } else {
                        Reply::Unknown(format!("no values: {text}"))
                    }
                }
                Err(printed) => Reply::Unknown(printed),
            },
            answer => {
                let answer = answer.to_owned();
                let reason = self
                    .reply("(get-info :reason-unknown)")
                    .unwrap_or_else(|printed| printed);
                Reply::Unknown(format!("{answer} {reason}"))
            }
        };
        let values = (matches!(reply, Reply::Sat(_)) && !constants.is_empty())
            .then(|| {
                self.reply(&format!("(get-value ({}))", constants.join(" ")))
                    .ok()
            })
            .flatten();
        (reply, values)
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
        // A sample is any model of the query, so one an earlier run found serves as well.
        let key = kept_key(&[
            "sample",
            query,
            &rlimit.to_string(),
            &names.join(" "),
            &seed.to_string(),
        ]);
        if let Some(kept) = self.kept.as_ref().and_then(|kept| kept.recall(&key))
            && let Some((Reply::Sat(values), _)) = decoded(&kept)
        {
            return Some(values);
        }
        let mut sampler = match self.sampler.take() {
            Some(sampler) => sampler,
            None => Box::new(Self::start_within(self.deadline, self.megabytes)?),
        };
        let started = Instant::now();
        let values = sampler.sample_here(query, rlimit, names, seed);
        self.stats.units += std::mem::take(&mut sampler.stats.units);
        self.sampler = Some(sampler);
        if let Some(kept) = &self.kept
            && let Some(values) = &values
            && let Some(text) = encoded(&Reply::Sat(values.clone()), None)
        {
            kept.keep(&key, &text);
        }
        self.stats.queries[4] += 1;
        self.stats.seconds[4] += started.elapsed().as_secs_f64();
        if values.is_none() {
            self.stats.undecided[4] += 1;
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

    /// The values of `symbols` in the model z3 holds of `query`, if it holds one: asking for
    /// no other query. Kept as the replies are, so that a check whose replies are all kept
    /// goes on from each as it did when z3 gave it.
    pub(super) fn held_model(&mut self, query: &str, symbols: &[&str]) -> Option<String> {
        if symbols.is_empty() {
            return None;
        }
        let key = kept_key(&["model", query, &symbols.join(" ")]);
        if self.satisfied.as_deref() != Some(query) {
            return self.kept.as_ref()?.recall(&key);
        }
        let values = self
            .reply(&format!("(get-value ({}))", symbols.join(" ")))
            .ok()?;
        if let Some(kept) = &self.kept {
            kept.keep(&key, &values);
        }
        Some(values)
    }

    /// The values of `symbols` in a model of `query`, which the solver
    /// found satisfiable. A reply recalled from an earlier ask leaves z3
    /// holding another query, which is then asked again.
    pub(crate) fn model(&mut self, query: &str, symbols: &[String]) -> String {
        if symbols.is_empty() {
            return String::new();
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
            let Some(request) = request(query, rlimit, strategy) else {
                return "no model".to_owned();
            };
            self.satisfied = None;
            if !matches!(self.ask(&request, strategy, &[], &[]).0, Reply::Sat(_)) {
                return "no model".to_owned();
            }
            self.satisfied = Some(query.to_owned());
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

const INTEGER_MODEL: &str = "a model over integers is not taken";

/// What z3 is sent for `query` with `strategy`, everything its reply depends on but the
/// solver itself. z3's handler of Diophantine equations can run for hours on the large
/// constants of an integer query without counting the work against the limit; it is
/// left out of the integer strategy.
fn request(query: &str, rlimit: u64, strategy: Strategy) -> Option<String> {
    let query = strategy.query(query)?;
    Some(format!(
        "(reset)\n(set-option :rlimit {rlimit})\n(set-option :lp.dio {})\n{query}{}",
        strategy != Strategy::Integer,
        strategy.check()
    ))
}

/// The reply [`Solver::answer`] would take from `replies` for `query`, asking for no
/// values; none when it would ask z3.
pub(crate) fn recalled(
    replies: &dyn Replies,
    query: &str,
    rlimit: u64,
    strategy: Strategy,
) -> Option<Reply> {
    let Some(request) = request(query, rlimit, strategy) else {
        return Some(Reply::Unknown(format!("no {strategy:?} form")));
    };
    let kept = replies.recall(&kept_key(&["answer", &request, "", ""]))?;
    decoded(&kept).map(|(reply, _)| reply)
}

fn horn_key((digest, rlimit): (Digest, u64)) -> Digest {
    kept_key(&["horn", &format!("{digest:?}"), &rlimit.to_string()])
}

/// The key of a reply kept across runs: a digest of the parts of what was asked.
pub(super) fn kept_key(parts: &[&str]) -> Digest {
    use sha2::Digest as _;
    let mut hasher = sha2::Sha256::new();
    for part in parts {
        hasher.update((part.len() as u64).to_le_bytes());
        hasher.update(part.as_bytes());
    }
    hasher.finalize().into()
}

/// A reply as it is kept: one that any run asking the same would get. An undecided
/// reply is kept only when z3 ran out of the request's own work limit or found a model
/// over integers, which the request alone decides; one cut short by the time limit,
/// memory, an error or a stopped process is not.
fn encoded(reply: &Reply, values: Option<&str>) -> Option<String> {
    Some(match reply {
        Reply::Unsat => "unsat".to_owned(),
        Reply::Sat(found) => {
            let bits: String = found
                .iter()
                .map(|&bit| if bit { '1' } else { '0' })
                .collect();
            match values {
                Some(values) => format!("sat {bits} {values}"),
                None => format!("sat {bits}"),
            }
        }
        Reply::Unknown(reason)
            if reason == INTEGER_MODEL || reason == "unknown (:reason-unknown \"canceled\")" =>
        {
            format!("unknown {reason}")
        }
        Reply::Unknown(_) => return None,
    })
}

fn decoded(text: &str) -> Option<(Reply, Option<String>)> {
    let (kind, rest) = text.split_once(' ').unwrap_or((text, ""));
    Some(match kind {
        "unsat" => (Reply::Unsat, None),
        "sat" => {
            let (bits, values) = match rest.split_once(' ') {
                Some((bits, values)) => (bits, Some(values.to_owned())),
                None => (rest, None),
            };
            let found = bits
                .chars()
                .map(|bit| match bit {
                    '1' => Some(true),
                    '0' => Some(false),
                    _ => None,
                })
                .collect::<Option<Vec<bool>>>()?;
            (Reply::Sat(found), values)
        }
        "unknown" => (Reply::Unknown(rest.to_owned()), None),
        _ => return None,
    })
}

/// The bit-vector constants `query` declares.
fn bit_vector_constants(query: &str) -> Vec<&str> {
    query
        .lines()
        .filter_map(|line| {
            let rest = line.strip_prefix("(declare-const ")?;
            let (name, sort) = rest.split_once(' ')?;
            sort.starts_with("(_ BitVec").then_some(name)
        })
        .collect()
}

/// `query` with each of `constants` fixed to its value in `values`, z3's reply to
/// getting their values in a model.
fn pinned(query: &str, constants: &[&str], values: &str) -> Option<String> {
    if constants.is_empty() {
        return None;
    }
    let values: Vec<&str> = values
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
