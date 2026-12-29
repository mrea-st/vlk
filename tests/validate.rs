//! Checks with z3 every rewrite the passes apply while decompiling the fixtures:
//! `cargo test --profile release-test --features validate --test validate`. Environment:
//! - `VLK_VALIDATE_FIXTURES`: comma-separated parts of the fixture paths to run.
//! - `VLK_VALIDATE_SHARD`: `i/n` runs the i-th of n shares of the fixtures, counting from 0.
//! - `VLK_VALIDATE_TIMES`: what an earlier run left in `target/validate-times.tsv`, by whose
//!   times the shares are made even.
//! - `VLK_VALIDATE_APPLICATIONS`: comma-separated applications to check whole, alone,
//!   each the entry of its function in hexadecimal and its place there, as `0x1f00:12`.
//! - `VLK_VALIDATE_WORKERS`: checks run at once; the processor count by default.
//! - `VLK_VALIDATE_SECONDS`: limit of one whole check, 60 by default, none when 0.
//! - `VLK_VALIDATE_RETRY`: when set, whole checks an earlier build of the checks left
//!   undecided are run again.
//! - `VLK_VALIDATE_CHANGED`: when set, a whole check any build of the checks proved is
//!   not run again, so only what the passes now do otherwise is checked.
//!
//! The solver's replies are kept in `target/validate-kept` under everything they depend
//! on, and a check runs whole again unless a build of the same checks proved it, taking
//! the replies to what it asks again: a change to the checks changes only what is
//! asked. A whole check left undecided is not run again after the checks change: it
//! proves nothing, and running out of time on it again costs the most.
#![cfg(feature = "validate")]

mod common;

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use vlk::service::OpenOptions;
use vlk::service::{Binary, CacheLocation};
use vlk::validate::product::{self, Application, Assumption, Verdict};
use vlk::validate::{self, Answer, Strategy};

/// Solver work allowed for one query, independent of system load.
const RLIMIT: u64 = 50_000_000;
/// Statement checks taking at least this many seconds are listed.
const SLOW_SECONDS: f64 = 5.0;
/// Statement checks taking at least this many seconds are saved whole.
const SAVED_SECONDS: f64 = 60.0;
/// Solver work allowed for a query with bounds propagation, and for the
/// Horn query.
const BOUNDED_RLIMIT: u64 = 1_000_000_000;
const SECONDS: u64 = 60;
/// Seconds of checks above which a fixture is shared between shards.
const SHARED_SECONDS: u64 = 1800;
/// The strategies a statement check tries, in turn while they leave it undecided.
const STRATEGIES: [Strategy; 2] = [Strategy::WordLevel, Strategy::Integer];
/// Held by a test while it records pass applications: a process has one record.
static RECORDING: Mutex<()> = Mutex::new(());

/// The functions of a fixture one shard checks: the `index`-th of `count` shares.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Share {
    index: u64,
    count: u64,
}

impl Share {
    const WHOLE: Share = Share { index: 0, count: 1 };

    /// Whether the function entered at `entry` is in this share. The entry is hashed,
    /// since entries are aligned and share their low bits.
    fn holds(self, entry: u64) -> bool {
        (entry.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) % self.count == self.index
    }
}

impl std::fmt::Display for Share {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.count == 1 {
            return Ok(());
        }
        write!(f, " share {}/{}", self.index, self.count)
    }
}

#[derive(Default)]
struct Sites {
    statements: usize,
    deferred: usize,
    proved: usize,
    not_proved: usize,
    unknown: usize,
    unsure: BTreeMap<&'static str, usize>,
    facts_held: usize,
    facts_refuted: usize,
    unchecked: BTreeMap<&'static str, usize>,
    /// Proved applications by what their proof takes on trust.
    assumed: BTreeMap<Assumption, usize>,
}

/// Decompiles every function of `fixture`, without the analysis cache: a
/// cached analysis skips the passes it would check; and calls `each` after
/// each function. Gives why the fixture did not open, or each function that did not
/// decompile or whose passes were not observed, with the reason.
fn decompile(fixture: &std::path::Path, each: &mut dyn FnMut()) -> Vec<String> {
    let options = OpenOptions {
        cache: Some(CacheLocation::Enabled(false)),
        ..OpenOptions::default()
    };
    let path = common::fixtures_dir().join(fixture);
    let mut binary = match Binary::open_with(&path, &options) {
        Ok(binary) => binary,
        Err(error) => return vec![format!("does not open: {error}")],
    };
    let image = binary.image();
    validate::constant_data(
        image
            .fixed_data()
            .into_iter()
            .map(|(start, bytes)| (start, bytes.to_vec()))
            .collect(),
    );
    validate::loaded_sections(
        image
            .sections
            .iter()
            .filter(|section| section.loaded)
            .map(|section| (section.vaddr, section.vaddr.saturating_add(section.size)))
            .collect(),
    );
    // What an object calls outside itself has an address here and no code.
    let addresses: Vec<u64> = image
        .functions
        .values()
        .filter(|function| {
            !function.is_import_stub() || image.read_vaddr(function.addr, 1).is_some()
        })
        .map(|function| function.addr)
        .collect();
    let mut failed = Vec::new();
    for address in addresses {
        match binary.decompile(address, None) {
            Ok(_) => {
                let seen = validate::seen(address);
                if seen.analyses != 1 || !seen.printed {
                    failed.push(format!("{address:#x} is not observed once: {seen:?}"));
                }
            }
            Err(error) => failed.push(format!("{address:#x} does not decompile: {error}")),
        }
        each();
    }
    failed
}

fn saved(directory: &std::path::Path, application: &Application) -> std::path::PathBuf {
    saved_at(directory, &application.tag, application.index)
}

fn saved_at(
    directory: &std::path::Path,
    tag: &str,
    index: validate::ApplicationKey,
) -> std::path::PathBuf {
    let tag: String = tag
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    directory.join(format!(
        "not-proved-{tag}-{:x}-{}.txt",
        index.function, index.index
    ))
}

/// The solver's replies, kept by [`validate::Replies`] under everything a reply depends
/// on but z3 itself, in a file named by z3's version; and the applications proved, each
/// with the source of the checks that did, and those left undecided, in files named by
/// the solver and the limits. A run removes the other files, and writes the replies it used,
/// or, when it reuses proofs, those the shared store lacks.
struct Kept {
    replies: std::sync::Arc<Replies>,
    /// The proofs this run takes, by application, and the file of them.
    proved: Mutex<FxHashMap<String, Proof>>,
    proved_file: Mutex<std::fs::File>,
    /// Whole checks left undecided by any build of the checks, with the solver and
    /// limits of this run; none when they are to be run again.
    undecided: Mutex<FxHashMap<String, serde_json::Value>>,
    /// Those a run that checks the undecided ones again found undecided.
    again: FxHashSet<String>,
    undecided_file: Mutex<std::fs::File>,
    /// Statements the kept replies decided, whole checks not run again because a run
    /// left them undecided, and whole checks an earlier run proved.
    reused: [AtomicUsize; 3],
}

/// The file of a run that leaves the shared replies out of its own.
const CARRIED: &str = "carried";

/// Each reply with whether it is filed: in this run's file, or in the shared one that is kept.
struct Replies {
    replies: Mutex<FxHashMap<String, (String, bool)>>,
    file: Mutex<std::fs::File>,
    recalled: AtomicUsize,
}

impl Replies {
    fn append(&self, key: &str, reply: &str) {
        let line = serde_json::json!({ "reply": key, "text": reply });
        let mut file = self.file.lock().expect("kept replies");
        std::io::Write::write_all(&mut *file, format!("{line}\n").as_bytes())
            .expect("keep a reply");
    }
}

impl validate::Replies for Replies {
    fn recall(&self, key: &validate::Digest) -> Option<String> {
        let key = hex(key);
        let mut replies = self.replies.lock().expect("kept replies");
        let (reply, used) = replies.get_mut(&key)?;
        if !std::mem::replace(used, true) {
            self.append(&key, reply);
        }
        self.recalled.fetch_add(1, Ordering::Relaxed);
        Some(reply.clone())
    }

    fn keep(&self, key: &validate::Digest, reply: &str) {
        let key = hex(key);
        let mut replies = self.replies.lock().expect("kept replies");
        let before = replies.insert(key.clone(), (reply.to_owned(), true));
        if before.is_none_or(|(before, _)| before != reply) {
            self.append(&key, reply);
        }
    }
}

impl Kept {
    fn open() -> Self {
        use sha2::Digest as _;
        let solver = std::process::Command::new("z3")
            .arg("-version")
            .output()
            .expect("z3 runs")
            .stdout;
        let limits = format!(
            "{RLIMIT} {BOUNDED_RLIMIT} {:?}",
            STRATEGIES.map(|strategy| strategy.check())
        );
        let digest = |limits: &str| {
            let mut context = sha2::Sha256::new();
            context.update(&solver);
            context.update(limits.as_bytes());
            hex(&context.finalize().into())
        };
        let name = format!("replies-{}.jsonl", digest(""));
        let proved_name = format!("proved-{}.jsonl", digest(&limits));
        let undecided_name = format!("undecided-{}.jsonl", digest(&limits));
        let directory = common::root().join("target/validate-kept");
        std::fs::create_dir_all(&directory).expect("create target/validate-kept");
        // What every job of an earlier run kept, put there by the workflow.
        let shared_directory = common::root().join("target/validate-kept-shared");
        let read = |name: &str| {
            [shared_directory.join(name), directory.join(name)]
                .map(|path| std::fs::read_to_string(path).unwrap_or_default())
        };
        let [shared, own] = read(&name).map(|lines| replies(&lines));
        let changed = std::env::var("VLK_VALIDATE_CHANGED").is_ok_and(|set| !set.is_empty());
        let lines = read(&proved_name);
        let proved = proofs(lines.iter().flat_map(|lines| lines.lines()), changed);
        // The workflow keeps the shared proofs after a run that takes those of any checks.
        let filed = if changed {
            proofs(lines[0].lines(), true)
        } else {
            FxHashMap::default()
        };
        for entry in std::fs::read_dir(&directory)
            .expect("list target/validate-kept")
            .flatten()
        {
            if entry.file_name() != undecided_name.as_str() {
                let _ = std::fs::remove_file(entry.path());
            }
        }
        let mut file = std::fs::File::create(directory.join(&name)).expect("open the kept replies");
        // A run that takes proofs does not ask again what they rest on, so every reply is
        // kept for the run after a change to the checks; that run asks everything, and
        // what it keeps is what the checks now ask. The shared replies are not written
        // again: `CARRIED` has the workflow keep them.
        let carries = !proved.is_empty();
        if carries {
            std::fs::write(directory.join(CARRIED), "").expect("mark the replies as kept");
            for (key, reply) in &own {
                if shared.get(key) != Some(reply) {
                    let line = serde_json::json!({ "reply": key, "text": reply });
                    std::io::Write::write_all(&mut file, format!("{line}\n").as_bytes())
                        .expect("keep a reply");
                }
            }
        }
        let replies = shared
            .into_iter()
            .chain(own)
            .map(|(key, reply)| (key, (reply, carries)))
            .collect();
        let mut proved_file =
            std::fs::File::create(directory.join(&proved_name)).expect("open the proved checks");
        let fresh = proved.iter().filter(|(key, proof)| {
            (filed.get(*key)).is_none_or(|filed| filed.checks != proof.checks)
        });
        for (key, proof) in fresh {
            std::io::Write::write_all(&mut proved_file, proof.line(key).as_bytes())
                .expect("keep a proved check");
        }
        let undecided_path = directory.join(&undecided_name);
        let retry = std::env::var("VLK_VALIDATE_RETRY").is_ok_and(|retry| !retry.is_empty());
        let lines = read(&undecided_name);
        let undecided = carried(lines.iter().flat_map(|lines| lines.lines()), retry);
        let again = if retry {
            carried(lines.iter().flat_map(|lines| lines.lines()), false)
                .into_keys()
                .collect()
        } else {
            FxHashSet::default()
        };
        if retry {
            let marks: String = undecided
                .keys()
                .map(|key| format!("{}\n", proved_mark(key)))
                .collect();
            std::fs::write(&undecided_path, marks).expect("keep the proved checks");
        }
        let undecided_file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&undecided_path)
            .expect("open the undecided checks");
        Self {
            replies: std::sync::Arc::new(Replies {
                replies: Mutex::new(replies),
                file: Mutex::new(file),
                recalled: AtomicUsize::new(0),
            }),
            proved: Mutex::new(proved),
            proved_file: Mutex::new(proved_file),
            undecided: Mutex::new(undecided),
            again,
            undecided_file: Mutex::new(undecided_file),
            reused: Default::default(),
        }
    }

    /// How many solver replies and verdicts the run has not had to ask for again.
    fn found(&self) -> usize {
        self.replies.recalled.load(Ordering::Relaxed)
            + self.reused[1].load(Ordering::Relaxed)
            + self.reused[2].load(Ordering::Relaxed)
    }

    /// An application's verdict, when a build of the same checks proved it, or a run ran
    /// out of time on it with no more time than `seconds` allows; any other is found
    /// again, for what it reports.
    fn application(
        &self,
        key: &validate::Digest,
        seconds: Option<u64>,
    ) -> Option<(Verdict, BTreeSet<Assumption>)> {
        if let Some(proof) = self.proved.lock().expect("proved checks").get(&hex(key)) {
            self.reused[2].fetch_add(1, Ordering::Relaxed);
            return Some((Verdict::Proved, proof.assumed.clone()));
        }
        let kept = self
            .undecided
            .lock()
            .expect("undecided checks")
            .get(&hex(key))?
            .clone();
        let allowed = kept["seconds"].as_u64()?;
        if seconds.is_none_or(|seconds| seconds > allowed) {
            return None;
        }
        let verdict = Verdict::Unknown {
            what: kept["what"].as_str()?.to_owned(),
            reason: kept["reason"].as_str()?.to_owned(),
        };
        self.reused[1].fetch_add(1, Ordering::Relaxed);
        Some((verdict, BTreeSet::new()))
    }

    /// Whether an earlier run proved the check in much of the time allowed, or left it
    /// undecided and this run checks it again.
    fn marked(&self, key: &validate::Digest) -> bool {
        if self.again.contains(&hex(key)) {
            return true;
        }
        let undecided = self.undecided.lock().expect("undecided checks");
        undecided
            .get(&hex(key))
            .is_some_and(|kept| kept["verdict"] == "proved")
    }

    /// `elapsed` is the time the check took, in seconds.
    fn keep_application(
        &self,
        key: &validate::Digest,
        product::Check {
            verdict, assumed, ..
        }: &product::Check,
        seconds: Option<u64>,
        elapsed: f64,
    ) {
        if matches!(verdict, Verdict::Proved) {
            let proof = Proof {
                checks: validate::SOURCE.to_owned(),
                assumed: assumed.clone(),
            };
            let line = proof.line(&hex(key));
            let mut proved = self.proved.lock().expect("proved checks");
            if proved.insert(hex(key), proof).is_none() {
                let mut file = self.proved_file.lock().expect("proved checks");
                std::io::Write::write_all(&mut *file, line.as_bytes())
                    .expect("keep a proved check");
            }
        }
        let mut line = match (verdict, seconds) {
            (Verdict::Proved, _) => serde_json::json!({ "verdict": "proved" }),
            (Verdict::Unknown { what, reason }, Some(seconds)) => serde_json::json!({
                "verdict": "undecided",
                "seconds": seconds,
                "what": what,
                "reason": reason,
            }),
            _ => return,
        };
        line["application"] = hex(key).into();
        let mut undecided = self.undecided.lock().expect("undecided checks");
        let was_proved = undecided
            .get(&hex(key))
            .is_some_and(|kept| kept["verdict"] == "proved");
        // A check proved in much of the time allowed may run out of it another
        // time: it is marked, so that it is never left out as undecided.
        let filed = match verdict {
            Verdict::Unknown { .. } if !was_proved => Some(line.to_string()),
            Verdict::Proved
                if !was_proved && (undecided.contains_key(&hex(key)) || near(elapsed, seconds)) =>
            {
                Some(proved_mark(&hex(key)))
            }
            _ => None,
        };
        if let Some(filed) = filed {
            let mut file = self.undecided_file.lock().expect("undecided checks");
            std::io::Write::write_all(&mut *file, format!("{filed}\n").as_bytes())
                .expect("keep an undecided check");
            let mut filed: serde_json::Value = serde_json::from_str(&filed).expect("a kept line");
            filed["application"].take();
            undecided.insert(hex(key), filed);
        }
    }
}

/// The solver's replies in the lines of a file.
fn replies(lines: &str) -> FxHashMap<String, String> {
    // A line a run cut short does not parse and is passed over.
    let read = |line: &str| {
        let kept: serde_json::Value = serde_json::from_str(line).ok()?;
        Some((
            kept["reply"].as_str()?.to_owned(),
            kept["text"].as_str()?.to_owned(),
        ))
    };
    lines.lines().filter_map(read).collect()
}

/// The whole checks filed apart from the source: those left undecided, and those
/// marked as proved, which are run whatever else is filed of them. A run that
/// checks the undecided ones again keeps only the marks.
fn carried<'a>(
    lines: impl Iterator<Item = &'a str>,
    retry: bool,
) -> FxHashMap<String, serde_json::Value> {
    let mut undecided: FxHashMap<String, serde_json::Value> = FxHashMap::default();
    // A line a run cut short does not parse and is passed over.
    for line in lines {
        let Ok(mut kept) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        let Some(key) = kept["application"].take().as_str().map(str::to_owned) else {
            continue;
        };
        let proved = |kept: &serde_json::Value| kept["verdict"] == "proved";
        if proved(&kept) || !(retry || undecided.get(&key).is_some_and(proved)) {
            undecided.insert(key, kept);
        }
    }
    undecided
}

/// How many times longer one machine of the workflow may take for a check than
/// another. Of 3,630 checks of twenty seconds or more, a second run took between
/// 0.50 and 1.86 times the first run's time.
const SLOWER: u64 = 4;

/// How many times longer a marked check may take: a few of the largest functions need
/// more than `SLOWER` times the run's time on every machine of the workflow.
const LONGER: u64 = 10;

/// The time a check gets: `LONGER` times the run's when an earlier run proved it near
/// that, so that a slower machine proves it too, or left it undecided.
fn allowed(seconds: Option<u64>, marked: bool) -> Option<u64> {
    seconds.map(|seconds| if marked { LONGER * seconds } else { seconds })
}

/// Whether a check proved in `elapsed` seconds could run out of `seconds` on a
/// slower machine.
fn near(elapsed: f64, seconds: Option<u64>) -> bool {
    seconds.is_some_and(|seconds| elapsed * SLOWER as f64 >= seconds as f64)
}

#[test]
fn a_check_proved_near_the_limit_gets_more_time() {
    assert_eq!(allowed(Some(60), false), Some(60));
    assert_eq!(allowed(Some(60), true), Some(600));
    assert_eq!(allowed(None, true), None);
    assert!(near(15.0, Some(60)));
    assert!(!near(14.9, Some(60)));
    assert!(!near(1e9, None));
}

#[test]
fn a_check_marked_as_proved_is_not_carried_as_undecided() {
    let undecided = |key: &str| {
        serde_json::json!({
            "application": key, "verdict": "undecided", "seconds": 60, "what": "", "reason": "",
        })
        .to_string()
    };
    let lines = [
        undecided("a"),
        proved_mark("a"),
        proved_mark("b"),
        undecided("b"),
        undecided("c"),
        "{\"application\": \"d\", \"verd".to_owned(),
    ];
    for reversed in [false, true] {
        let mut lines: Vec<&str> = lines.iter().map(String::as_str).collect();
        if reversed {
            lines.reverse();
        }
        let kept = carried(lines.iter().copied(), false);
        assert_eq!(kept.len(), 3);
        assert_eq!(kept["a"]["verdict"], "proved");
        assert_eq!(kept["b"]["verdict"], "proved");
        assert_eq!(kept["c"]["verdict"], "undecided");
        assert_eq!(kept["c"]["seconds"], 60);
        let retried = carried(lines.iter().copied(), true);
        assert_eq!(retried.len(), 2, "{retried:?}");
        assert!(retried.values().all(|kept| kept["verdict"] == "proved"));
    }
}

#[test]
fn proofs_of_other_checks_are_taken_only_on_request() {
    let proof = |checks: &str| Proof {
        checks: checks.to_owned(),
        assumed: BTreeSet::new(),
    };
    let lines = [
        proof("other").line("a"),
        proof(validate::SOURCE).line("a"),
        proof("other").line("a"),
        proof("other").line("b"),
        "{\"proved\": \"c\", \"che".to_owned(),
    ];
    let read = |any| proofs(lines.iter().map(String::as_str), any);
    assert_eq!(read(false).into_keys().collect::<Vec<_>>(), ["a"]);
    let any = read(true);
    assert_eq!(any.len(), 2);
    assert_eq!(any["a"].checks, validate::SOURCE);
    assert_eq!(any["b"].checks, "other");
}

/// That a build of the checks proved an application, and what it took for granted.
struct Proof {
    /// The digest of the source of those checks.
    checks: String,
    assumed: BTreeSet<Assumption>,
}

impl Proof {
    /// The line that keeps the proof of the application under `key`.
    fn line(&self, key: &str) -> String {
        let assumed: Vec<String> = self.assumed.iter().map(Assumption::to_string).collect();
        format!(
            "{}\n",
            serde_json::json!({ "proved": key, "checks": self.checks, "assumed": assumed })
        )
    }
}

/// The proofs filed: those of these checks, and with `any` those of every build. These
/// checks' own proof of an application stands before another's.
fn proofs<'a>(lines: impl Iterator<Item = &'a str>, any: bool) -> FxHashMap<String, Proof> {
    let mut proofs = FxHashMap::default();
    // A line a run cut short does not parse and is passed over.
    let read = |line: &str| {
        let kept: serde_json::Value = serde_json::from_str(line).ok()?;
        let assumed = kept["assumed"].as_array()?.iter();
        let proof = Proof {
            checks: kept["checks"].as_str()?.to_owned(),
            assumed: assumed
                .map(|text| Assumption::named(text.as_str()?))
                .collect::<Option<_>>()?,
        };
        Some((kept["proved"].as_str()?.to_owned(), proof))
    };
    for (key, proof) in lines.filter_map(read) {
        if proof.checks == validate::SOURCE {
            proofs.insert(key, proof);
        } else if any {
            proofs.entry(key).or_insert(proof);
        }
    }
    proofs
}

fn proved_mark(key: &str) -> String {
    serde_json::json!({ "application": key, "verdict": "proved" }).to_string()
}

fn hex(digest: &validate::Digest) -> String {
    digest.iter().map(|byte| format!("{byte:02x}")).collect()
}

struct Checked {
    site: &'static str,
    index: validate::ApplicationKey,
    /// The entry of the function the application rewrote.
    function: Option<u64>,
    verdict: Verdict,
    assumed: BTreeSet<Assumption>,
}

fn named(verdict: &Verdict) -> &'static str {
    match verdict {
        Verdict::Proved => "proved",
        Verdict::NotProved { .. } => "not proved",
        Verdict::Unsure { .. } => "unsure",
        Verdict::Unknown { .. } => "undecided",
        Verdict::Unchecked(_) => "unchecked",
    }
}

/// Ends the process when dropped by a panic.
struct EndRunOnPanic;

impl Drop for EndRunOnPanic {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!("a check panicked; the run ends here");
            std::process::exit(1);
        }
    }
}

/// Checks `application` in at most `seconds`, writing a line to `profile`:
/// where the solver work went, for finding what makes a run slow; and
/// saving it to `directory` when it is not proved.
fn check_one(
    application: &Application,
    seconds: Option<u64>,
    profile: &Mutex<std::fs::File>,
    directory: &std::path::Path,
    kept: Option<&Kept>,
) -> Checked {
    let kept = kept.map(|kept| (kept, application.key()));
    if let Some((kept, key)) = &kept
        && let Some((verdict, assumed)) = kept.application(key, seconds)
    {
        return Checked {
            site: application.site,
            index: application.index,
            function: application.before.first().map(|block| block.start),
            verdict,
            assumed,
        };
    }
    let marked = kept.as_ref().is_some_and(|(kept, key)| kept.marked(key));
    let seconds = allowed(seconds, marked);
    let started = std::time::Instant::now();
    let check = product::check_measured(
        application,
        RLIMIT,
        BOUNDED_RLIMIT,
        seconds,
        kept.map(|(kept, _)| kept.replies.clone() as _).as_ref(),
    );
    if let Some((kept, key)) = &kept {
        kept.keep_application(key, &check, seconds, started.elapsed().as_secs_f64());
    }
    let product::Check {
        verdict,
        assumed,
        stats,
    } = check;
    let ends = stats.stages.iter().skip(1).map(|&(_, began)| began);
    let stages: Vec<String> = stats
        .stages
        .iter()
        .zip(ends.chain([std::time::Instant::now()]))
        .map(|((stage, began), end)| format!("{stage} {:.1}", (end - *began).as_secs_f64()))
        .collect();
    let line = format!(
        "{}\t{}\t{}\t{:.1}\t{}\t{}\t{}\t{:?}\t{:?}\t{:?}\t{}\t{}\t{}\n",
        application.tag,
        application.site,
        application.index,
        started.elapsed().as_secs_f64(),
        stats.blocks,
        stats.candidates,
        stats.rounds,
        stats.queries,
        stats.undecided,
        stats.seconds.map(|seconds| seconds.round()),
        stats.units,
        named(&verdict),
        stages.join(", ")
    );
    if let Verdict::NotProved { what, state } | Verdict::Unsure { what, state, .. } = &verdict {
        std::fs::write(
            saved(directory, application),
            format!(
                "{} in {} (application {})\n{what}\nstate: {state}\n\nbefore:\n{:#?}\n\nafter:\n{:#?}\n",
                application.site,
                application.tag,
                application.index,
                application.before,
                application.after
            ),
        )
        .expect("save the application");
    }
    let mut file = profile.lock().expect("profile");
    std::io::Write::write_all(&mut *file, line.as_bytes()).expect("write the profile");
    Checked {
        site: application.site,
        index: application.index,
        function: application.before.first().map(|block| block.start),
        verdict,
        assumed,
    }
}

/// The milliseconds an earlier run took on each share of a fixture.
type Times = BTreeMap<(String, Share), u64>;

/// Reads `target/validate-times.tsv` of an earlier run: a fixture, the index and count of the
/// share, and the milliseconds.
fn times(text: &str) -> Times {
    text.lines()
        .map(|line| {
            let mut columns = line.split('\t');
            let fixture = columns.next().expect("a fixture").to_owned();
            let mut number = || {
                let column = columns.next().expect("three numbers");
                column.parse().expect("a number")
            };
            let share = Share {
                index: number(),
                count: number(),
            };
            ((fixture, share), number())
        })
        .collect()
}

/// The fixtures of shard `index` of `count`, by the time `times` gives a share with those
/// repeating it. A share it lacks counts by the seconds a run without kept answers
/// took on each, from the progress lines ("N/M fixture: …, Ss of Ts"); one not listed
/// counts as the median of those listed. A fixture listed with another whose checks it repeats runs
/// right after that one in its shard, finding the answers kept, and is listed with the
/// seconds of such a run. A fixture taking, with those repeating it, more than
/// [`SHARED_SECONDS`] is split by function into shares of at most that. Each share goes,
/// largest first, to the shard with the least work so far.
fn shard_fixtures(
    fixtures: Vec<std::path::PathBuf>,
    times: &Times,
    index: usize,
    count: usize,
) -> Vec<(std::path::PathBuf, Share)> {
    let table = SecondsTable::read();
    let name = |fixture: &std::path::Path| fixture.to_string_lossy().into_owned();
    let present: BTreeSet<String> = fixtures.iter().map(|fixture| name(fixture)).collect();
    let mut units: BTreeMap<String, Vec<&std::path::PathBuf>> = BTreeMap::new();
    for fixture in &fixtures {
        let own = name(fixture);
        let first = table
            .repeats
            .get(&own)
            .filter(|first| present.contains(*first))
            .cloned()
            .unwrap_or(own);
        units.entry(first).or_default().push(fixture);
    }
    let mut known: Vec<u64> = table.seconds.values().copied().collect();
    known.sort_unstable();
    let unknown = known.get(known.len() / 2).copied().unwrap_or(1);
    let cost = |fixture: &std::path::Path| {
        table
            .seconds
            .get(&name(fixture))
            .copied()
            .unwrap_or(unknown)
    };
    let mut order = Vec::new();
    for (first, members) in &units {
        let seconds: u64 = members.iter().map(|member| cost(member)).sum();
        let count = seconds.div_ceil(SHARED_SECONDS).max(1);
        order.extend((0..count).map(|index| {
            let share = Share { index, count };
            let measured: Option<u64> = members
                .iter()
                .map(|member| times.get(&(name(member), share)))
                .sum();
            (measured.unwrap_or(1000 * seconds / count), first, share)
        }));
    }
    order.sort_by_key(|(time, _, _)| std::cmp::Reverse(*time));
    let mut loads = vec![0; count];
    let mut mine: BTreeMap<&String, Vec<Share>> = BTreeMap::new();
    for (time, first, share) in order {
        let least = (0..count)
            .min_by_key(|shard| loads[*shard])
            .expect("a shard");
        loads[least] += time;
        if least == index {
            mine.entry(first).or_default().push(share);
        }
    }
    let mut chosen = Vec::new();
    for fixture in &fixtures {
        let Some(shares) = mine.get(&name(fixture)) else {
            continue;
        };
        let mut members = units[&name(fixture)].clone();
        members.sort_by_key(|member| *member != fixture);
        for share in shares {
            chosen.extend(members.iter().map(|member| ((*member).clone(), *share)));
        }
    }
    chosen
}

/// `tests/validate_seconds.tsv`: a fixture, the seconds all its shares take, and the fixture whose checks it
/// repeats, if any.
struct SecondsTable {
    seconds: BTreeMap<String, u64>,
    repeats: BTreeMap<String, String>,
}

impl SecondsTable {
    fn read() -> Self {
        let text = std::fs::read_to_string(common::root().join("tests/validate_seconds.tsv"))
            .expect("read tests/validate_seconds.tsv");
        let mut table = SecondsTable {
            seconds: BTreeMap::new(),
            repeats: BTreeMap::new(),
        };
        for line in text.lines().skip(1) {
            let mut columns = line.split('\t');
            let fixture = columns.next().expect("a fixture").to_owned();
            let seconds = columns
                .next()
                .and_then(|seconds| seconds.parse().ok())
                .expect("seconds");
            if let Some(first) = columns.next() {
                table.repeats.insert(fixture.clone(), first.to_owned());
            }
            table.seconds.insert(fixture, seconds);
        }
        table
    }
}

#[test]
fn every_applied_rewrite_keeps_what_the_function_does() {
    if std::process::Command::new("z3")
        .arg("-version")
        .output()
        .is_err()
    {
        vlk_base::skip_test("rewrite validation: z3 unavailable");
        return;
    }
    let _recording = RECORDING
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let filter = std::env::var("VLK_VALIDATE_FIXTURES").ok();
    let only: Option<BTreeSet<validate::ApplicationKey>> =
        std::env::var("VLK_VALIDATE_APPLICATIONS").ok().map(|list| {
            list.split(',')
                .map(|key| key.parse().unwrap_or_else(|error| panic!("{error}")))
                .collect()
        });
    let seconds = std::env::var("VLK_VALIDATE_SECONDS")
        .map_or(SECONDS, |seconds| seconds.trim().parse().expect("seconds"));
    let seconds = (seconds != 0).then_some(seconds);
    let fixtures: Vec<_> = common::fixtures()
        .into_iter()
        .filter(|fixture| {
            filter.as_deref().is_none_or(|filter| {
                filter
                    .split(',')
                    .any(|part| fixture.to_string_lossy().contains(part))
            })
        })
        .collect();
    let fixtures: Vec<_> = match std::env::var("VLK_VALIDATE_SHARD") {
        Ok(shard) => {
            let (index, count) = shard
                .split_once('/')
                .and_then(|(index, count)| Some((index.parse().ok()?, count.parse().ok()?)))
                .expect("VLK_VALIDATE_SHARD is i/n");
            let times = std::env::var("VLK_VALIDATE_TIMES").map_or_else(
                |_| Times::new(),
                |path| times(&std::fs::read_to_string(path).expect("read the times")),
            );
            shard_fixtures(fixtures, &times, index, count)
        }
        Err(_) => fixtures
            .into_iter()
            .map(|fixture| (fixture, Share::WHOLE))
            .collect(),
    };
    let workers = std::env::var("VLK_VALIDATE_WORKERS").map_or_else(
        |_| std::thread::available_parallelism().map_or(4, |count| count.get()),
        |workers| workers.trim().parse().expect("a number of workers"),
    );
    let directory = common::root().join("target/validate");
    let _ = std::fs::remove_dir_all(&directory);
    let profile = Mutex::new(
        std::fs::File::create(common::root().join("target/validate-profile.tsv"))
            .expect("create the profile"),
    );
    // Every application checked whole, by function, for joining with the
    // execution oracle's report; one checked only by its statements was
    // proved by them.
    let mut verdicts = std::fs::File::create(common::root().join("target/validate-verdicts.tsv"))
        .expect("create the verdicts");
    let mut taken = std::fs::File::create(common::root().join("target/validate-times.tsv"))
        .expect("create the times");
    let slow = Mutex::new(
        std::fs::File::create(common::root().join("target/validate-slow.tsv"))
            .expect("create the slow queries"),
    );
    std::fs::create_dir_all(&directory).expect("create target/validate");
    let kept = Kept::open();
    let replies: Option<std::sync::Arc<dyn validate::Replies>> =
        only.is_none().then(|| kept.replies.clone() as _);
    let start = std::time::Instant::now();
    let mut sites: BTreeMap<&'static str, Sites> = BTreeMap::new();
    let mut skipped: BTreeMap<(&'static str, String), usize> = BTreeMap::new();
    let mut report = String::new();
    let listed = SecondsTable::read().seconds;
    let mut unlisted = Vec::new();
    for (number, (fixture, share)) in fixtures.iter().enumerate() {
        let tag = fixture.to_string_lossy().into_owned();
        eprintln!("{}/{} {tag}{share} starts", number + 1, fixtures.len());
        let begun = std::time::Instant::now();
        let found = kept.found();
        let mut statements = 0;
        let mut local = std::time::Duration::ZERO;
        let mut wanted = BTreeSet::new();
        let mut fingerprints = BTreeMap::new();
        let mut answered: BTreeMap<validate::Digest, bool> = BTreeMap::new();
        let mut statement_checks = |recorded: validate::Recorded| {
            for (key, count) in recorded.skipped {
                *skipped.entry(key).or_default() += count;
            }
            statements += recorded.obligations.len();
            wanted.extend(recorded.unchecked);
            fingerprints.extend(recorded.fingerprints);
            for (number, fact) in recorded.facts.into_iter().enumerate() {
                if !share.holds(fact.function) {
                    continue;
                }
                let site = sites.entry(fact.site).or_default();
                match fact.outcome {
                    validate::objects::Outcome::Holds => site.facts_held += 1,
                    validate::objects::Outcome::Unchecked(reason) => {
                        *site.unchecked.entry(reason).or_default() += 1;
                    }
                    validate::objects::Outcome::Refuted(what) => {
                        site.facts_refuted += 1;
                        std::io::Write::write_all(
                            &mut verdicts,
                            format!(
                                "{tag}\t{:#x}\t{}\tfact {number}\tfact refuted\n",
                                fact.function, fact.site
                            )
                            .as_bytes(),
                        )
                        .expect("write the verdicts");
                        writeln!(
                            report,
                            "{} in {tag} ({:#x}): {what}",
                            fact.site, fact.function
                        )
                        .expect("writing to a String");
                    }
                }
            }
            if only.is_some() {
                return;
            }
            let mut fresh = Vec::new();
            for obligation in &recorded.obligations {
                match replies.as_deref().and_then(|replies| {
                    validate::recalled(replies, obligation, RLIMIT, &STRATEGIES)
                }) {
                    Some(proved) => {
                        kept.reused[0].fetch_add(1, Ordering::Relaxed);
                        answered.insert(obligation.key, proved);
                    }
                    None => fresh.push(obligation.clone()),
                }
            }
            let started = std::time::Instant::now();
            let answers = validate::solve(
                &fresh,
                workers.min(fresh.len()),
                RLIMIT,
                &STRATEGIES,
                replies.as_ref(),
                &|index, answer, seconds| {
                    if seconds >= SLOW_SECONDS {
                        let obligation = &fresh[index];
                        let line = format!(
                            "{tag}\t{}\t{}\t{seconds:.1}\t{}\n",
                            obligation.site,
                            obligation.application,
                            match answer {
                                Answer::Proved => "proved",
                                Answer::Counterexample(_) => "counterexample",
                                Answer::Unknown(_) => "undecided",
                            }
                        );
                        let mut file = slow.lock().expect("slow queries");
                        std::io::Write::write_all(&mut *file, line.as_bytes())
                            .expect("write the slow queries");
                        if seconds >= SAVED_SECONDS {
                            std::fs::write(
                                directory.join(format!(
                                    "slow-{number}-{:x}-{}-{index}.smt2",
                                    obligation.application.function, obligation.application.index
                                )),
                                format!(
                                    "(set-option :rlimit {RLIMIT})\n{}{}",
                                    obligation.query,
                                    Strategy::WordLevel.check()
                                ),
                            )
                            .expect("save the slow query");
                        }
                    }
                },
            );
            local += started.elapsed();
            for (obligation, answer) in fresh.iter().zip(&answers) {
                let Some(answer) = answer else { continue };
                let proved = *answer == Answer::Proved;
                answered.insert(obligation.key, proved);
            }
            let checks = recorded
                .obligations
                .iter()
                .map(|obligation| (obligation.site, obligation.application, obligation.key))
                .chain(
                    recorded
                        .repeats
                        .iter()
                        .map(|repeat| (repeat.site, repeat.application, repeat.key)),
                );
            for (site, application, key) in checks {
                if !share.holds(application.function) {
                    continue;
                }
                let site = sites.entry(site).or_default();
                if answered.get(&key) == Some(&true) {
                    site.statements += 1;
                } else {
                    site.deferred += 1;
                    wanted.insert(application);
                }
            }
        };
        let share = *share;
        validate::begin(&tag, move |function| share.holds(function));
        let failed = decompile(fixture, &mut || statement_checks(validate::collect()));
        statement_checks(validate::take());
        let local = local.as_secs();
        let wanted: BTreeSet<validate::ApplicationKey> = only
            .clone()
            .unwrap_or(wanted)
            .into_iter()
            .filter(|application| {
                share.holds(application.function) && fingerprints.contains_key(application)
            })
            .collect();
        if !wanted.is_empty() {
            // Each application goes to the workers as its pass returns,
            // the decompiling thread waiting while all of them are busy, so
            // those held at once are about as many as the workers.
            let (sender, receiver) = std::sync::mpsc::sync_channel::<Application>(0);
            let receiver = Mutex::new(receiver);
            let checked = Mutex::new(Vec::new());
            let again = std::thread::scope(|scope| {
                for _ in 0..workers.clamp(1, wanted.len()) {
                    scope.spawn(|| {
                        loop {
                            let received = receiver.lock().expect("applications").recv();
                            let Ok(application) = received else {
                                break;
                            };
                            // A check that panics would leave the
                            // decompiling thread waiting for a worker.
                            let ending = EndRunOnPanic;
                            let one = check_one(
                                &application,
                                seconds,
                                &profile,
                                &directory,
                                only.is_none().then_some(&kept),
                            );
                            drop(ending);
                            checked.lock().expect("verdicts").push(one);
                        }
                    });
                }
                validate::revisit(&tag, wanted.clone(), move |application| {
                    sender.send(application).expect("a worker takes it");
                });
                let _ = decompile(fixture, &mut || {});
                validate::take()
            });
            let mut checked = checked.into_inner().expect("verdicts");
            checked.sort_by_key(|one| one.index);
            let mut found = BTreeSet::new();
            for Checked {
                site,
                index,
                function,
                verdict,
                assumed,
            } in checked
            {
                found.insert(index);
                std::io::Write::write_all(
                    &mut verdicts,
                    format!(
                        "{tag}\t{}\t{site}\t{index}\t{}\n",
                        function.map_or_else(|| "-".to_owned(), |entry| format!("0x{entry:x}")),
                        named(&verdict)
                    )
                    .as_bytes(),
                )
                .expect("write the verdicts");
                assert_eq!(
                    again.fingerprints.get(&index),
                    fingerprints.get(&index),
                    "{tag}: application {index} changed when decompiled again"
                );
                let site_name = site;
                let site = sites.entry(site).or_default();
                match verdict {
                    Verdict::Proved => {
                        site.proved += 1;
                        for assumption in assumed {
                            *site.assumed.entry(assumption).or_default() += 1;
                        }
                    }
                    Verdict::Unchecked(reason) => {
                        *site.unchecked.entry(reason).or_default() += 1;
                    }
                    Verdict::Unsure { reason, what, .. } => {
                        *site.unsure.entry(reason).or_default() += 1;
                        eprintln!(
                            "UNSURE {site_name} in {tag} (application {index}): {what}: {reason}"
                        );
                    }
                    Verdict::Unknown { what, reason } => {
                        site.unknown += 1;
                        eprintln!(
                            "UNDECIDED {site_name} in {tag} (application {index}): {what}: {reason}"
                        );
                    }
                    Verdict::NotProved { what, state } => {
                        site.not_proved += 1;
                        writeln!(
                            report,
                            "{site_name} in {tag}: {what}\n  state: {state}\n  {}",
                            saved_at(&directory, &tag, index).display()
                        )
                        .expect("writing to a String");
                    }
                }
            }
            assert_eq!(
                found, wanted,
                "{tag}: decompiling again applied other passes"
            );
        }
        for failure in &failed {
            writeln!(report, "{tag}: {failure}").expect("writing to a String");
        }
        if share.index == 0 && failed.is_empty() {
            std::io::Write::write_all(
                &mut verdicts,
                format!("{tag}\t-\t-\t-\tvalidated\n").as_bytes(),
            )
            .expect("write the verdicts");
        }
        eprintln!(
            "{}/{} {tag}{share}: {statements} statement checks in {local}s, {} applications checked whole, \
             {}s of {}s, {} answers found kept",
            number + 1,
            fixtures.len(),
            wanted.len(),
            begun.elapsed().as_secs(),
            start.elapsed().as_secs(),
            kept.found() - found
        );
        std::io::Write::write_all(
            &mut taken,
            format!(
                "{tag}\t{}\t{}\t{}\n",
                share.index,
                share.count,
                begun.elapsed().as_millis()
            )
            .as_bytes(),
        )
        .expect("write the times");
        // Counted as a second, such a fixture overloads the job it falls in.
        if begun.elapsed().as_secs() >= 60 && !listed.contains_key(&tag) {
            unlisted.push(format!("{tag} took {}s", begun.elapsed().as_secs()));
        }
    }
    eprintln!(
        "validation over {} fixtures, taking {} solver replies from earlier runs, which \
         decided {} statements, reusing {} applications earlier runs proved, and not \
         running again {} whole checks that earlier runs left undecided:",
        fixtures.len(),
        kept.replies.recalled.load(Ordering::Relaxed),
        kept.reused[0].load(Ordering::Relaxed),
        kept.reused[2].load(Ordering::Relaxed),
        kept.reused[1].load(Ordering::Relaxed)
    );
    for fixture in &unlisted {
        eprintln!("  not in tests/validate_seconds.tsv: {fixture}");
    }
    for (site, tally) in &sites {
        eprintln!(
            "  {site}: {} statements proved, {} left to the whole-function check; \
             applications: {} proved, {} not proved, {} unsure, {} undecided",
            tally.statements,
            tally.deferred,
            tally.proved,
            tally.not_proved,
            tally.unsure.values().sum::<usize>(),
            tally.unknown
        );
        if tally.facts_held + tally.facts_refuted > 0 {
            eprintln!(
                "    facts: {} hold, {} refuted",
                tally.facts_held, tally.facts_refuted
            );
        }
        for (reason, count) in &tally.unsure {
            eprintln!("    {count} applications the check is unsure of: {reason}");
        }
        for (reason, count) in &tally.unchecked {
            eprintln!("    {count} applications not checked: {reason}");
        }
        for (assumption, count) in &tally.assumed {
            eprintln!("    {count} applications proved assuming {assumption}");
        }
    }
    for ((site, reason), count) in &skipped {
        eprintln!("  {site}: {count} statements not compared one at a time: {reason}");
    }
    let open: Open = sites
        .iter()
        .map(|(site, tally)| {
            let counts = [
                tally.unsure.values().sum(),
                tally.unknown,
                tally.unchecked.values().sum(),
            ];
            ((*site).to_owned(), counts)
        })
        .collect();
    std::fs::write(common::root().join("target").join(OPEN), written(&open))
        .expect("write the open applications");
    if filter.is_none() && only.is_none() && std::env::var_os("VLK_VALIDATE_SHARD").is_none() {
        report.push_str(&past_limits(&open));
    }
    assert!(
        report.is_empty(),
        "fixtures not decompiled, or applications the check does not prove keep what the \
         function does (a changed meaning, or a fact the inferred invariants miss):\n{report}"
    );
}

/// The applications of each pass that are neither proved nor refuted: those the check is
/// unsure of, those left undecided and those not checked.
type Open = BTreeMap<String, [usize; 3]>;

/// The file under `target` a run writes them to.
const OPEN: &str = "validate-open.tsv";
/// The most of them there may be over all fixtures, under `tests`.
const LIMITS: &str = "validate_limits.tsv";

fn written(open: &Open) -> String {
    let mut text = "pass\tunsure\tundecided\tunchecked\n".to_owned();
    for (site, [unsure, undecided, unchecked]) in open {
        if unsure + undecided + unchecked > 0 {
            writeln!(text, "{site}\t{unsure}\t{undecided}\t{unchecked}")
                .expect("writing to a String");
        }
    }
    text
}

fn read_open(text: &str) -> Open {
    text.lines()
        .skip(1)
        .map(|line| {
            let mut columns = line.split('\t');
            let site = columns.next().expect("a pass").to_owned();
            let counts = [(); 3].map(|()| {
                let count = columns.next().and_then(|count| count.parse().ok());
                count.expect("a count")
            });
            (site, counts)
        })
        .collect()
}

/// The passes with more open applications than `tests/validate_limits.tsv` records.
fn past_limits(open: &Open) -> String {
    let path = common::root().join("tests").join(LIMITS);
    let limits = read_open(&std::fs::read_to_string(path).expect("read the limits"));
    let mut past = String::new();
    for (site, counts) in open {
        let limit = limits.get(site).copied().unwrap_or_default();
        for ((count, limit), kind) in
            counts
                .iter()
                .zip(limit)
                .zip(["unsure", "undecided", "unchecked"])
        {
            if *count > limit {
                writeln!(
                    past,
                    "{site}: {count} applications {kind}, at most {limit} recorded"
                )
                .expect("writing to a String");
            }
        }
    }
    past
}

/// The workflow gives in `VLK_VALIDATE_OPEN` the directory with every shard's count.
#[test]
fn the_open_applications_of_all_shards_are_within_their_limits() {
    let Ok(directory) = std::env::var("VLK_VALIDATE_OPEN") else {
        return;
    };
    let mut open = Open::new();
    let mut shards = 0;
    for entry in std::fs::read_dir(directory)
        .expect("list the shards")
        .flatten()
    {
        let text = std::fs::read_to_string(entry.path().join(OPEN)).expect("a shard's count");
        shards += 1;
        for (site, counts) in read_open(&text) {
            let sum = open.entry(site).or_default();
            for (sum, count) in sum.iter_mut().zip(counts) {
                *sum += count;
            }
        }
    }
    assert_eq!(shards, workflow_shards());
    let past = past_limits(&open);
    assert!(past.is_empty(), "{past}\nall shards:\n{}", written(&open));
}

#[test]
fn a_pass_with_more_open_applications_than_recorded_is_reported() {
    let open = Open::from([("no pass".to_owned(), [0, 2, 0])]);
    assert_eq!(read_open(&written(&open)), open);
    assert_eq!(
        past_limits(&open),
        "no pass: 2 applications undecided, at most 0 recorded\n"
    );
}

/// The number of jobs the workflow shares the fixtures over, each of which it must start.
fn workflow_shards() -> usize {
    let text = std::fs::read_to_string(common::root().join(".github/workflows/validate.yml"))
        .expect("read the workflow");
    let after = |key: &str| {
        let line = text
            .lines()
            .find_map(|line| line.trim_start().strip_prefix(key))
            .expect("the workflow names its shards");
        line.trim().to_owned()
    };
    let count: usize = after("SHARDS:").parse().expect("a number of shards");
    let started: Vec<usize> = after("shard: ")
        .trim_matches(['[', ']'])
        .split(',')
        .map(|index| index.trim().parse().expect("a shard"))
        .collect();
    assert_eq!(started, (0..count).collect::<Vec<_>>());
    count
}

#[test]
fn every_share_of_a_fixture_falls_in_one_shard() {
    every_share_falls_in_one_shard(&Times::new());
    every_share_falls_in_one_shard(&times("rust_probe\t0\t7\t90000\nalt.o\t0\t1\t700000\n"));
}

fn every_share_falls_in_one_shard(times: &Times) {
    let fixtures = common::fixtures();
    let mut seen: BTreeMap<std::path::PathBuf, BTreeSet<Share>> = BTreeMap::new();
    let count = workflow_shards();
    for index in 0..count {
        for (fixture, share) in shard_fixtures(fixtures.clone(), times, index, count) {
            assert!(
                seen.entry(fixture.clone()).or_default().insert(share),
                "{}{share}",
                fixture.display()
            );
        }
    }
    assert_eq!(seen.len(), fixtures.len());
    for (fixture, shares) in &seen {
        let count = shares.first().expect("a share").count;
        let every: BTreeSet<Share> = (0..count).map(|index| Share { index, count }).collect();
        assert_eq!(*shares, every, "{}", fixture.display());
        for entry in (0x1_0000_0000..0x1_0000_4000).step_by(4) {
            let holding = shares.iter().filter(|share| share.holds(entry)).count();
            assert_eq!(holding, 1, "{entry:#x} of {}", fixture.display());
        }
    }
}

#[test]
fn measured_times_decide_the_shares() {
    let fixtures: Vec<std::path::PathBuf> = common::fixtures().into_iter().take(4).collect();
    let mut text = String::new();
    for (fixture, time) in fixtures.iter().zip([50, 20, 20, 10]) {
        writeln!(text, "{}\t0\t1\t{time}", fixture.display()).expect("writing to a String");
    }
    let shard = |index| {
        shard_fixtures(fixtures.clone(), &times(&text), index, 2)
            .into_iter()
            .map(|(fixture, _)| fixture)
            .collect::<Vec<_>>()
    };
    assert_eq!(shard(0), fixtures[..1]);
    assert_eq!(shard(1), fixtures[1..]);
}

#[test]
fn the_seconds_table_lists_fixtures_and_what_they_repeat() {
    let fixtures: BTreeSet<String> = common::fixtures()
        .iter()
        .map(|fixture| fixture.to_string_lossy().into_owned())
        .collect();
    let table = SecondsTable::read();
    for fixture in table.seconds.keys() {
        assert!(fixtures.contains(fixture), "{fixture} is no fixture");
    }
    for (fixture, first) in &table.repeats {
        assert!(
            table.seconds.contains_key(first),
            "{fixture} repeats {first}, not listed"
        );
        assert!(
            !table.repeats.contains_key(first),
            "{fixture} repeats {first}, which repeats another"
        );
    }
}

#[test]
fn a_fixture_runs_right_after_the_one_it_repeats() {
    let fixtures = common::fixtures();
    let table = SecondsTable::read();
    let count = workflow_shards();
    for index in 0..count {
        let shard: Vec<(String, Share)> =
            shard_fixtures(fixtures.clone(), &Times::new(), index, count)
                .into_iter()
                .map(|(fixture, share)| (fixture.to_string_lossy().into_owned(), share))
                .collect();
        for (at, (fixture, share)) in shard.iter().enumerate() {
            if let Some(first) = table.repeats.get(fixture) {
                let position = shard
                    .iter()
                    .position(|(other, held)| other == first && held == share);
                assert!(
                    position.is_some_and(|position| position < at),
                    "{fixture} runs before {first} or without it"
                );
            }
        }
    }
}

/// The fixture whose applications are recorded in another process and in this one.
const KEYED_FIXTURE: &str = "cpp_classes_x64.o";
/// Where the test of [`KEYED_FIXTURE`] has a fresh process write what it recorded.
const KEYS_OUT: &str = "VLK_VALIDATE_KEYS_OUT";

/// Each changing application recorded while decompiling every function of `fixture`
/// in one opening, with a hash of the function before and after it; then each
/// application whose rewrites the statement checks could not take.
fn recorded_applications(fixture: &str) -> String {
    validate::begin(fixture, |_| true);
    let mut fingerprints = BTreeMap::new();
    let mut unchecked = BTreeSet::new();
    let mut gather = |recorded: validate::Recorded| {
        fingerprints.extend(recorded.fingerprints);
        unchecked.extend(recorded.unchecked);
    };
    let failed = decompile(std::path::Path::new(fixture), &mut || {
        gather(validate::collect());
    });
    assert!(failed.is_empty(), "{failed:?}");
    gather(validate::take());
    let mut text = String::new();
    for (key, fingerprint) in &fingerprints {
        writeln!(text, "{key} {fingerprint:x}").expect("writing to a String");
    }
    for key in &unchecked {
        writeln!(text, "{key} unchecked").expect("writing to a String");
    }
    text
}

#[test]
fn a_fresh_process_records_the_applications_of_the_keyed_fixture() {
    let Ok(out) = std::env::var(KEYS_OUT) else {
        return;
    };
    let _recording = RECORDING
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    std::fs::write(out, recorded_applications(KEYED_FIXTURE)).expect("write the applications");
}

#[test]
fn applications_have_one_key_whether_the_structures_are_shared_anew_or_reused() {
    let _recording = RECORDING
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    // The first opening in this process may share the structures anew; the second
    // reuses what the first shared; another process shares them anew.
    let first = recorded_applications(KEYED_FIXTURE);
    let again = recorded_applications(KEYED_FIXTURE);
    let out = common::root().join("target/validate-keys-fresh.txt");
    let status = std::process::Command::new(std::env::current_exe().expect("the test binary"))
        .args([
            "--exact",
            "a_fresh_process_records_the_applications_of_the_keyed_fixture",
            "--test-threads=1",
        ])
        .env(KEYS_OUT, &out)
        .status()
        .expect("run the test binary");
    assert!(status.success());
    let fresh = std::fs::read_to_string(&out).expect("read the applications");
    let _ = std::fs::remove_file(&out);
    let functions: BTreeSet<&str> = first
        .lines()
        .filter_map(|line| line.split_once(':').map(|(function, _)| function))
        .collect();
    assert!(functions.len() > 1, "{first}");
    assert_eq!(first, again, "the reused structures");
    assert_eq!(first, fresh, "another process");
}
