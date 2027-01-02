//! Compiles printed C and runs it against the IR interpreter.

pub mod calls;
pub mod oracle;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{BufRead as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use vlk_arch::arch::RegisterIndex;

use vlk::eval::{self, Outcome, trials};
use vlk::ir::{BinOp, Expr, FunctionIr, Operation, Select, Stmt, StmtKind};
use vlk::loader::Image;
use vlk::render::{EntryRead, EntryState, Global, Rendered, SegmentBase, SegmentBaseRead};
use vlk::service::Binary;
use vlk::target::Isa;
use vlk::types::{
    AbiLocation, AbiPiece, CType, Convention, DeclaredSignature, Passing, Precision, RegisterClass,
    SignatureAbi, ValueAbi,
};

use calls::Called;

use crate::common;

pub fn compiler() -> PathBuf {
    std::env::var_os("VLK_TEST_CC")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("clang"))
}
pub const FLAGS: [&str; 4] = ["-fwrapv", "-fno-strict-aliasing", "-ffp-contract=off", "-w"];

/// What a program needs to map the pages a 32-bit target has. macOS puts all that a program
/// has itself right after the page it leaves out at zero, moved up by some random distance:
/// not moved, it lies between the pages below 0x100000, which the driver never maps, and the
/// addresses of the fixtures.
pub const LOW_PAGES: &[&str] = if cfg!(target_os = "macos") {
    &["-arch", "x86_64", "-Wl,-pagezero_size,0x100000,-no_pie"]
} else {
    &[]
};

/// What compiling a target's code on the host needs beyond `FLAGS`: a 32-bit
/// target's structures keep its 4-byte pointers through the qualifier that
/// extension gives.
pub fn target_flags(isa: Isa) -> &'static [&'static str] {
    if vlk::arch::pointer_bytes(isa) == 4 {
        &["-fms-extensions"]
    } else {
        &[]
    }
}

/// `code` with each pointer in a structure or union definition 4 bytes wide
/// and zero-extended when read, so the host lays the definitions out as a
/// 32-bit target does. What a comment says of a member stays.
pub fn narrow_member_pointers(code: &str) -> String {
    let mut out = String::with_capacity(code.len());
    let mut depth = 0usize;
    for line in code.split_inclusive('\n') {
        let mut rest = line;
        if depth == 0 {
            let opens = defined_types(line).first().and_then(|declaration| {
                line.trim_start()
                    .starts_with(declaration.as_str())
                    .then(|| line.find(" {"))
                    .flatten()
            });
            let Some(at) = opens else {
                out.push_str(line);
                continue;
            };
            out.push_str(&line[..at]);
            rest = &line[at..];
        }
        let mut comment_end = 0;
        for (at, ch) in rest.char_indices() {
            if at >= comment_end && rest[at..].starts_with("/*") {
                comment_end = rest[at..].find("*/").map_or(rest.len(), |end| at + end + 2);
            }
            if at < comment_end {
                out.push(ch);
                continue;
            }
            match ch {
                '{' => depth += 1,
                '}' => depth = depth.saturating_sub(1),
                _ => {}
            }
            out.push(ch);
            if ch == '*' && depth > 0 {
                out.push_str(" __ptr32 __uptr ");
            }
        }
    }
    out
}
pub const LEVELS: [&str; 2] = ["-O1", "-O0"];
/// A second seed for the values of registers the setup leaves unset: a run
/// whose result changes with it reads a register that is not a parameter.
pub const OTHER_SEED: u64 = 0x5eed_0000;
pub const COMPILE_ROUNDS: usize = 8;
pub const REGION: u64 = 0x3000_0000_0000;
pub const REGION_SIZE: u64 = 0x1_0000;
pub const FRAME_BASE: u64 = 0x3100_0000_0000;

pub fn region_start(isa: Isa) -> u64 {
    if vlk::arch::pointer_bytes(isa) == 4 {
        0x3000_0000
    } else {
        REGION
    }
}

pub fn frame_base(isa: Isa) -> u64 {
    if vlk::arch::pointer_bytes(isa) == 4 {
        0x3100_0000
    } else {
        FRAME_BASE
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    Registers,
    Memory,
}

/// What the pseudo-C uses beyond its own text: fixed-width integers, `bool`,
/// the high half of a product, and the integer type names debug info gives.
pub const HEADER: &str = r#"#include <inttypes.h>
#include <math.h>
#include <setjmp.h>
#include <signal.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/time.h>

static inline uint64_t __umulh(uint64_t a, uint64_t b) {
    return (uint64_t)(((unsigned __int128)a * b) >> 64);
}
static inline int64_t __smulh(int64_t a, int64_t b) {
    return (int64_t)(((__int128)a * b) >> 64);
}
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int8_t i8;
typedef int16_t i16;
typedef int32_t i32;
typedef int64_t i64;
typedef uintptr_t usize;
typedef intptr_t isize;
static uint64_t vlk_seed, vlk_ordinal;
static char vlk_notes[1 << 17];
static size_t vlk_noted;
static uint64_t vlk_hash(uint64_t seed, uint64_t key) {
    uint64_t value = seed ^ (key * 0x9e3779b97f4a7c15ULL);
    value = (value ^ (value >> 30)) * 0xbf58476d1ce4e5b9ULL;
    value = (value ^ (value >> 27)) * 0x94d049bb133111ebULL;
    return value ^ (value >> 31);
}
static float vlk_to_float(uint64_t bits) {
    float value;
    __builtin_memcpy(&value, &bits, sizeof value);
    return value;
}
static double vlk_to_double(uint64_t bits) {
    double value;
    __builtin_memcpy(&value, &bits, sizeof value);
    return value;
}
static uint64_t vlk_float_bits(float value) {
    uint64_t bits = 0;
    __builtin_memcpy(&bits, &value, sizeof value);
    return bits;
}
static uint64_t vlk_double_bits(double value) {
    uint64_t bits;
    __builtin_memcpy(&bits, &value, sizeof value);
    return bits;
}
"#;

/// Reads `c|r <function> <count> <arguments in hex>...` lines: `c` prints the arguments
/// as the parameters' types hold them, extended to 64 bits; `r` calls the function and
/// prints its result or a trap, both with the calls made before, another signal, or a
/// timeout. `r`
/// also takes the trial's seed.
pub const DRIVER: &str = r#"
static sigjmp_buf vlk_jump;
static void vlk_signal(int sig) { siglongjmp(vlk_jump, sig); }
static void vlk_timer(long usec) {
    struct itimerval timer = {{0, 0}, {0, usec}};
    setitimer(ITIMER_REAL, &timer, 0);
}
int main(void) {
    int signals[] = {SIGILL, SIGTRAP, SIGFPE, SIGSEGV, SIGBUS, SIGALRM};
    for (unsigned i = 0; i < sizeof signals / sizeof *signals; i++) {
        struct sigaction action = {0};
        action.sa_handler = vlk_signal;
        sigaction(signals[i], &action, 0);
    }
    char mode;
    int k, n;
    while (scanf(" %c %d %d", &mode, &k, &n) == 3) {
        uint64_t a[16] = {0}, c[16] = {0};
        if (mode == 'r') {
            scanf("%" SCNx64, &vlk_seed);
        }
        for (int i = 0; i < n && i < 16; i++) {
            scanf("%" SCNx64, &a[i]);
        }
        if (mode == 'c') {
            vlk_canonical(k, a, c);
            for (int i = 0; i < n; i++) {
                printf("%s%" PRIx64, i ? " " : "", c[i]);
            }
            printf("\n");
            continue;
        }
        vlk_ordinal = 0;
        vlk_noted = 0;
        vlk_notes[0] = 0;
        int sig = sigsetjmp(vlk_jump, 1);
        if (sig == 0) {
            vlk_timer(200000);
            uint64_t r = vlk_call(k, a);
            vlk_timer(0);
            printf("v %" PRIx64 "%s\n", r, vlk_notes);
        } else {
            vlk_timer(0);
            if (sig == SIGILL || sig == SIGTRAP) {
                printf("trap%s\n", vlk_notes);
            } else if (sig == SIGALRM) {
                printf("timeout\n");
            } else {
                printf("signal %d\n", sig);
            }
        }
        fflush(stdout);
    }
    return 0;
}
"#;

/// The region, and any page the code faults on, holds
/// the bytes the interpreter's memory holds for the seed; a result and a trap also print a
/// checksum of the region and of what changed outside it.
pub const MEMORY_DRIVER: &str = r#"
#include <sys/mman.h>
#include <unistd.h>
static sigjmp_buf vlk_jump;
static volatile int vlk_unreachable;
static uintptr_t vlk_pages[4096];
static int vlk_page_count;
static long vlk_page_size;
static void vlk_fill(uintptr_t start, uint64_t size) {
    for (uint64_t i = 0; i < size; i++) {
        ((volatile uint8_t *)start)[i] = (uint8_t)vlk_hash(vlk_seed, start + i);
    }
}
static int vlk_own_frame(int k, uintptr_t address) {
    int64_t at = (int64_t)(address - FRAME_START);
    return (at < 0 && at >= -(int64_t)REGION_BYTES)
        || (at >= vlk_spills[k][0] && at < vlk_spills[k][1]);
}
static uint64_t vlk_checksum(int k) {
    static uint8_t left[1 << 16];
    uint64_t sum = 0xcbf29ce484222325ULL;
    for (uint64_t i = 0; i < REGION_BYTES; i++) {
        sum = (sum ^ ((volatile uint8_t *)REGION_START)[i]) * 0x100000001b3ULL;
    }
    for (int p = 0; p < vlk_page_count; p++) {
        uintptr_t page = vlk_pages[p];
        __builtin_memcpy(left, (void *)page, vlk_page_size);
        vlk_fill(page, vlk_page_size);
        vlk_fixture_overlay(page, vlk_page_size);
        for (long i = 0; i < vlk_page_size; i++) {
            if (left[i] != ((volatile uint8_t *)page)[i] && !vlk_own_frame(k, page + i)) {
                sum += vlk_hash(left[i], page + i);
            }
        }
    }
    return sum;
}
static void vlk_signal(int sig) { siglongjmp(vlk_jump, sig); }
static void vlk_fault(int sig, siginfo_t *info, void *context) {
    (void)context;
    // Page allocation and initialization are harness work, not execution.
    struct itimerval stopped = {0}, remaining;
    setitimer(ITIMER_VIRTUAL, &stopped, &remaining);
    uintptr_t page = (uintptr_t)info->si_addr & ~(uintptr_t)(vlk_page_size - 1);
    if (vlk_page_count < 4096 && page >= 0x100000) {
        void *mapped = mmap((void *)page, vlk_page_size, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANON, -1, 0);
        if (mapped == (void *)page) {
            vlk_pages[vlk_page_count++] = page;
            vlk_fill(page, vlk_page_size);
            vlk_fixture_overlay(page, vlk_page_size);
            setitimer(ITIMER_VIRTUAL, &remaining, 0);
            return;
        }
        if (mapped != MAP_FAILED) {
            munmap(mapped, vlk_page_size);
        }
    }
    vlk_unreachable = 1;
    siglongjmp(vlk_jump, sig);
}
static void vlk_timer(long usec) {
    struct itimerval timer = {{0, 0}, {0, usec}};
    setitimer(ITIMER_VIRTUAL, &timer, 0);
}
int main(void) {
    vlk_page_size = getpagesize();
    void *region = mmap((void *)REGION_START, REGION_BYTES, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANON, -1, 0);
    if (region != (void *)REGION_START) {
        return 2;
    }
    int signals[] = {SIGILL, SIGTRAP, SIGFPE, SIGVTALRM};
    for (unsigned i = 0; i < sizeof signals / sizeof *signals; i++) {
        struct sigaction action = {0};
        action.sa_handler = vlk_signal;
        sigaction(signals[i], &action, 0);
    }
    int faults[] = {SIGSEGV, SIGBUS};
    for (unsigned i = 0; i < sizeof faults / sizeof *faults; i++) {
        struct sigaction action = {0};
        action.sa_sigaction = vlk_fault;
        action.sa_flags = SA_SIGINFO | SA_NODEFER;
        sigaddset(&action.sa_mask, SIGVTALRM);
        sigaction(faults[i], &action, 0);
    }
    char mode;
    int k, n;
    while (scanf(" %c %d %d", &mode, &k, &n) == 3) {
        uint64_t a[16] = {0}, c[16] = {0};
        if (mode == 'r') {
            scanf("%" SCNx64, &vlk_seed);
        }
        for (int i = 0; i < n && i < 16; i++) {
            scanf("%" SCNx64, &a[i]);
        }
        if (mode == 'c') {
            vlk_canonical(k, a, c);
            for (int i = 0; i < n; i++) {
                printf("%s%" PRIx64, i ? " " : "", c[i]);
            }
            printf("\n");
            continue;
        }
        while (vlk_page_count > 0) {
            munmap((void *)vlk_pages[--vlk_page_count], vlk_page_size);
        }
        vlk_fill(REGION_START, REGION_BYTES);
        vlk_unreachable = 0;
        vlk_ordinal = 0;
        vlk_noted = 0;
        vlk_notes[0] = 0;
        int sig = sigsetjmp(vlk_jump, 1);
        if (sig == 0) {
            vlk_prepare(k, vlk_seed);
            vlk_timer(200000);
            uint64_t r = vlk_call(k, a);
            vlk_timer(0);
            printf("v %" PRIx64 " %" PRIx64 "%s\n", r, vlk_checksum(k), vlk_notes);
        } else {
            vlk_timer(0);
            if (vlk_unreachable) {
                printf("unreachable\n");
            } else if (sig == SIGILL || sig == SIGTRAP) {
                printf("trap %" PRIx64 "%s\n", vlk_checksum(k), vlk_notes);
            } else if (sig == SIGVTALRM) {
                printf("timeout\n");
            } else {
                printf("signal %d\n", sig);
            }
        }
        fflush(stdout);
    }
    return 0;
}
"#;

pub fn check_candidates(
    name: &str,
    candidates: Vec<Candidate>,
    mode: Mode,
    compiler_args: &[&str],
) {
    let count = candidates.len();
    let runs = candidates
        .iter()
        .map(|candidate| candidate.inputs.len())
        .sum();
    let fixture = Fixture {
        name: name.into(),
        convention: eval::Convention {
            arguments: Convention::SysV.arguments(),
            clobbered: vlk::types::Registers::default(),
        },
        entry_registers: Vec::new(),
        initial_memory: Vec::new(),
        functions: count,
        excluded: BTreeMap::new(),
        candidates,
    };
    let scratch = scratch_dir(name);
    let results = check(&[fixture], &scratch, mode, compiler_args);
    assert_comparison_runs(&results[0], count, runs);
    std::fs::remove_dir_all(&scratch).ok();
}

pub fn assert_comparisons(result: &Findings, count: usize) {
    assert_comparison_runs(result, count, count * trials::TRIALS as usize);
}

pub fn assert_comparison_runs(result: &Findings, count: usize, runs: usize) {
    assert!(result.lines.is_empty(), "{}", result.lines.join("\n"));
    assert!(result.skipped.is_empty(), "{:?}", result.skipped);
    assert_eq!(result.compiled, count);
    assert_eq!(result.failed, 0);
    assert_eq!(result.compared, count);
    assert_eq!(result.runs, runs);
    assert_eq!(result.differing, 0);
}

/// Compares the printed C of every qualifying function with the IR: each
/// must compile and behave the same. How many qualified, compiled and ran,
/// and why the others were left out, goes to the report `name`.
pub fn compare(mode: Mode, name: &str, floor: usize) {
    if !common::tool_available(compiler(), name) {
        return;
    }
    let started = std::time::Instant::now();
    let fixtures = common::fixtures();
    let prepared = common::in_parallel(&fixtures, |fixture| prepare(fixture, mode));
    eprintln!(
        "recompile prepare {name}: {:.3}s",
        started.elapsed().as_secs_f64()
    );
    let scratch = scratch_dir(match mode {
        Mode::Registers => "registers",
        Mode::Memory => "memory",
    });
    let results = check_parallel(&prepared, &scratch, mode);
    std::fs::remove_dir_all(&scratch).ok();

    let mut excluded: BTreeMap<&str, usize> = BTreeMap::new();
    let mut skipped: BTreeMap<&str, usize> = BTreeMap::new();
    let mut fixture_lines = String::new();
    let mut problems = Vec::new();
    let (mut qualified, mut compared, mut runs) = (0, 0, 0);
    for (fixture, result) in prepared.iter().zip(&results) {
        if result.failed != 0 || result.differing != 0 {
            problems.push(format!(
                "{}: {} do not compile, {} differ: {:?}",
                fixture.name.display(),
                result.failed,
                result.differing,
                result.lines
            ));
        }
        for (reason, count) in &fixture.excluded {
            *excluded.entry(reason).or_default() += count;
        }
        for (reason, count) in &result.skipped {
            *skipped.entry(reason).or_default() += count;
        }
        qualified += fixture.candidates.len();
        compared += result.compared;
        runs += result.runs;
        if !fixture.candidates.is_empty() {
            writeln!(
                fixture_lines,
                "{}: {} functions, {} qualify, {} compared ({} runs)",
                fixture.name.display(),
                fixture.functions,
                fixture.candidates.len(),
                result.compared,
                result.runs,
            )
            .expect("writing to a String");
        }
    }
    let mut report =
        format!("{name}: {qualified} functions qualify, {compared} compared ({runs} runs)\n");
    report.push_str("functions left out:\n");
    for (reason, count) in &excluded {
        writeln!(report, "  {reason}: {count}").expect("writing to a String");
    }
    report.push_str("runs left out:\n");
    for (reason, count) in &skipped {
        writeln!(report, "  {reason}: {count}").expect("writing to a String");
    }
    report.push('\n');
    report.push_str(&fixture_lines);
    common::report(name, &report);
    assert!(
        problems.is_empty(),
        "the recompiled pseudo-C differs from the IR:\n{}",
        problems.join("\n")
    );
    assert!(
        compared >= floor,
        "only {compared} functions were compared, fewer than {floor}:\n{report}"
    );
}

pub struct Fixture {
    pub name: PathBuf,
    pub convention: eval::Convention<'static>,
    pub entry_registers: Vec<(RegisterIndex, u64)>,
    pub initial_memory: Vec<(u64, u64)>,
    pub functions: usize,
    pub excluded: BTreeMap<&'static str, usize>,
    pub candidates: Vec<Candidate>,
}

pub struct Candidate {
    pub label: String,
    pub ir: FunctionIr,
    pub code: String,
    pub globals: Vec<Global>,
    pub entry_reads: Vec<EntryRead>,
    pub segment_bases: Vec<SegmentBaseRead>,
    pub states: Vec<SegmentState>,
    pub marshalling: Option<AggregateCall>,
    pub params: Vec<String>,
    pub inputs: Vec<Vec<u64>>,
    /// It returns nothing, so only its effects compare.
    pub void: bool,
    /// Which of the values it returns in a structure is compared.
    pub member: usize,
    /// The functions it calls, by the name the printed code gives each.
    pub callees: BTreeMap<String, u64>,
}

impl Candidate {
    pub fn new(ir: FunctionIr, rendered: Rendered, inputs: Vec<Vec<u64>>) -> Self {
        let mut candidate = Self {
            label: ir.name.clone().unwrap_or_default(),
            code: String::new(),
            globals: Vec::new(),
            entry_reads: Vec::new(),
            segment_bases: Vec::new(),
            states: Vec::new(),
            marshalling: None,
            params: ir
                .declaration
                .params
                .iter()
                .map(|param| param.ty.to_string())
                .collect(),
            inputs,
            void: ir.declaration.ret_type == CType::Void,
            member: 0,
            callees: BTreeMap::new(),
            ir,
        };
        candidate.print(rendered);
        candidate
    }

    /// Compares `rendered` in place of what was printed before.
    pub fn print(&mut self, rendered: Rendered) {
        self.states = if rendered.segment_bases.is_empty() {
            Vec::new()
        } else {
            segment_states()
        };
        self.code = rendered.code;
        self.globals = rendered.globals;
        self.entry_reads = rendered.entry_reads;
        self.segment_bases = rendered.segment_bases;
    }
}

#[derive(Debug, Clone)]
pub struct AggregateCall {
    pub signature: DeclaredSignature,
    /// The parts of the result that compare, as one value.
    pub results: Vec<ObjectSlice>,
    pub upper_bits: Vec<u64>,
}

#[derive(Debug, Clone, Copy)]
pub struct ObjectSlice {
    pub offset: u64,
    pub bytes: u8,
    pub mask: u64,
}

/// What joins the parts of a result into one value: `value * RESULT_FACTOR + part` for
/// each. An odd factor keeps a difference in any one part.
pub const RESULT_FACTOR: u64 = 0x9e37_79b9_7f4a_7c15;

pub fn joined_results(parts: impl IntoIterator<Item = u64>) -> u64 {
    parts.into_iter().fold(0, |value: u64, part| {
        value.wrapping_mul(RESULT_FACTOR).wrapping_add(part)
    })
}

pub const AGGREGATE_STORAGE: u64 = eval::STACK_TOP - 0x10_0000;
pub const AGGREGATE_RESULT: u64 = AGGREGATE_STORAGE + 0x2_0000;

#[derive(Debug, Clone)]
pub struct SegmentState {
    pub fs: Option<u64>,
    pub gs: Option<u64>,
    pub memory: Vec<(u64, u64)>,
}

impl SegmentState {
    pub fn base(&self, segment: SegmentBase) -> Option<u64> {
        match segment {
            SegmentBase::Fs => self.fs,
            SegmentBase::Gs => self.gs,
        }
    }
}

pub fn segment_word(trial: u64, context: u64, slot: u64) -> u64 {
    0x8123_4567_89ab_cdef ^ (trial << 32) ^ (context << 16) ^ slot
}

pub fn segment_states() -> Vec<SegmentState> {
    (0..trials::TRIALS)
        .map(|trial| {
            let mut memory = Vec::new();
            for context in 0..2 {
                let fs = REGION + 0x1000 + context * 0x1000;
                let gs = REGION + 0x3000 + context * 0x1000;
                let target = REGION + 0x6000 + context * 0x1000;
                let nested = if context == 0 {
                    0
                } else {
                    0x8000_0000_0000_0001
                };
                memory.extend([
                    (fs, target),
                    (fs - 8, segment_word(trial, context, 1)),
                    (fs + 8, segment_word(trial, context, 2)),
                    (gs, segment_word(trial, context, 3)),
                    (gs - 8, segment_word(trial, context, 4)),
                    (gs + 8, segment_word(trial, context, 5)),
                    (target - 0x20, nested),
                    (fs - 0x20, u64::from(nested == 0)),
                ]);
            }
            SegmentState {
                fs: Some(REGION + 0x1000 + (trial % 2) * 0x1000),
                gs: Some(REGION + 0x3000 + (trial % 2) * 0x1000),
                memory,
            }
        })
        .collect()
}

pub fn segment_state(
    candidate: &Candidate,
    trial: u64,
) -> Result<Option<&SegmentState>, &'static str> {
    if candidate.segment_bases.is_empty() && candidate.states.is_empty() {
        return Ok(None);
    }
    if candidate.states.len() != trials::TRIALS as usize {
        return Err("segment state is required for every trial");
    }
    let state = &candidate.states[trial as usize];
    for dependency in &candidate.segment_bases {
        let Some(base) = state.base(dependency.segment) else {
            return Err("a required segment base is missing");
        };
        if !(REGION..REGION + REGION_SIZE).contains(&base) {
            return Err("the controlled segment base is outside the region");
        }
    }
    if state.memory.iter().any(|(addr, _)| {
        *addr < REGION
            || addr
                .checked_add(8)
                .is_none_or(|end| end > REGION + REGION_SIZE)
    }) {
        return Err("segment memory is outside the region");
    }
    Ok(Some(state))
}

pub fn prepare(fixture: &Path, mode: Mode) -> Fixture {
    let path = common::fixtures_dir().join(fixture);
    let mut binary = Binary::open(&path).unwrap_or_else(|error| panic!("{error}"));
    let functions: Vec<_> = binary.image().functions.values().cloned().collect();
    let mut excluded: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut candidates = Vec::new();
    for function in &functions {
        match function_candidates(&mut binary, fixture, function, mode) {
            Ok(found) => candidates.extend(found),
            Err(reason) => *excluded.entry(reason).or_default() += 1,
        }
    }
    Fixture {
        name: fixture.to_owned(),
        convention: trials::convention(binary.image()),
        entry_registers: trials::entry_state(binary.image()),
        initial_memory: trials::initial_memory(binary.image()),
        functions: functions.len(),
        excluded,
        candidates,
    }
}

/// The function `function` alone of the fixture `name`.
pub fn prepare_function(name: &Path, function: &str, mode: Mode) -> Fixture {
    let mut binary =
        Binary::open(&common::fixtures_dir().join(name)).unwrap_or_else(|error| panic!("{error}"));
    let function = binary
        .find(function)
        .unwrap_or_else(|error| panic!("{}: {error}", name.display()))
        .clone();
    let candidates = function_candidates(&mut binary, name, &function, mode)
        .unwrap_or_else(|reason| panic!("{}: {reason}", name.display()));
    Fixture {
        name: name.to_owned(),
        convention: trials::convention(binary.image()),
        entry_registers: trials::entry_state(binary.image()),
        initial_memory: trials::initial_memory(binary.image()),
        functions: 1,
        excluded: BTreeMap::new(),
        candidates,
    }
}

/// `code` with the variables for the registers of `entry` starting with the values the
/// interpreter gives these.
fn with_entry_values(code: &str, isa: Isa, entry: &[(RegisterIndex, u64)]) -> String {
    entry
        .iter()
        .fold(code.to_owned(), |code, (register, value)| {
            let name = vlk::ir::reg_name(isa, *register, 64);
            code.replace(
                &format!("; /* {name} on entry */"),
                &format!(" = 0x{value:x}ULL; /* {name} on entry */"),
            )
        })
}

/// The function as the comparison of `mode` runs it, once for each value it
/// returns, or why the comparison leaves it out.
pub fn function_candidates(
    binary: &mut Binary,
    fixture: &Path,
    function: &vlk::loader::Function,
    mode: Mode,
) -> Result<Vec<Candidate>, &'static str> {
    // The comparison with the lifted code runs the calls of these.
    if calls(binary.program(), function)
        && vlk::arch::pointer_bytes(binary.image().isa) == 8
        && binary.image().byte_order() == Some(object::Endianness::Little)
        && !binary.image().go
    {
        return Err("calls");
    }
    let analysis = binary
        .analysis(function.addr, None)
        .map_err(|_| "does not lift")?;
    qualifies(&analysis.ir, analysis.references.is_empty(), mode)?;
    let ir = analysis.ir.clone();
    let mut rendered = binary
        .decompile_with_dependencies(function.addr, None)
        .unwrap_or_else(|error| panic!("{error}"));
    if mode == Mode::Registers && !rendered.segment_bases.is_empty() {
        return Err("requires segment state");
    }
    let callees = calls::callees(binary, &ir, &rendered.code)?;
    let entry = trials::entry_state(binary.image());
    rendered.code = with_entry_values(&rendered.code, ir.isa, &entry);
    // Other register inputs outside the signature have no defined C value.
    // Inspect the IR so the exclusion does not depend on local names.
    let foreign = |index: RegisterIndex| {
        index < vlk::ir::TEMP_BASE
            && !entry.iter().any(|(register, _)| *register == index)
            && index != vlk::arch::stack_pointer(ir.isa)
            && !ir
                .declaration
                .params
                .iter()
                .any(|param| param.index == index)
            && machine_register(&vlk::ir::reg_name(ir.isa, index, 64))
    };
    if ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            match &stmt.kind {
                StmtKind::Ret { .. } if ir.declaration.ret_type == CType::Void => false,
                // A further result word left as it came in prints as
                // undefined: a run returning it returns another value with
                // another seed and is left out alone.
                StmtKind::Ret {
                    value:
                        Expr::Apply {
                            op: Operation::Results,
                            args,
                        },
                    ..
                } => args.first().is_some_and(|first| {
                    let mut reads = rustc_hash::FxHashSet::default();
                    vlk::ir::visit::collect_reads(first, &mut reads);
                    reads.into_iter().any(foreign)
                }),
                _ => vlk::ir::visit::statement_reads(stmt)
                    .into_iter()
                    .any(foreign),
            }
        })
    {
        return Err("reads a register that is not a parameter");
    }
    let image = binary.image();
    let scales = index_scales(&ir);
    let mut inputs: Vec<Vec<u64>> = (0..trials::TRIALS)
        .map(|trial| {
            let registers = trials::registers(image, trial);
            ir.declaration
                .params
                .iter()
                .enumerate()
                .map(|(position, param)| {
                    if let Some(precision) = param.ty.precision() {
                        return float_input(precision, trial, position as u64);
                    }
                    // A pointer points into the region, each its own part.
                    if param.ty.is_pointer() {
                        return region_start(image.isa) + 0x2000 + 0x2000 * (position as u64 % 6);
                    }
                    if let Some(register) = trials::register_pair(&ir, param) {
                        return trials::pair_input(
                            ir.declaration.convention,
                            register,
                            &registers,
                            trial,
                            ir.big_endian,
                        );
                    }
                    let value = registers
                        .iter()
                        .find(|(register, _)| *register == param.index)
                        .map_or_else(|| eval::hash(trial, u64::from(param.index)), |r| r.1);
                    match scales.get(&param.index) {
                        Some(scale) => index_input(value, *scale),
                        None => value,
                    }
                })
                .collect()
        })
        .collect();
    let marshalling = physical_stack_call(&ir, inputs.len());
    if marshalling.is_some() {
        for (trial, input) in inputs.iter_mut().enumerate() {
            let bytes = vlk::arch::pointer_bytes(ir.isa);
            input.extend(ir.declaration.stack_params.iter().flat_map(|param| {
                (0..param.size.div_ceil(u64::from(bytes))).map(move |word| {
                    incoming_stack_word(
                        ir.isa,
                        trial as u64,
                        param.offset + (word * u64::from(bytes)) as i64,
                    )
                })
            }));
        }
    }
    let params = if let Some(call) = &marshalling {
        let abi = call.signature.abi.as_ref().expect("a physical layout");
        // One input word for each eight bytes of an argument.
        call.signature
            .params
            .iter()
            .zip(&abi.arguments)
            .flat_map(|((_, ty), value)| {
                std::iter::repeat_n(ty.to_string(), value.size.div_ceil(8) as usize)
            })
            .collect()
    } else {
        ir.declaration
            .params
            .iter()
            .map(|param| param.ty.to_string())
            .collect()
    };
    let mut candidates = vec![Candidate {
        marshalling,
        label: format!(
            "{} {} {}",
            fixture.display(),
            vlk::addr::format(function.addr),
            function.name.as_deref().unwrap_or("-")
        ),
        params,
        callees,
        ..Candidate::new(ir, rendered, inputs)
    }];
    // Each further value a structure of results holds compares as
    // the value the function returns.
    let first = &mut candidates[0];
    let members = returned_members(&first.code);
    if members.iter().any(|ty| ty.vector_bytes().is_some()) {
        return Err("returns neither an integer nor a float");
    }
    let word = first.ir.declaration.ret_type.clone();
    let returned = |ty: &CType| match ty.precision() {
        Some(_) => ty.clone(),
        None => word.clone(),
    };
    if let Some(ty) = members.first() {
        first.ir.declaration.ret_type = returned(ty);
    }
    let first = &candidates[0];
    let mut further = Vec::new();
    for (member, ty) in members.iter().enumerate().skip(1) {
        let mut ir = first.ir.clone();
        ir.declaration.ret_type = returned(ty);
        let mut held = true;
        for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            if let StmtKind::Ret { value, .. } = &mut stmt.kind {
                match value {
                    Expr::Apply {
                        op: Operation::Results,
                        args,
                    } if member < args.len() => *value = args[member].clone(),
                    _ => held = false,
                }
            }
        }
        if !held {
            break;
        }
        further.push(Candidate {
            label: format!("{} result {member}", first.label),
            ir,
            code: first.code.clone(),
            globals: first.globals.clone(),
            entry_reads: first.entry_reads.clone(),
            segment_bases: first.segment_bases.clone(),
            states: first.states.clone(),
            marshalling: first.marshalling.clone(),
            params: first.params.clone(),
            inputs: first.inputs.clone(),
            void: false,
            member,
            callees: first.callees.clone(),
        });
    }
    candidates.extend(further);
    Ok(candidates)
}

/// The registers in the sum `expr`, each with what it is multiplied by there. One set once,
/// as `assigned` says, stands for the sum it is set to.
fn factors<'e>(
    expr: &'e Expr,
    scale: i64,
    assigned: &BTreeMap<RegisterIndex, Option<&'e Expr>>,
    depth: u32,
    found: &mut BTreeMap<RegisterIndex, i64>,
) {
    let mut terms = Vec::new();
    vlk::ir::visit::sum_terms(expr, false, &mut terms);
    for (term, negative) in terms {
        let (index, by) = vlk::ir::visit::scaled(vlk::ir::visit::unmasked(term, 32));
        let index = vlk::ir::visit::unmasked(index, 32);
        let by = i64::from(by as i32) * if negative { -1 } else { 1 };
        let scale = scale.saturating_mul(by);
        let inner = match index {
            Expr::Reg { index, .. } => assigned.get(index).copied().flatten(),
            Expr::Bin { .. } if by.abs() != 1 => Some(index),
            _ => None,
        };
        match (inner, index) {
            (Some(inner), _) if depth > 0 => factors(inner, scale, assigned, depth - 1, found),
            (_, Expr::Reg { index, .. }) => {
                let known = found.entry(*index).or_default();
                *known = known.saturating_add(scale);
            }
            _ => {}
        }
    }
}

/// The parameters a function of a 32-bit target adds to a pointer parameter as an index,
/// each with the largest size of an element it is multiplied by.
pub fn index_scales(ir: &FunctionIr) -> BTreeMap<RegisterIndex, i64> {
    let mut scales = BTreeMap::new();
    if vlk::arch::pointer_bytes(ir.isa) != 4 {
        return scales;
    }
    let mut assigned: BTreeMap<RegisterIndex, Option<&Expr>> = ir
        .declaration
        .params
        .iter()
        .map(|param| (param.index, None))
        .collect();
    let statements = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    for stmt in statements() {
        let value = match &stmt.kind {
            StmtKind::Assign { value, .. } => Some(value),
            _ => None,
        };
        for written in vlk::ir::visit::statement_writes(stmt) {
            assigned
                .entry(written)
                .and_modify(|known| *known = None)
                .or_insert(value);
        }
    }
    let mut pending: Vec<&Expr> = statements().flat_map(|stmt| stmt.operands()).collect();
    while let Some(expr) = pending.pop() {
        let mut found = BTreeMap::new();
        factors(expr, 1, &assigned, 8, &mut found);
        let pointer = ir
            .declaration
            .params
            .iter()
            .any(|param| param.ty.is_pointer() && found.get(&param.index) == Some(&1));
        if pointer {
            for (index, scale) in found {
                let known = scales.entry(index).or_insert(1);
                *known = scale.abs().max(*known);
            }
        }
        pending.extend(vlk::ir::visit::children(expr));
    }
    scales
}

/// `value`, or an index near the pointer where the offset of its element is no signed word:
/// such an offset is undefined in C, and wraps on the target but not on the host.
pub fn index_input(value: u64, scale: i64) -> u64 {
    let index = i64::from(value as i32);
    if i32::try_from(index.saturating_mul(scale)).is_ok() {
        return value;
    }
    let near = index % (REGION_SIZE as i64 / scale).max(1);
    u64::from(near as u32)
}

/// The bits of a float argument for one trial.
fn float_input(precision: Precision, trial: u64, position: u64) -> u64 {
    let pick = oracle::FLOATS[eval::hash(trial, position) as usize % oracle::FLOATS.len()];
    match precision {
        Precision::Single => u64::from((pick as f32).to_bits()),
        Precision::Double => pick.to_bits(),
    }
}

/// Whether the function's code calls another function, which analysis
/// keeps as a call: a quick test that spares analyzing most runtime code.
/// Go's call to grow the stack is not counted, as analysis drops it.
pub fn calls(program: &vlk::program::Program, function: &vlk::loader::Function) -> bool {
    let size = vlk::analysis::size_of(program.image(), function);
    let Ok(blocks) = vlk::analysis::lifts::lift(program, function.addr, size, &Default::default())
    else {
        return false;
    };
    blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| match &stmt.kind {
            StmtKind::Call(call) => !call.target.is_some_and(|target| {
                program
                    .image()
                    .functions
                    .get(&target)
                    .and_then(|callee| callee.name.as_deref())
                    .is_some_and(|name| name.starts_with("runtime.morestack"))
            }),
            _ => false,
        })
}

pub fn returns_several(code: &str) -> bool {
    code.lines()
        .any(|line| line.starts_with("struct vlk_results") && line.ends_with(") {"))
}

/// The types of the values the function in `code` returns in a structure of several.
pub fn returned_members(code: &str) -> Vec<CType> {
    let Some(tag) = code
        .lines()
        .filter(|line| line.starts_with("struct vlk_results") && line.ends_with(") {"))
        .find_map(|line| line.split(' ').nth(1))
    else {
        return Vec::new();
    };
    let start = format!("struct {tag} {{ ");
    let members = code
        .lines()
        .find_map(|line| line.strip_prefix(&start)?.strip_suffix("; };"))
        .unwrap_or_else(|| panic!("no definition of struct {tag}:\n{code}"));
    members
        .split("; ")
        .map(|member| match member.split(' ').next() {
            Some("int64_t") => CType::I64,
            Some(name) => Some(CType::Named(name.to_owned()))
                .filter(|ty| ty.precision().is_some() || ty.vector_bytes().is_some())
                .unwrap_or_else(|| panic!("a result of an unknown type: {member}")),
            None => panic!("a result without a type in:\n{code}"),
        })
        .collect()
}

pub fn qualifies(ir: &FunctionIr, no_references: bool, mode: Mode) -> Result<(), &'static str> {
    let memory = mode == Mode::Memory;
    let value = |ty: &CType| {
        integer(ty)
            || matches!(ty.to_string().as_str(), "float" | "double")
            || (memory && ty.is_pointer())
    };
    if let Some(ret) = std::iter::once(&ir.declaration.ret_type)
        .chain(
            ir.declaration
                .signature
                .iter()
                .map(|signature| &signature.ret),
        )
        .find(|ty| !value(ty) && !(memory && **ty == CType::Void))
    {
        return Err(if *ret == CType::Void {
            "returns nothing"
        } else {
            "returns neither an integer nor a float"
        });
    }
    // The printed code runs on this host, which reads the bytes of a value
    // in the other order.
    if memory && ir.big_endian {
        return Err("reads memory most significant byte first");
    }
    if ir.declaration.variadic
        || (!ir.declaration.stack_params.is_empty() && physical_stack_signature(ir).is_none())
    {
        return Err("takes arguments on the stack");
    }
    if !ir
        .declaration
        .params
        .iter()
        .map(|param| &param.ty)
        .chain(
            ir.declaration
                .signature
                .iter()
                .flat_map(|signature| signature.params.iter().map(|(_, ty)| ty)),
        )
        .all(value)
    {
        return Err("takes an argument that is neither an integer nor a float");
    }
    if ir.declaration.params.len() > 16 {
        return Err("takes more than 16 arguments");
    }
    if !no_references {
        return Err("refers to data");
    }
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Store { .. } if !memory => return Err("accesses memory"),
            // The host's addresses do not fit the four bytes such a store
            // writes, so the printed code cannot keep one there.
            StmtKind::Store {
                value, width: 4, ..
            } if vlk::arch::pointer_bytes(ir.isa) == 4 && frame_address(ir, value) => {
                return Err("keeps the address of a local in memory");
            }
            StmtKind::Store { .. } => {}
            StmtKind::BrIndirect { .. } => return Err("jumps indirectly"),
            StmtKind::Machine {
                instruction: vlk::ir::MachineInstruction::Atomic { .. },
                ..
            } if !memory => return Err("accesses memory"),
            StmtKind::Machine {
                instruction: vlk::ir::MachineInstruction::Atomic { .. },
                ..
            } => {}
            StmtKind::Machine { .. } => return Err("requires an external machine-state source"),
            StmtKind::Unsupported { .. } => return Err("has an unsupported instruction"),
            StmtKind::BrifFlags { .. } => return Err("branches on flags"),
            StmtKind::Assign { .. }
            | StmtKind::Call(_)
            | StmtKind::Brif { .. }
            | StmtKind::Br { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Ret { .. }
            | StmtKind::Trap(_)
            | StmtKind::ExceptionReturn => {}
        }
        for operand in stmt.operands() {
            pure(operand, memory)?;
        }
    }
    // The other pass takes what this one leaves to memory.
    if memory
        && !ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(touches_memory)
    {
        return Err("computes on registers alone");
    }
    Ok(())
}

pub fn touches_memory(stmt: &Stmt) -> bool {
    fn loads(expr: &Expr) -> bool {
        match expr {
            Expr::Load { .. } => true,
            Expr::Reg { .. } | Expr::Const(..) => false,
            Expr::Bin { lhs, rhs, .. } => loads(lhs) || loads(rhs),
            Expr::SignExtend { value, .. } => loads(value),
            Expr::Select(select) => {
                let Select {
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                loads(lhs) || loads(rhs) || loads(then) || loads(els)
            }
            Expr::Apply { args, .. } => args.iter().any(loads),
        }
    }
    matches!(&stmt.kind, StmtKind::Store { .. })
        || matches!(
            &stmt.kind,
            StmtKind::Machine {
                instruction: vlk::ir::MachineInstruction::Atomic { .. },
                ..
            }
        )
        || stmt.operands().into_iter().any(loads)
}

pub fn pure(expr: &Expr, memory: bool) -> Result<(), &'static str> {
    match expr {
        Expr::Reg { .. } | Expr::Const(..) => Ok(()),
        Expr::Load { addr, .. } if memory => pure(addr, memory),
        Expr::Load { .. } => Err("accesses memory"),
        Expr::Bin { lhs, rhs, .. } => pure(lhs, memory).and(pure(rhs, memory)),
        Expr::SignExtend { value, .. } => pure(value, memory),
        Expr::Select(select) => {
            let Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            pure(lhs, memory)
                .and(pure(rhs, memory))
                .and(pure(then, memory))
                .and(pure(els, memory))
        }
        Expr::Apply { op, args } => match op {
            Operation::LongDouble
            | Operation::ExtendSignificand { .. }
            | Operation::ExtendTop(_)
            | Operation::RoundExtended(_)
            | Operation::Extended(_) => Err("computes on 80-bit floats"),
            Operation::VaList => Err("reads further arguments"),
            _ => args.iter().try_for_each(|arg| pure(arg, memory)),
        },
    }
}

pub fn integer(ty: &CType) -> bool {
    match ty {
        CType::Int { .. } => true,
        CType::Named(name) => {
            !name.contains(['*', '[', '(']) && {
                !name
                    .split_whitespace()
                    .any(|word| ["float", "double", "struct", "union", "class"].contains(&word))
            }
        }
        CType::Void | CType::Pointer(_) | CType::Array(_) | CType::Function { .. } => false,
    }
}

#[derive(Default)]
pub struct Findings {
    pub compiled: usize,
    pub failed: usize,
    pub compared: usize,
    pub runs: usize,
    pub differing: usize,
    pub skipped: BTreeMap<String, usize>,
    pub lines: Vec<String>,
}

impl Findings {
    fn add(&mut self, other: Self) {
        self.compiled += other.compiled;
        self.failed += other.failed;
        self.compared += other.compared;
        self.runs += other.runs;
        self.differing += other.differing;
        for (reason, count) in other.skipped {
            *self.skipped.entry(reason).or_default() += count;
        }
        self.lines.extend(other.lines);
    }
}

#[derive(Clone, PartialEq)]
pub enum ExecutionOutcome {
    /// The result, the checksum of memory after the run in the memory pass,
    /// and the calls.
    Value(u64, Option<u64>, Vec<Called>),
    /// The checksum and the calls up to the trap.
    Trap(Option<u64>, Vec<Called>),
    Other(String),
}

#[derive(Debug, PartialEq)]
pub enum ExpectedOutcome {
    /// The result, and those of its bits that no convention leaves open.
    Return {
        value: u64,
        defined: u64,
    },
    Trap,
}

#[derive(Debug, PartialEq)]
pub struct Interpretation {
    pub outcome: ExpectedOutcome,
    pub checksum: Option<u64>,
    pub calls: Vec<Called>,
}

pub struct Expected {
    pub function: usize,
    pub trial: u64,
    pub arguments: Vec<u64>,
    pub outcome: ExpectedOutcome,
    pub checksum: Option<u64>,
    pub calls: Vec<Called>,
}

/// Compiles each group at both optimization levels and compares every run.
pub fn check(
    fixtures: &[Fixture],
    scratch: &Path,
    mode: Mode,
    compiler_args: &[&str],
) -> Vec<Findings> {
    fixtures
        .iter()
        .map(|fixture| check_fixture(fixture, scratch, mode, compiler_args))
        .collect()
}

/// Functions of several fixtures are compiled together: most of the time goes into starting
/// the compiler, the linker and the programs, not into what these are given.
pub fn check_parallel(fixtures: &[Fixture], scratch: &Path, mode: Mode) -> Vec<Findings> {
    let mut candidates: Vec<(usize, &Candidate)> = (fixtures.iter().enumerate())
        .flat_map(|(index, fixture)| fixture.candidates.iter().map(move |found| (index, found)))
        .collect();
    candidates.sort_by_key(|(_, candidate)| candidate.ir.isa as u8);
    let batches: Vec<_> = candidates
        .chunk_by(|(_, a), (_, b)| a.ir.isa == b.ir.isa)
        .flat_map(|same_isa| same_isa.chunks(64))
        .enumerate()
        .collect();
    let checked = common::in_parallel(&batches, |(index, batch)| {
        let directory = scratch.join(index.to_string());
        std::fs::create_dir_all(&directory)
            .unwrap_or_else(|error| panic!("{}: {error}", directory.display()));
        // A batch that never ends is known by this line alone.
        let (count, first) = (batch.len(), &batch[0].1.label);
        eprintln!("recompile start {index}: {count} functions from {first}");
        let candidates: Vec<(&Fixture, &Candidate)> = (batch.iter())
            .map(|(fixture, candidate)| (&fixtures[*fixture], *candidate))
            .collect();
        check_together(&candidates, &directory, mode, &[])
    });
    let mut results: Vec<Findings> = fixtures.iter().map(|_| Findings::default()).collect();
    for ((_, batch), checked) in batches.iter().zip(checked) {
        for ((fixture, _), found) in batch.iter().zip(checked) {
            results[*fixture].add(found);
        }
    }
    results
}

pub fn check_fixture(
    fixture: &Fixture,
    scratch: &Path,
    mode: Mode,
    compiler_args: &[&str],
) -> Findings {
    let candidates: Vec<&Candidate> = fixture.candidates.iter().collect();
    check_batch(fixture, &candidates, scratch, mode, compiler_args)
}

pub fn frame_address(ir: &FunctionIr, value: &Expr) -> bool {
    let sp = vlk::arch::stack_pointer(ir.isa);
    match value {
        Expr::Bin {
            op: vlk::ir::BinOp::Add,
            lhs,
            rhs,
            ..
        } => {
            matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp)
                && matches!(rhs.as_ref(), Expr::Const(..))
        }
        Expr::Reg { index, .. } => *index == sp,
        _ => false,
    }
}

pub fn check_batch(
    fixture: &Fixture,
    candidates: &[&Candidate],
    scratch: &Path,
    mode: Mode,
    compiler_args: &[&str],
) -> Findings {
    let candidates: Vec<_> = (candidates.iter())
        .map(|candidate| (fixture, *candidate))
        .collect();
    let mut whole = Findings::default();
    for found in check_together(&candidates, scratch, mode, compiler_args) {
        whole.add(found);
    }
    whole
}

/// Compares functions for one ISA in one program; what is found of each.
fn check_together(
    candidates: &[(&Fixture, &Candidate)],
    scratch: &Path,
    mode: Mode,
    compiler_args: &[&str],
) -> Vec<Findings> {
    let (fixtures, candidates): (Vec<&Fixture>, Vec<&Candidate>) =
        candidates.iter().copied().unzip();
    let candidates = candidates.as_slice();
    let mut arguments = compiler_args.to_vec();
    if let Some(candidate) = candidates.first() {
        arguments.extend(target_flags(candidate.ir.isa));
    }
    if candidates
        .first()
        .is_some_and(|candidate| vlk::arch::pointer_bytes(candidate.ir.isa) == 4)
    {
        arguments.extend(LOW_PAGES);
    }
    let compiler_args = arguments.as_slice();
    let started = std::time::Instant::now();
    let mut results: Vec<Findings> = candidates.iter().map(|_| Findings::default()).collect();
    let initial_memory: Vec<Vec<(u64, u64)>> = candidates
        .iter()
        .zip(&fixtures)
        .map(|(candidate, fixture)| {
            let mut memory = fixture.initial_memory.clone();
            memory.extend(table_words(&candidate.ir));
            memory
        })
        .collect();
    let initial_memory: Vec<&[(u64, u64)]> = initial_memory.iter().map(Vec::as_slice).collect();
    for candidate in candidates {
        for trial in 0..candidate.inputs.len() as u64 {
            segment_state(candidate, trial)
                .unwrap_or_else(|reason| panic!("{}: {reason}", candidate.label));
        }
    }
    if candidates.is_empty() {
        return results;
    }
    let syntax_started = std::time::Instant::now();
    let (alive, failures) = compiles(candidates, &initial_memory, &scratch.join("check.c"), mode);
    let syntax_seconds = syntax_started.elapsed().as_secs_f64();
    for (index, message) in &failures {
        let candidate = candidates[*index];
        let result = &mut results[*index];
        result.failed += 1;
        result
            .lines
            .push(format!("{}: does not compile: {message}", candidate.label));
    }
    for &index in &alive {
        results[index].compiled = 1;
    }
    if alive.is_empty() {
        return results;
    }
    let source = program(candidates, &initial_memory, &alive, mode);
    let build_started = std::time::Instant::now();
    let programs = LEVELS.map(|level| build(&source, scratch, level, compiler_args));
    let build_seconds = build_started.elapsed().as_secs_f64();

    let mut requests = String::new();
    for &index in &alive {
        for input in &candidates[index].inputs {
            requests.push_str(&request('c', index, input));
        }
    }
    let canonical_started = std::time::Instant::now();
    let printed = run(&programs[0], &requests);
    let canonical_seconds = canonical_started.elapsed().as_secs_f64();
    let interpretation_started = std::time::Instant::now();
    let mut canonical = printed.lines().map(|line| {
        line.split_whitespace()
            .map(|word| u64::from_str_radix(word, 16).expect("a hex value"))
            .collect::<Vec<u64>>()
    });
    let mut expected = Vec::new();
    for &index in &alive {
        let candidate = candidates[index];
        let mut arguments = Vec::new();
        for _ in &candidate.inputs {
            arguments.push(canonical.next().unwrap_or_default());
        }
        if arguments.is_empty() {
            continue;
        }
        let result = &mut results[index];
        // Another function's address differs between the binary and
        // the compiled program.
        if !declared_functions(&candidate.code).is_empty() {
            *result
                .skipped
                .entry("takes a function's address".to_owned())
                .or_default() += arguments.len();
            continue;
        }
        let interpreted = interpretations(fixtures[index], candidate, &arguments, mode);
        let trials = arguments.into_iter().zip(interpreted).enumerate();
        for (trial, (arguments, interpreted)) in trials {
            match interpreted {
                Ok(interpreted) => expected.push(Expected {
                    function: index,
                    trial: trial as u64,
                    arguments,
                    checksum: interpreted.checksum,
                    calls: interpreted.calls,
                    outcome: interpreted.outcome,
                }),
                Err(reason) => *result.skipped.entry(reason).or_default() += 1,
            }
        }
    }

    let interpretation_seconds = interpretation_started.elapsed().as_secs_f64();
    let execution_started = std::time::Instant::now();
    let mut requests = String::new();
    for run in &expected {
        requests.push_str(&request_run(run.function, run.trial, &run.arguments));
    }
    let printed = programs.map(|program| run(&program, &requests));
    let execution_seconds = execution_started.elapsed().as_secs_f64();
    let comparison_started = std::time::Instant::now();
    let outputs: Vec<Vec<ExecutionOutcome>> = printed
        .iter()
        .map(|output| {
            let mut ran: Vec<ExecutionOutcome> =
                output.lines().map(parse_execution_outcome).collect();
            ran.resize(
                expected.len(),
                ExecutionOutcome::Other("the program stopped".to_owned()),
            );
            ran
        })
        .collect();

    let mut agreeing: BTreeMap<usize, bool> = BTreeMap::new();
    for (position, run) in expected.iter().enumerate() {
        let candidate = candidates[run.function];
        let result = &mut results[run.function];
        // An address no page can be mapped at, as one past the 48 bits of
        // addresses, leaves the compiled code nothing to read there.
        if outputs
            .iter()
            .any(|ran| ran[position] == ExecutionOutcome::Other("unreachable".to_owned()))
        {
            *result
                .skipped
                .entry("reaches memory no page can map".to_owned())
                .or_default() += 1;
            continue;
        }
        result.runs += 1;
        let differing: Vec<(&str, &ExecutionOutcome)> = LEVELS
            .iter()
            .zip(&outputs)
            .map(|(level, ran)| (*level, &ran[position]))
            .filter(|(_, ran)| !agrees(ran, run, candidate))
            .collect();
        let same = agreeing.entry(run.function).or_insert(true);
        if differing.is_empty() || !std::mem::replace(same, false) {
            continue;
        }
        let shown: Vec<String> = run
            .arguments
            .iter()
            .map(|value| format!("0x{value:x}"))
            .collect();
        let printed: Vec<String> = differing
            .iter()
            .map(|(level, ran)| format!("{} at {level}", describe(ran, mask(candidate))))
            .collect();
        let wanted = match run.outcome {
            ExpectedOutcome::Return { value, .. } => {
                describe_value(value & mask(candidate), run.checksum, &run.calls)
            }
            ExpectedOutcome::Trap => {
                format!("a trap{}", describe_effects(run.checksum, &run.calls))
            }
        };
        result.lines.push(format!(
            "{}: trial {} ({}): pseudo-C gives {}, IR gives {wanted} ({})",
            candidate.label,
            run.trial,
            shown.join(", "),
            printed.join(", "),
            candidate.ir.declaration.ret_type
        ));
    }
    for (index, same) in agreeing {
        results[index].compared = 1;
        results[index].differing = usize::from(!same);
    }
    eprintln!(
        "recompile phase {}: total={:.3} syntax={syntax_seconds:.3} canonical={canonical_seconds:.3} interpret={interpretation_seconds:.3} execute={execution_seconds:.3} build={:.3} compare={:.3}",
        candidates[0].label,
        started.elapsed().as_secs_f64(),
        build_seconds,
        comparison_started.elapsed().as_secs_f64()
    );
    results
}

/// `ir` returning the parts `slices` of its result as one value: those of its `registers`
/// return registers, or of the object in memory it was given an address for.
fn returning_joined(
    ir: &FunctionIr,
    registers: Option<usize>,
    slices: &[ObjectSlice],
) -> FunctionIr {
    let mut joined = ir.clone();
    joined.declaration.ret_type = CType::U64;
    joined.declaration.signature = None;
    let returns = joined
        .code
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.stmts)
        .filter_map(|stmt| match &mut stmt.kind {
            StmtKind::Ret { value, .. } => Some(value),
            _ => None,
        });
    let mut found = false;
    for value in returns {
        let parts: Vec<Expr> = match (registers, &*value) {
            (
                Some(count),
                Expr::Apply {
                    op: Operation::Results,
                    args,
                },
            ) => {
                assert_eq!(args.len(), count, "the parts of a returned object");
                args.to_vec()
            }
            (Some(count), value) => {
                assert_eq!(count, 1, "a return of one part");
                vec![value.clone()]
            }
            (None, _) => slices
                .iter()
                .map(|slice| Expr::load(Expr::number(AGGREGATE_RESULT + slice.offset), slice.bytes))
                .collect(),
        };
        *value = parts
            .into_iter()
            .zip(slices)
            .map(|(part, slice)| Expr::bin(BinOp::And, part, Expr::number(slice.mask)))
            .reduce(|value, part| {
                let scaled = Expr::bin(BinOp::Mul, value, Expr::number(RESULT_FACTOR));
                Expr::bin(BinOp::Add, scaled, part)
            })
            .expect("a result has parts");
        found = true;
    }
    assert!(found, "a function that returns an object needs a return");
    joined
}

pub fn object_mask(value: &ValueAbi, offset: u64, bytes: u8) -> u64 {
    (0..u64::from(bytes) * 8).fold(0, |mask, bit| {
        let position = offset * 8 + bit;
        if value
            .defined_bits
            .iter()
            .any(|&(start, count)| (start..start + count).contains(&position))
        {
            mask | (1 << bit)
        } else {
            mask
        }
    })
}

pub fn aggregate_candidate(
    ir: FunctionIr,
    inputs: Vec<Vec<u64>>,
    upper_bits: Vec<u64>,
) -> Candidate {
    let signature = ir
        .declaration
        .signature
        .as_ref()
        .expect("a logical signature");
    let abi = signature.abi.as_ref().expect("a supported ABI");
    assert_eq!(signature.params.len(), abi.arguments.len());
    assert!(!signature.variadic);
    assert_eq!(inputs.len(), upper_bits.len());
    let words: usize = abi
        .arguments
        .iter()
        .map(|arg| arg.size.div_ceil(8) as usize)
        .sum();
    assert!(words <= 16);
    assert!(inputs.iter().all(|input| input.len() == words));
    for value in abi.arguments.iter().chain(abi.result.iter()) {
        value.validate().expect("a valid object ABI");
    }
    for ((_, ty), value) in signature.params.iter().zip(&abi.arguments) {
        assert_aggregate_definition(&ir, ty, value, abi.convention);
    }
    if let Some(result) = &abi.result {
        assert_aggregate_definition(&ir, &signature.ret, result, abi.convention);
    }
    let result = abi.result.as_ref().expect("an observable returned object");
    let direct = match &result.passing {
        Passing::Direct(pieces) => Some(pieces),
        Passing::Indirect { .. } => None,
    };
    let slices: Vec<ObjectSlice> = match direct {
        Some(pieces) => pieces
            .iter()
            .map(|piece| {
                assert!(matches!(piece.location, AbiLocation::Register(_)));
                ObjectSlice {
                    offset: piece.object_offset,
                    bytes: u8::try_from(piece.bytes).expect("a register word"),
                    mask: object_mask(result, piece.object_offset, piece.bytes as u8),
                }
            })
            .collect(),
        None => (0..result.size)
            .step_by(8)
            .map(|offset| {
                let bytes = (result.size - offset).min(8) as u8;
                ObjectSlice {
                    offset,
                    bytes,
                    mask: object_mask(result, offset, bytes),
                }
            })
            .collect(),
    };
    for &(start, count) in &result.defined_bits {
        for bit in start..start + count {
            assert!(slices.iter().any(|slice| {
                (slice.offset * 8..slice.offset * 8 + u64::from(slice.bytes) * 8).contains(&bit)
            }));
        }
    }
    let rendered = vlk::render::render_with_dependencies(&ir, &[], &Default::default(), &[]);
    assert!(rendered.segment_bases.is_empty());
    assert!(
        slices.iter().any(|slice| slice.mask != 0),
        "the result needs defined bits"
    );
    let signature = signature.clone();
    Candidate {
        params: vec!["uint64_t".to_owned(); words],
        void: false,
        marshalling: Some(AggregateCall {
            signature,
            results: slices.clone(),
            upper_bits,
        }),
        ..Candidate::new(
            returning_joined(&ir, direct.map(Vec::len), &slices),
            rendered,
            inputs,
        )
    }
}

pub fn assert_aggregate_definition(
    ir: &FunctionIr,
    ty: &CType,
    value: &ValueAbi,
    profile: Convention,
) {
    if !value.aggregate {
        return;
    }
    let name = ty.to_string();
    let definition = ir
        .types
        .definitions
        .iter()
        .find(|definition| definition.name == name)
        .unwrap_or_else(|| panic!("missing definition for {name}"));
    assert_eq!(definition.size, value.size, "{name}");
    assert_eq!(definition.alignment, Some(value.alignment), "{name}");
    let mut names = vec![name];
    let mut seen = BTreeSet::new();
    while let Some(name) = names.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let definition = ir
            .types
            .definitions
            .iter()
            .find(|definition| definition.name == name)
            .unwrap_or_else(|| panic!("missing nested definition for {name}"));
        assert!(
            definition.compatible_with.contains(&profile),
            "{name}: {profile:?}"
        );
        names.extend(definition.contains.iter().cloned());
    }
}

pub fn assert_aggregate_oracle(candidate: &Candidate, oracle: impl Fn(&[u64], ObjectSlice) -> u64) {
    let fixture = Fixture {
        name: "aggregate oracle".into(),
        convention: eval::Convention {
            arguments: &[],
            clobbered: vlk::types::Registers::default(),
        },
        entry_registers: Vec::new(),
        initial_memory: Vec::new(),
        functions: 1,
        excluded: BTreeMap::new(),
        candidates: Vec::new(),
    };
    let call = candidate.marshalling.as_ref().expect("an object call");
    for (trial, input) in candidate.inputs.iter().enumerate() {
        let outcome = interpret(&fixture, candidate, trial as u64, input, Mode::Registers)
            .unwrap_or_else(|reason| panic!("{} trial {trial}: {reason}", candidate.label));
        let Outcome::Return {
            value,
            calls,
            memory,
        } = outcome
        else {
            panic!("{} trial {trial}: {outcome:?}", candidate.label)
        };
        let expected = joined_results(
            call.results
                .iter()
                .map(|slice| oracle(input, *slice) & slice.mask),
        );
        assert_eq!(value, expected, "{} trial {trial}", candidate.label);
        assert!(calls.is_empty(), "{} trial {trial}", candidate.label);
        assert!(memory.is_empty(), "{} trial {trial}", candidate.label);
    }
}

pub type AggregateState = (Vec<(RegisterIndex, u64)>, Vec<(u64, u64)>);

pub fn aggregate_state(
    isa: Isa,
    call: &AggregateCall,
    arguments: &[u64],
    trial: u64,
) -> AggregateState {
    let abi = call.signature.abi.as_ref().expect("a supported ABI");
    let upper = call.upper_bits[trial as usize];
    let mut registers = Vec::new();
    let mut memory = BTreeMap::new();
    let mut cursor = 0;
    let mut bind = |location, value, bytes| match location {
        AbiLocation::Register(index) => registers.push((index, value)),
        AbiLocation::Stack(offset) => {
            let address = eval::entry_stack(isa).wrapping_add_signed(offset);
            for byte in 0..bytes {
                memory.insert(address + byte, (value >> (8 * byte)) as u8);
            }
        }
    };
    let mut objects = BTreeMap::new();
    for (position, value) in abi.arguments.iter().enumerate() {
        let words = value.size.div_ceil(8) as usize;
        let source = &arguments[cursor..cursor + words];
        cursor += words;
        let bytes: Vec<u8> = (0..value.size)
            .map(|byte| (source[byte as usize / 8] >> (8 * (byte % 8))) as u8)
            .collect();
        let word = |offset: u64, size: u64| {
            let count = size.min(8);
            let mask = if count == 8 {
                u64::MAX
            } else {
                (1 << (8 * count)) - 1
            };
            (0..count).fold(upper & !mask, |word, byte| {
                word | u64::from(bytes[(offset + byte) as usize]) << (8 * byte)
            })
        };
        match &value.passing {
            Passing::Direct(pieces) => {
                for piece in pieces {
                    for part in (0..piece.bytes).step_by(8) {
                        let location = match piece.location {
                            AbiLocation::Register(index) => {
                                assert_eq!(part, 0);
                                AbiLocation::Register(index)
                            }
                            AbiLocation::Stack(offset) => AbiLocation::Stack(offset + part as i64),
                        };
                        let bytes = (piece.bytes - part).min(8);
                        bind(location, word(piece.object_offset + part, bytes), bytes);
                    }
                }
            }
            Passing::Indirect { pointer, .. } => {
                assert!(value.size <= 0x1000 && value.alignment <= 0x1000);
                let address = AGGREGATE_STORAGE + position as u64 * 0x1000;
                assert_eq!(address % value.alignment, 0);
                bind(*pointer, address, 8);
                for (offset, byte) in bytes.into_iter().enumerate() {
                    objects.insert(address + offset as u64, byte);
                }
            }
        }
    }
    assert_eq!(cursor, arguments.len());
    if let Some(result) = &abi.result
        && let Passing::Indirect { pointer, .. } = &result.passing
    {
        assert!(result.size <= 0x1000 && result.alignment <= 0x1000);
        assert_eq!(AGGREGATE_RESULT % result.alignment, 0);
        bind(*pointer, AGGREGATE_RESULT, 8);
        objects.extend((0..result.size).map(|offset| {
            (
                AGGREGATE_RESULT + offset,
                (upper >> (8 * (offset % 8))) as u8,
            )
        }));
    }
    memory.extend(objects);
    let mut words = BTreeMap::new();
    for (address, byte) in memory {
        let base = address & !7;
        let word = words.entry(base).or_insert_with(|| {
            (0..8).fold(0, |word, offset| {
                word | (eval::hash(trial, base + offset) & 0xff) << (8 * offset)
            })
        });
        let shift = 8 * (address - base);
        *word = (*word & !(0xff << shift)) | u64::from(byte) << shift;
    }
    (registers, words.into_iter().collect())
}

pub fn interpretations(
    fixture: &Fixture,
    candidate: &Candidate,
    arguments: &[Vec<u64>],
    mode: Mode,
) -> Vec<Result<Interpretation, String>> {
    let mut interpreted = Vec::new();
    let trials = arguments.iter().enumerate();
    for (trial, arguments) in trials {
        let trial = trial as u64;
        let (outcome, defined, calls) =
            match interpret_noting(fixture, candidate, trial, arguments, mode) {
                Ok(ran) => ran,
                Err(reason) => {
                    interpreted.push(Err(reason.to_owned()));
                    continue;
                }
            };
        let checksum = (mode == Mode::Memory)
            .then(|| memory_checksum(fixture, candidate, trial, arguments, &outcome));
        let outcome = match outcome {
            Outcome::Return { value, .. } => ExpectedOutcome::Return { value, defined },
            Outcome::Trap { .. } => ExpectedOutcome::Trap,
            Outcome::Unknown(reason) => {
                interpreted.push(Err(reason.to_owned()));
                continue;
            }
        };
        interpreted.push(Ok(Interpretation {
            outcome,
            checksum,
            calls,
        }));
    }
    interpreted
}

pub fn interpret(
    fixture: &Fixture,
    candidate: &Candidate,
    trial: u64,
    arguments: &[u64],
    mode: Mode,
) -> Result<Outcome, &'static str> {
    interpret_noting(fixture, candidate, trial, arguments, mode).map(|(outcome, ..)| outcome)
}

/// The outcome, with only what the run changed of the region, the bits of its result that
/// do not come from those a callee's convention leaves open, and the calls as the printed
/// code gives them.
fn interpret_noting(
    fixture: &Fixture,
    candidate: &Candidate,
    trial: u64,
    arguments: &[u64],
    mode: Mode,
) -> Result<(Outcome, u64, Vec<Called>), &'static str> {
    if arguments.len() != candidate.params.len() {
        return Err("the driver gave no arguments");
    }
    let (mut registers, aggregate_memory): AggregateState =
        if let Some(call) = &candidate.marshalling {
            aggregate_state(candidate.ir.isa, call, arguments, trial)
        } else {
            (
                candidate
                    .ir
                    .declaration
                    .params
                    .iter()
                    .zip(arguments)
                    .map(|(param, bits)| {
                        let value = if candidate.ir.widened(param) {
                            as_double(*bits)
                        } else {
                            *bits
                        };
                        (param.index, value)
                    })
                    .collect(),
                Vec::new(),
            )
        };
    registers.extend_from_slice(&fixture.entry_registers);
    // The region holds what the trial's seed hashes, whatever seed reads
    // the rest, so a second seed tells registers apart and not memory.
    let region = if mode == Mode::Memory {
        let start = region_start(candidate.ir.isa);
        vec![eval::DataRange {
            start,
            bytes: (start..start + REGION_SIZE)
                .map(|address| eval::hash(trial, address) as u8)
                .collect(),
            read_only: false,
        }]
    } else {
        Vec::new()
    };
    let region = eval::Data::new(region);
    let mut memory = fixture.initial_memory.clone();
    memory.extend(table_words(&candidate.ir));
    memory.extend(aggregate_memory);
    if let Some(state) = segment_state(candidate, trial)
        .unwrap_or_else(|reason| panic!("{}: {reason}", candidate.label))
    {
        for dependency in &candidate.segment_bases {
            let index = match dependency.segment {
                SegmentBase::Fs => 16,
                SegmentBase::Gs => 17,
            };
            registers.push((
                index,
                state.base(dependency.segment).expect("configured segment"),
            ));
        }
        memory.extend_from_slice(&state.memory);
    }
    let setup = eval::Setup {
        seed: trial,
        convention: eval::Convention {
            arguments: fixture.convention.arguments,
            clobbered: fixture.convention.clobbered,
        },
        registers: &registers,
        memory: &memory,
        step_limit: trials::STEP_LIMIT,
    };
    let mut relocated = None;
    if !candidate.entry_reads.is_empty() {
        let sp = vlk::arch::stack_pointer(candidate.ir.isa);
        if candidate.marshalling.is_some()
            || candidate
                .ir
                .code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp))
        {
            return Err("requires an unnormalized target frame");
        }
        // Use a frame address the host can map for both C and IR execution.
        let mut ir = candidate.ir.clone();
        for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            for value in stmt.operands_mut() {
                *value = vlk::ir::visit::substitute_values(
                    value.clone(),
                    &[(sp, Expr::number(frame_base(candidate.ir.isa)))],
                );
            }
        }
        relocated = Some(ir);
    }
    let ir = relocated.as_ref().unwrap_or(&candidate.ir);
    let noting = calls::noting_goroutine(ir);
    let ir = noting.as_ref().unwrap_or(ir);
    let run = |setup: &eval::Setup<'_>, inverted: bool| {
        let mut noted = calls::Noted::new(candidate, ir, trial, inverted);
        let mut outcome = eval::run_with_data(ir, setup, &region, &mut noted);
        if let Outcome::Return { memory, .. } | Outcome::Trap { memory, .. } = &mut outcome {
            memory.retain(|address, byte| region.byte(*address) != Some(*byte));
        }
        if let Outcome::Return { value, .. } = &mut outcome
            && ir.declaration.ret_type.precision() == Some(Precision::Single)
            && ir.held_result() == Some(Precision::Double)
        {
            *value = u64::from((f64::from_bits(*value) as f32).to_bits());
        }
        (outcome, noted)
    };
    let (outcome, noted) = run(&setup, false);
    if noted.local {
        return Err("passes the address of a local");
    }
    if let Outcome::Unknown(reason) = outcome {
        return Err(reason);
    }
    let mut defined = u64::MAX;
    if noted.leaves_open()
        && let Outcome::Return { value, .. } = &outcome
        && let Outcome::Return { value: other, .. } = run(&setup, true).0
    {
        defined = !(value ^ other);
    }
    let reseeded = eval::Setup {
        seed: OTHER_SEED + trial,
        ..setup
    };
    if !same_outcome(&outcome, &run(&reseeded, false).0, candidate) {
        return Err("reads a register that is not a parameter");
    }
    Ok((outcome, defined, noted.calls))
}

/// The bits of the double that holds the single `bits`.
fn as_double(bits: u64) -> u64 {
    f64::from(f32::from_bits(bits as u32)).to_bits()
}

pub fn mask(candidate: &Candidate) -> u64 {
    if candidate.ir.declaration.ret_type.precision() == Some(Precision::Single) {
        return 0xffff_ffff;
    }
    match trials::return_bits(&candidate.ir.declaration.ret_type) {
        Some(bits) if bits < 64 => (1 << bits) - 1,
        _ => u64::MAX,
    }
}

pub fn same_outcome(a: &Outcome, b: &Outcome, candidate: &Candidate) -> bool {
    match (a, b) {
        (
            Outcome::Return {
                value: x,
                calls: xc,
                memory: xm,
            },
            Outcome::Return {
                value: y,
                calls: yc,
                memory: ym,
            },
        ) => (candidate.void || x & mask(candidate) == y & mask(candidate)) && xc == yc && xm == ym,
        (
            Outcome::Trap {
                calls: xc,
                memory: xm,
            },
            Outcome::Trap {
                calls: yc,
                memory: ym,
            },
        ) => xc == yc && xm == ym,
        _ => false,
    }
}

pub fn agrees(ran: &ExecutionOutcome, run: &Expected, candidate: &Candidate) -> bool {
    match (ran, &run.outcome) {
        (
            ExecutionOutcome::Value(value, sum, calls),
            ExpectedOutcome::Return {
                value: wanted,
                defined,
            },
        ) => {
            (candidate.void
                || (value ^ wanted) & mask(candidate) & defined == 0
                || candidate
                    .ir
                    .declaration
                    .ret_type
                    .precision()
                    .is_some_and(|precision| {
                        let bits = if precision == Precision::Single {
                            32
                        } else {
                            64
                        };
                        same_float(*value, *wanted, bits)
                    }))
                && *sum == run.checksum
                && calls::same(calls, &run.calls)
        }
        (ExecutionOutcome::Trap(sum, calls), ExpectedOutcome::Trap) => {
            *sum == run.checksum && calls::same(calls, &run.calls)
        }
        _ => false,
    }
}

/// Whether both are a float that is no number: which one an operation gives
/// depends on the processor.
fn same_float(a: u64, b: u64, bits: u32) -> bool {
    let nan = |value: u64| match bits {
        32 => f32::from_bits(value as u32).is_nan(),
        64 => f64::from_bits(value).is_nan(),
        _ => false,
    };
    nan(a) && nan(b)
}

fn describe_value(value: u64, checksum: Option<u64>, calls: &[Called]) -> String {
    format!("0x{value:x}{}", describe_effects(checksum, calls))
}

fn describe_effects(checksum: Option<u64>, calls: &[Called]) -> String {
    let mut text = String::new();
    if let Some(sum) = checksum {
        write!(text, " and memory {sum:x}").expect("writing to a String");
    }
    if !calls.is_empty() {
        write!(text, " and the calls{}", calls::shown(calls)).expect("writing to a String");
    }
    text
}

pub fn describe(ran: &ExecutionOutcome, mask: u64) -> String {
    match ran {
        ExecutionOutcome::Value(value, sum, calls) => describe_value(value & mask, *sum, calls),
        ExecutionOutcome::Trap(sum, calls) => format!("a trap{}", describe_effects(*sum, calls)),
        ExecutionOutcome::Other(text) => text.clone(),
    }
}

pub fn parse_execution_outcome(line: &str) -> ExecutionOutcome {
    let mut words = line.split_whitespace().peekable();
    let hex = |word: &str| {
        u64::from_str_radix(word, 16).unwrap_or_else(|error| panic!("{line:?}: {error}"))
    };
    let kind = words.next();
    let value = match kind {
        Some("v") => hex(words.next().expect("a value")),
        Some("trap") => 0,
        _ => return ExecutionOutcome::Other(line.to_owned()),
    };
    let sum = words.next_if(|word| !word.starts_with('@')).map(hex);
    let calls = calls::parse(words);
    if kind == Some("trap") {
        ExecutionOutcome::Trap(sum, calls)
    } else {
        ExecutionOutcome::Value(value, sum, calls)
    }
}

/// Whether `address` lies in the frame of `ir` at [`frame_base`], or where its caller keeps
/// room for it: the printed code keeps what the function stores there where the compiler
/// likes.
fn in_own_frame(ir: &FunctionIr, address: u64) -> bool {
    let at = address.wrapping_sub(frame_base(ir.isa)) as i64;
    at >= -(REGION_SIZE as i64)
        && vlk_analysis::passes::memory::private_slot(
            at,
            1,
            vlk_analysis::passes::memory::spill_range(ir),
        )
}

/// The checksum the driver prints after a run: FNV-1a over the bytes of the region, and a
/// hash of each byte outside it, but for the function's own frame, that is not what the
/// run found there.
fn memory_checksum(
    fixture: &Fixture,
    candidate: &Candidate,
    trial: u64,
    arguments: &[u64],
    outcome: &Outcome,
) -> u64 {
    let start = region_start(candidate.ir.isa);
    let region = start..start + REGION_SIZE;
    let memory = match outcome {
        Outcome::Return { memory, .. } | Outcome::Trap { memory, .. } => memory,
        Outcome::Unknown(_) => return 0,
    };
    let sum = region
        .clone()
        .fold(0xcbf2_9ce4_8422_2325, |sum: u64, addr| {
            let byte = memory
                .get(&addr)
                .copied()
                .unwrap_or(eval::hash(trial, addr) as u8);
            (sum ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3)
        });
    let bytes = |words: Vec<(u64, u64)>| -> BTreeMap<u64, u8> {
        words
            .into_iter()
            .flat_map(|(addr, value)| (addr..).zip(value.to_le_bytes()))
            .collect()
    };
    let mut words = fixture.initial_memory.clone();
    words.extend(table_words(&candidate.ir));
    let initial = bytes(words);
    // The callee's own objects, which the printed code keeps where the compiler puts them.
    let objects = bytes(
        candidate
            .marshalling
            .as_ref()
            .map_or_else(Vec::new, |call| {
                aggregate_state(candidate.ir.isa, call, arguments, trial).1
            }),
    );
    memory
        .iter()
        .filter(|(addr, _)| !region.contains(addr) && !objects.contains_key(addr))
        .filter(|(addr, _)| !in_own_frame(&candidate.ir, **addr))
        .filter(|(addr, byte)| {
            let before = initial.get(addr).copied();
            **byte != before.unwrap_or(eval::hash(trial, **addr) as u8)
        })
        .fold(sum, |sum, (addr, byte)| {
            sum.wrapping_add(eval::hash(u64::from(*byte), *addr))
        })
}

pub fn request_run(index: usize, seed: u64, arguments: &[u64]) -> String {
    let mut line = format!("r {index} {} {seed:x}", arguments.len());
    for value in arguments {
        write!(line, " {value:x}").expect("writing to a String");
    }
    line.push('\n');
    line
}

pub fn request(mode: char, index: usize, arguments: &[u64]) -> String {
    let mut line = format!("{mode} {index} {}", arguments.len());
    for value in arguments {
        write!(line, " {value:x}").expect("writing to a String");
    }
    line.push('\n');
    line
}

/// The functions that compile, and those the compiler rejects with their
/// first error: checking the syntax, dropping the rejected functions, and
/// checking again until the rest pass.
pub fn compiles(
    candidates: &[&Candidate],
    initial_memory: &[&[(u64, u64)]],
    source: &Path,
    mode: Mode,
) -> (Vec<usize>, BTreeMap<usize, String>) {
    let mut alive: Vec<usize> = (0..candidates.len()).collect();
    let mut failures = BTreeMap::new();
    for _ in 0..COMPILE_ROUNDS {
        let text = program(candidates, initial_memory, &alive, mode);
        std::fs::write(source, &text.text).unwrap_or_else(|error| panic!("{error}"));
        let checked = Command::new(compiler())
            .args(FLAGS)
            .args(target_flags(
                candidates
                    .first()
                    .map_or(Isa::Unsupported, |candidate| candidate.ir.isa),
            ))
            .args(["-fsyntax-only", "-ferror-limit=0"])
            .arg(source)
            .output()
            .unwrap_or_else(|error| panic!("{}: {error}", compiler().display()));
        if checked.status.success() {
            return (alive, failures);
        }
        assert!(
            checked.status.code().is_some(),
            "compiler was killed: {}",
            checked.status
        );
        let errors = String::from_utf8_lossy(&checked.stderr);
        let prefix = format!("{}:", source.display());
        let mut rejected = false;
        for line in errors.lines() {
            let Some(rest) = line.strip_prefix(&prefix) else {
                continue;
            };
            let mut parts = rest.splitn(3, ':');
            let (Some(number), Some(_), Some(message)) = (parts.next(), parts.next(), parts.next())
            else {
                continue;
            };
            let (Ok(number), Some(message)) = (
                number.parse::<usize>(),
                message.trim().strip_prefix("error: "),
            ) else {
                continue;
            };
            if let Some((index, _)) = text
                .ranges
                .iter()
                .find(|(_, range)| range.contains(&number))
            {
                failures.entry(*index).or_insert_with(|| message.to_owned());
                rejected = true;
            }
        }
        let called: Vec<&str> = alive
            .iter()
            .filter(|index| errors.contains(&format!("vlk_f{index}(")))
            .map(|index| candidates[*index].label.as_str())
            .collect();
        assert!(
            rejected,
            "{} rejects the test's own code in {}, which calls {called:?}:\n{errors}",
            compiler().display(),
            source.display()
        );
        alive.retain(|index| !failures.contains_key(index));
    }
    panic!(
        "{} still rejects {} after {COMPILE_ROUNDS} rounds",
        compiler().display(),
        source.display()
    );
}

pub fn build(source: &Program, scratch: &Path, level: &str, compiler_args: &[&str]) -> PathBuf {
    let path = scratch.join(format!("check{level}.c"));
    let output = scratch.join(format!("check{level}"));
    std::fs::write(&path, &source.text).unwrap_or_else(|error| panic!("{error}"));
    let compiled = Command::new(compiler())
        .arg(level)
        .args(FLAGS)
        .arg("-o")
        .arg(&output)
        .arg(&path)
        .arg("-lm")
        .args(compiler_args)
        .output()
        .unwrap_or_else(|error| panic!("{}: {error}", compiler().display()));
    assert!(
        compiled.status.success(),
        "{} {level} fails on {}:\n{}",
        compiler().display(),
        path.display(),
        String::from_utf8_lossy(&compiled.stderr)
    );
    output
}

pub struct Program {
    pub text: String,
    pub ranges: Vec<(usize, std::ops::RangeInclusive<usize>)>,
}

pub fn fresh_name(reserved: &mut BTreeSet<String>, preferred: &str) -> String {
    let mut name = preferred.to_owned();
    let mut suffix = 0;
    while !reserved.insert(name.clone()) {
        suffix += 1;
        name = format!("{preferred}_{suffix}");
    }
    name
}

pub fn replace_c_identifier(code: &str, from: &str, to: &str) -> String {
    let mut out = String::new();
    let mut index = 0;
    let mut member = false;
    let mut record_type = false;
    let mut record_tag = false;
    let mut record_braces = 0usize;
    while index < code.len() {
        let rest = &code[index..];
        if (record_type || record_tag) && rest.starts_with("__attribute__(") {
            let mut length = "__attribute__(".len();
            let mut depth = 1usize;
            while length < rest.len() && depth != 0 {
                if rest.as_bytes()[length] == b'(' {
                    depth += 1;
                }
                if rest.as_bytes()[length] == b')' {
                    depth -= 1;
                }
                length += 1;
            }
            out.push_str(&rest[..length]);
            index += length;
            continue;
        }
        let first = rest.chars().next().expect("remaining C");
        let length = if rest.starts_with("/*") {
            rest.find("*/").map_or(rest.len(), |end| end + 2)
        } else if rest.starts_with("//") {
            rest.find('\n').unwrap_or(rest.len())
        } else if matches!(first, '\'' | '"') {
            let mut escaped = false;
            let mut length = rest.len();
            for (at, ch) in rest.char_indices().skip(1) {
                if escaped {
                    escaped = false;
                } else if ch == '\\' {
                    escaped = true;
                } else if ch == first {
                    length = at + ch.len_utf8();
                    break;
                }
            }
            length
        } else if first.is_ascii_alphabetic() || first == '_' {
            rest.find(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_')
                .unwrap_or(rest.len())
        } else if rest.starts_with("->") {
            2
        } else {
            first.len_utf8()
        };
        let token = &rest[..length];
        let identifier = first.is_ascii_alphabetic() || first == '_';
        let replace = token == from && !member && !record_type && record_braces == 0;
        out.push_str(if replace { to } else { token });
        if token == "{" && (record_type || record_tag || record_braces != 0) {
            record_braces += 1;
            record_type = false;
            record_tag = false;
        } else if token == "}" && record_braces != 0 {
            record_braces -= 1;
        } else if identifier {
            record_tag = record_type;
            record_type = matches!(token, "struct" | "union");
            member = false;
        } else if !first.is_whitespace() && !rest.starts_with("/*") && !rest.starts_with("//") {
            member = matches!(token, "." | "->");
            record_tag = false;
        }
        index += length;
    }
    out
}

pub fn bound_candidate(
    candidate: &Candidate,
    index: usize,
    reserved: &mut BTreeSet<String>,
) -> (String, Vec<(String, SegmentBase)>) {
    let mut code = bound_globals(&renamed(&candidate.code, index), &candidate.globals, index);
    if vlk::arch::pointer_bytes(candidate.ir.isa) == 4 {
        code = narrow_member_pointers(&code);
    }
    // Each candidate defines the tables it reads; two may define the same one.
    let tables: Vec<String> = code
        .lines()
        .filter_map(|line| line.strip_prefix("static const "))
        .filter_map(|line| line.split_once('[')?.0.rsplit_once(' '))
        .map(|(_, name)| name.to_owned())
        .collect();
    for name in tables {
        code = replace_c_identifier(&code, &name, &format!("{name}_f{index}"));
    }
    let mut seen = BTreeMap::new();
    let mut providers = Vec::new();
    for dependency in &candidate.segment_bases {
        if let Some(previous) = seen.insert(&dependency.provider, dependency.segment) {
            assert_eq!(previous, dependency.segment, "conflicting segment binding");
            continue;
        }
        let kind = match dependency.segment {
            SegmentBase::Fs => "fs",
            SegmentBase::Gs => "gs",
        };
        let name = fresh_name(reserved, &format!("vlk_segment_{index}_{kind}"));
        let provider = &dependency.provider;
        code = format!("#define {provider} {name}\n{code}\n#undef {provider}\n");
        providers.push((name, dependency.segment));
    }
    (calls::bound(candidate, code, index), providers)
}

/// Whether `line` declares the global `name`.
pub fn declares(line: &str, name: &str) -> bool {
    line.starts_with("extern ") && replace_c_identifier(line, name, "") != line
}

/// `code` with each of `globals` read at its address. Its declaration stays under a name
/// of its own, which has its type; `scope` tells apart those of one program.
pub fn bound_globals(code: &str, globals: &[Global], scope: usize) -> String {
    let mut code = code.to_owned();
    for Global { name, address } in globals {
        let ty = format!("vlk_type_{scope}_{name}");
        let value = format!("(*(__typeof__({ty}) *)(uintptr_t)0x{address:x}ULL)");
        code = code
            .split_inclusive('\n')
            .map(|line| {
                let written = if declares(line, name) { &ty } else { &value };
                replace_c_identifier(line, name, written)
            })
            .collect();
    }
    code
}

/// `code` with each of `globals` the first bytes `image` has at its address.
pub fn defined_globals(code: &str, globals: &[Global], image: &Image) -> String {
    let mut output = String::new();
    let mut declared = BTreeSet::new();
    for line in code.lines() {
        let global = globals.iter().find(|global| declares(line, &global.name));
        if global.is_some_and(|global| !declared.insert(&global.name)) {
            continue;
        }
        writeln!(output, "{line}").expect("writing to a String");
        let Some(Global { name, address }) = global else {
            continue;
        };
        let index = declared.len();
        let bytes: Vec<String> = (0..256)
            .map_while(|offset| image.read_vaddr(address.checked_add(offset)?, 1))
            .map(|byte| byte[0].to_string())
            .collect();
        assert!(!bytes.is_empty(), "the bytes at {address:x}: {line}");
        writeln!(
            output,
            "_Alignas(16) static uint8_t vlk_object_{index}[] = {{{}}};\n#define {name} (*(__typeof__({name}) *)vlk_object_{index})",
            bytes.join(",")
        )
        .expect("writing to a String");
    }
    output
}

/// The tables the printed code defines, as memory words: the IR reads them from
/// memory, which holds what the image does there.
pub fn table_words(ir: &FunctionIr) -> Vec<(u64, u64)> {
    let mut words = Vec::new();
    for table in &ir.code.constant_tables {
        let width = usize::from(table.width);
        let bytes: Vec<u8> = table
            .values
            .iter()
            .flat_map(|value| {
                if ir.big_endian {
                    value.to_be_bytes()[8 - width..].to_vec()
                } else {
                    value.to_le_bytes()[..width].to_vec()
                }
            })
            .collect();
        for (index, chunk) in bytes.chunks(8).enumerate() {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            let value = if ir.big_endian {
                u64::from_be_bytes(word)
            } else {
                u64::from_le_bytes(word)
            };
            words.push((table.address + index as u64 * 8, value));
        }
    }
    words
}

pub fn write_memory_words(text: &mut String, words: &[(u64, u64)]) {
    for (addr, value) in words {
        writeln!(text, "        for (unsigned byte = 0; byte < 8; byte++) ((volatile uint8_t *)(uintptr_t)0x{addr:x}ULL)[byte] = (uint8_t)(0x{value:x}ULL >> (8 * byte));")
            .expect("writing to a String");
    }
}

pub fn segment_support(
    candidates: &[&Candidate],
    initial_memory: &[&[(u64, u64)]],
    alive: &[usize],
    providers: &[(String, SegmentBase)],
    reserved: &mut BTreeSet<String>,
) -> (String, String, String) {
    let prepare = fresh_name(reserved, "vlk_prepare");
    let overlay = fresh_name(reserved, "vlk_fixture_overlay");
    let active = fresh_name(reserved, "vlk_active_candidate");
    let values = [
        fresh_name(reserved, "vlk_fs_value"),
        fresh_name(reserved, "vlk_gs_value"),
    ];
    let valid = [
        fresh_name(reserved, "vlk_fs_valid"),
        fresh_name(reserved, "vlk_gs_valid"),
    ];
    let mut text = format!(
        "static uint64_t {}, {};\nstatic bool {}, {};\nstatic volatile sig_atomic_t {active} = -1;\n",
        values[0], values[1], valid[0], valid[1]
    );
    writeln!(
        text,
        "static void {overlay}(uintptr_t start, uint64_t size) {{\n    switch ({active}) {{"
    )
    .expect("writing to a String");
    for &index in alive {
        if initial_memory[index].is_empty() {
            continue;
        }
        writeln!(text, "    case {index}:").expect("writing to a String");
        for (addr, value) in initial_memory[index] {
            writeln!(text, "        for (unsigned byte = 0; byte < 8; byte++) {{\n            uintptr_t addr = (uintptr_t)0x{addr:x}ULL + byte;\n            if (addr >= start && addr - start < size) *(volatile uint8_t *)addr = (uint8_t)(0x{value:x}ULL >> (8 * byte));\n        }}").expect("writing to a String");
        }
        text.push_str("        break;\n");
    }
    text.push_str("    }\n}\n");
    for (provider, segment) in providers {
        let slot = match segment {
            SegmentBase::Fs => 0,
            SegmentBase::Gs => 1,
        };
        writeln!(
            text,
            "uint64_t {provider}(void) {{ if (!{}) __builtin_trap(); return {}; }}",
            valid[slot], values[slot]
        )
        .expect("writing to a String");
    }
    writeln!(text, "static void {prepare}(int k, uint64_t trial) {{\n    {active} = k;\n    {} = false; {} = false;\n    {overlay}(REGION_START, REGION_BYTES);\n    switch (k) {{", valid[0], valid[1]).expect("writing to a String");
    for &index in alive {
        let candidate = candidates[index];
        if candidate.states.is_empty() {
            continue;
        }
        writeln!(text, "    case {index}:").expect("writing to a String");
        text.push_str("        switch (trial) {\n");
        for trial in 0..trials::TRIALS {
            let state = segment_state(candidate, trial)
                .expect("configured segment state")
                .expect("a trial state");
            writeln!(text, "        case {trial}:").expect("writing to a String");
            write_memory_words(&mut text, &state.memory);
            for (slot, segment) in [SegmentBase::Fs, SegmentBase::Gs].into_iter().enumerate() {
                if let Some(base) = state.base(segment) {
                    writeln!(
                        text,
                        "            {} = 0x{base:x}ULL; {} = true;",
                        values[slot], valid[slot]
                    )
                    .expect("writing to a String");
                }
            }
            text.push_str("            break;\n");
        }
        text.push_str("        default: __builtin_trap();\n        }\n");
        text.push_str("        break;\n");
    }
    text.push_str("    }\n}\n");
    (text, prepare, overlay)
}

pub fn aggregate_call(
    text: &mut String,
    candidate: &Candidate,
    index: usize,
    call: &AggregateCall,
) {
    let abi = call.signature.abi.as_ref().expect("a supported ABI");
    writeln!(text, "    case {index}: {{").expect("formatting into a String cannot fail");
    let mut cursor = 0;
    let mut arguments = Vec::new();
    for (position, ((_, ty), value)) in call.signature.params.iter().zip(&abi.arguments).enumerate()
    {
        let ty = scoped_type(&ty.to_string(), &candidate.code, index);
        let local = format!("vlk_arg{position}");
        writeln!(text, "        {ty} {local};").expect("formatting into a String cannot fail");
        writeln!(
            text,
            "        _Static_assert(sizeof({local}) == {}, \"argument size\");",
            value.size
        )
        .expect("formatting into a String cannot fail");
        writeln!(
            text,
            "        _Static_assert(_Alignof({ty}) == {}, \"argument alignment\");",
            value.alignment
        )
        .expect("formatting into a String cannot fail");
        writeln!(text, "        for (unsigned byte = 0; byte < {}; byte++) ((unsigned char *)&{local})[byte] = (unsigned char)(a[{cursor} + byte / 8] >> (8 * (byte % 8)));", value.size).expect("formatting into a String cannot fail");
        cursor += value.size.div_ceil(8) as usize;
        arguments.push(local);
    }
    let result = abi.result.as_ref().expect("an observed result");
    let ty = scoped_type(&call.signature.ret.to_string(), &candidate.code, index);
    writeln!(
        text,
        "        {ty} vlk_result = vlk_f{index}({});",
        arguments.join(", ")
    )
    .expect("formatting into a String cannot fail");
    writeln!(
        text,
        "        _Static_assert(sizeof(vlk_result) == {}, \"result size\");",
        result.size
    )
    .expect("formatting into a String cannot fail");
    writeln!(
        text,
        "        _Static_assert(_Alignof({ty}) == {}, \"result alignment\");",
        result.alignment
    )
    .expect("formatting into a String cannot fail");
    text.push_str("        uint64_t vlk_joined = 0;\n");
    for ObjectSlice {
        offset,
        bytes,
        mask,
    } in &call.results
    {
        writeln!(
            text,
            "        {{\n            uint64_t vlk_word = 0;\n            for (unsigned byte = 0; byte < {bytes}; byte++) vlk_word |= (uint64_t)((const unsigned char *)&vlk_result)[{offset} + byte] << (8 * byte);\n            vlk_joined = vlk_joined * 0x{RESULT_FACTOR:x}ULL + (vlk_word & 0x{mask:x}ULL);\n        }}"
        )
        .expect("formatting into a String cannot fail");
    }
    text.push_str("        return vlk_joined;\n    }\n");
}

pub fn program(
    candidates: &[&Candidate],
    initial_memory: &[&[(u64, u64)]],
    alive: &[usize],
    mode: Mode,
) -> Program {
    assert_eq!(candidates.len(), initial_memory.len());
    let isa = candidates
        .first()
        .map_or(Isa::Unsupported, |candidate| candidate.ir.isa);
    let region = region_start(isa);
    let frame = frame_base(isa);
    let mut text = format!("{HEADER}{}", calls::support(isa));
    let entry_reads: BTreeSet<(&str, EntryState)> = alive
        .iter()
        .flat_map(|&index| &candidates[index].entry_reads)
        .map(|read| (read.provider.as_str(), read.state))
        .collect();
    for (provider, state) in entry_reads {
        match state {
            EntryState::StackPointer => {
                writeln!(
                    text,
                    "uint64_t {provider}(void) {{ return 0x{frame:x}ULL; }}"
                )
            }
            EntryState::ReturnSlot => writeln!(
                text,
                "uint64_t *{provider}(void) {{ return (uint64_t *)(uintptr_t)0x{frame:x}ULL; }}"
            ),
            EntryState::Stack(offset) => writeln!(
                text,
                "uint8_t *{provider} = (uint8_t *)(uintptr_t)0x{:x}ULL;",
                frame.wrapping_add_signed(offset)
            ),
        }
        .expect("writing to a String");
    }
    if mode == Mode::Memory {
        writeln!(
            text,
            "#define REGION_START 0x{region:x}ULL\n#define REGION_BYTES 0x{REGION_SIZE:x}ULL\n\
             #define FRAME_START 0x{frame:x}ULL"
        )
        .expect("writing to a String");
        let spills: Vec<String> = candidates
            .iter()
            .map(|candidate| {
                let (from, to) =
                    vlk_analysis::passes::memory::spill_range(&candidate.ir).unwrap_or_default();
                format!("{{{from}, {to}}}")
            })
            .collect();
        writeln!(
            text,
            "static const int64_t vlk_spills[][2] = {{{}}};",
            spills.join(", ")
        )
        .expect("writing to a String");
    }
    let mut ranges = Vec::new();
    let mut reserved: BTreeSet<String> = candidates
        .iter()
        .map(|candidate| candidate.code.as_str())
        .chain([HEADER, DRIVER, MEMORY_DRIVER])
        .flat_map(|code| code.split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_'))
        .filter(|word| !word.is_empty())
        .map(str::to_owned)
        .collect();
    reserved.extend((0..candidates.len()).map(|index| format!("vlk_f{index}")));
    let mut providers = Vec::new();
    let mut line = text.lines().count() + 1;
    for &index in alive {
        let (code, bindings) = bound_candidate(candidates[index], index, &mut reserved);
        providers.extend(bindings);
        let lines = code.lines().count();
        ranges.push((index, line..=line + lines - 1));
        line += lines;
        text.push_str(&code);
    }
    // The functions whose address the printed ones take, defined so the
    // program links.
    let declared: BTreeMap<&str, (usize, FunctionAddressDeclaration<'_>)> = alive
        .iter()
        .flat_map(|&index| {
            function_address_declarations(&candidates[index].code)
                .into_iter()
                .map(move |declaration| (declaration.name, (index, declaration)))
        })
        .collect();
    for (index, declaration) in declared.values() {
        let body = if declaration.returns_void {
            ""
        } else {
            " __builtin_trap(); "
        };
        let signature = scoped_type(declaration.signature, &candidates[*index].code, *index);
        writeln!(text, "{signature} {{{body}}}").expect("writing to a String");
    }
    text.push_str("static uint64_t vlk_call(int k, const uint64_t *a) {\n    switch (k) {\n");
    for &index in alive {
        let candidate = candidates[index];
        if let Some(call) = &candidate.marshalling {
            aggregate_call(&mut text, candidate, index, call);
            continue;
        }
        // The memory pass passes pointers, converted to their types.
        let arguments: Vec<String> = candidate
            .params
            .iter()
            .enumerate()
            .map(|(position, ty)| match mode {
                _ if ty == "float" => format!("vlk_to_float(a[{position}])"),
                _ if ty == "double" => format!("vlk_to_double(a[{position}])"),
                Mode::Registers => format!("a[{position}]"),
                Mode::Memory if ty.trim_end().ends_with('*') => {
                    format!("(void *)(uintptr_t)a[{position}]")
                }
                Mode::Memory => format!("({ty})a[{position}]"),
            })
            .collect();
        let mut call = format!("vlk_f{index}({})", arguments.join(", "));
        if returns_several(&candidate.code) {
            // The interpreter's value of several results is the first;
            // the candidates for the others return each alone.
            write!(call, ".r{}", candidate.member).expect("writing to a String");
        }
        if candidate.void {
            writeln!(text, "    case {index}: {call}; return 0;")
        } else {
            let convert = match candidate.ir.declaration.ret_type.precision() {
                Some(Precision::Single) => "vlk_float_bits",
                Some(Precision::Double) => "vlk_double_bits",
                None => "(uint64_t)",
            };
            writeln!(text, "    case {index}: return {convert}({call});")
        }
        .expect("writing to a String");
    }
    text.push_str("    }\n    return 0;\n}\n");
    text.push_str(
        "static void vlk_canonical(int k, const uint64_t *a, uint64_t *c) {\n    switch (k) {\n",
    );
    for &index in alive {
        write!(text, "    case {index}:").expect("writing to a String");
        if candidates[index].marshalling.is_some() {
            for position in 0..candidates[index].params.len() {
                write!(text, " c[{position}] = a[{position}];")
                    .expect("formatting into a String cannot fail");
            }
            text.push_str(" break;\n");
            continue;
        }
        for (position, ty) in candidates[index].params.iter().enumerate() {
            let value = match ty.as_str() {
                "float" => format!("(uint32_t)a[{position}]"),
                "double" => format!("a[{position}]"),
                _ => format!("(uint64_t)(int64_t)({ty})a[{position}]"),
            };
            write!(text, " c[{position}] = {value};").expect("writing to a String");
        }
        text.push_str(" break;\n");
    }
    text.push_str("    }\n}\n");
    if mode == Mode::Memory {
        let (support, prepare, overlay) =
            segment_support(candidates, initial_memory, alive, &providers, &mut reserved);
        text.push_str(&support);
        text.push_str(
            &MEMORY_DRIVER
                .replace(
                    "vlk_prepare(k, vlk_seed)",
                    &format!("{prepare}(k, vlk_seed)"),
                )
                .replace(
                    "vlk_fixture_overlay(page, vlk_page_size)",
                    &format!("{overlay}(page, vlk_page_size)"),
                ),
        );
    } else {
        assert!(
            providers.is_empty(),
            "register comparisons need explicit segment state"
        );
        text.push_str(DRIVER);
    }
    Program { text, ranges }
}

pub fn machine_register(name: &str) -> bool {
    matches!(
        name,
        "g" | "rax" | "rbx" | "rcx" | "rdx" | "rsi" | "rdi" | "rbp"
    ) || name
        .strip_prefix(['r', 'x', 'w'])
        .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
}

pub fn declared_functions(code: &str) -> Vec<&str> {
    function_address_declarations(code)
        .into_iter()
        .map(|declaration| declaration.name)
        .collect()
}

pub struct FunctionAddressDeclaration<'a> {
    pub name: &'a str,
    pub signature: &'a str,
    pub returns_void: bool,
}

pub fn function_address_declarations(code: &str) -> Vec<FunctionAddressDeclaration<'_>> {
    let mut reserved: BTreeSet<String> = code
        .split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_')
        .map(str::to_owned)
        .collect();
    let marker = format!(" {} ", fresh_name(&mut reserved, "vlk_function_address"));
    let mut declarations = Vec::new();
    for line in code.lines() {
        if line.starts_with(char::is_whitespace) {
            continue;
        }
        let Some((declaration, _)) = line
            .strip_suffix(");")
            .and_then(|declaration| after_attribute(declaration).split_once('('))
        else {
            continue;
        };
        let Some((ty, name)) = declaration.rsplit_once(' ') else {
            continue;
        };
        if ty.trim().is_empty()
            || !ty.chars().all(|ch| {
                ch.is_ascii_alphanumeric() || ch.is_ascii_whitespace() || matches!(ch, '_' | '*')
            })
        {
            continue;
        }
        let returns_void = ty.trim() == "void" && !name.starts_with('*');
        let name = name.trim_start_matches('*');
        if name.is_empty() {
            continue;
        }
        let body = code
            .lines()
            .filter(|other| *other != line)
            .collect::<Vec<_>>()
            .join("\n");
        let body = replace_c_identifier(&body, name, &marker);
        let mut taken = false;
        for (at, _) in body.match_indices(&marker) {
            if !body[at + marker.len()..].trim_start().starts_with('(') {
                taken = true;
                break;
            }
        }
        if taken {
            declarations.push(FunctionAddressDeclaration {
                name,
                signature: line.strip_suffix(';').expect("a function declaration"),
                returns_void,
            });
        }
    }
    declarations
}

/// Structure and union definitions whose tags need a distinct name per function.
pub fn defined_types(code: &str) -> Vec<String> {
    code.lines()
        .filter_map(|line| {
            let (declaration, _) = line.split_once(" {")?;
            let name = declaration
                .strip_prefix("struct ")
                .or_else(|| declaration.strip_prefix("union "))?;
            (!name.is_empty()
                && name
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_'))
            .then(|| declaration.to_owned())
        })
        .collect()
}

pub fn scoped_type(ty: &str, source: &str, index: usize) -> String {
    let mut code = ty.to_owned();
    for from in defined_types(source) {
        let mut out = String::new();
        let mut rest = code.as_str();
        while let Some(at) = rest.find(&from) {
            let after = &rest[at + from.len()..];
            out.push_str(&rest[..at]);
            out.push_str(&from);
            if !after.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_') {
                write!(out, "_k{index}").expect("writing to a String");
            }
            rest = after;
        }
        out.push_str(rest);
        code = out;
    }
    code
}

/// What follows the attribute that names a convention at the start of a declaration.
pub fn after_attribute(line: &str) -> &str {
    line.strip_prefix("__attribute__((")
        .and_then(|rest| rest.split_once(")) "))
        .map_or(line, |(_, declaration)| declaration)
}

pub fn renamed(code: &str, index: usize) -> String {
    let code = scoped_type(code, code, index);
    let mut out = String::new();
    let mut done = false;
    for line in code.lines() {
        if !done
            && !line.starts_with([' ', '/'])
            && !line.starts_with("static inline ")
            && line.trim_end().ends_with('{')
            && let declaration = after_attribute(line)
            && let Some(open) = declaration.find('(')
        {
            let open = line.len() - declaration.len() + open;
            let start = line[..open]
                .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .map_or(0, |at| at + 1);
            out.push_str(&line[..start]);
            write!(out, "vlk_f{index}").expect("writing to a String");
            out.push_str(&line[open..]);
            done = true;
        } else {
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

pub fn timed_out(output: &str) -> bool {
    output.lines().any(|line| line == "timeout")
}

/// The program's output for `input`, retrying one timed-out run.
pub fn run(program: &Path, input: &str) -> String {
    let output = run_once(program, input);
    if timed_out(&output) {
        return run_once(program, input);
    }
    output
}

/// Linux places libraries and the stack at random addresses, where the
/// programs then cannot map the pages a run reaches, so they run without that
/// randomization when the system allows it. The allocator of macOS may keep its small
/// blocks from 0x600000000000 on, where the arguments of a run add up to: it does without them.
pub fn program_command(program: &Path) -> Command {
    static FIXED_LAYOUT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let fixed = *FIXED_LAYOUT.get_or_init(|| {
        cfg!(target_os = "linux")
            && Command::new("setarch")
                .args(["-R", "true"])
                .status()
                .is_ok_and(|status| status.success())
    });
    if fixed {
        let mut command = Command::new("setarch");
        command.arg("-R").arg(program);
        command
    } else {
        let mut command = Command::new(program);
        if cfg!(target_os = "macos") {
            command.env("MallocNanoZone", "0");
        }
        command
    }
}

/// The time a program is given for one answer, beyond the fifth of a second
/// of processor time after which it ends a run itself.
const ANSWER_LIMIT: std::time::Duration = std::time::Duration::from_secs(10);

/// The program's output for `input`, a line for each of its lines. A program
/// that dies or stops answering tells which function it was in: the requests
/// for that function answer how it ended, and the program starts again after
/// them.
pub fn run_once(program: &Path, input: &str) -> String {
    let function = |request: &str| request.split_whitespace().nth(1).map(str::to_owned);
    let mut requests: Vec<&str> = input.lines().collect();
    let mut output = String::new();
    loop {
        let (answers, end) = answers(program, &requests);
        for answer in &answers {
            output.push_str(answer);
            output.push('\n');
        }
        let Some(end) = end else {
            return output;
        };
        let rest = requests.split_off(answers.len().min(requests.len()));
        let Some(stuck) = rest.first().map(|request| function(request)) else {
            panic!("{}: {end} after its last answer", program.display());
        };
        let unanswered = rest
            .iter()
            .take_while(|request| function(request) == stuck)
            .count();
        output.push_str(&format!("{end}\n").repeat(unanswered));
        requests = rest[unanswered..].to_vec();
        if requests.is_empty() {
            return output;
        }
    }
}

/// What the program answers to `requests`, and how it ended unless it ended
/// by itself.
fn answers(program: &Path, requests: &[&str]) -> (Vec<String>, Option<String>) {
    let mut child = program_command(program)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| panic!("{}: {error}", program.display()));
    let mut stdin = child.stdin.take().expect("a pipe");
    let mut input = requests.join("\n");
    input.push('\n');
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()).ok());
    let stdout = std::io::BufReader::new(child.stdout.take().expect("a pipe"));
    let (sender, lines) = std::sync::mpsc::channel();
    let reader = std::thread::spawn(move || {
        for line in stdout.split(b'\n').map_while(Result::ok) {
            if sender
                .send(String::from_utf8_lossy(&line).into_owned())
                .is_err()
            {
                break;
            }
        }
    });
    let mut answers = Vec::new();
    let silent = loop {
        match lines.recv_timeout(ANSWER_LIMIT) {
            Ok(line) => answers.push(line),
            Err(error) => break error == std::sync::mpsc::RecvTimeoutError::Timeout,
        }
    };
    if silent {
        child.kill().ok();
    }
    let status = child
        .wait()
        .unwrap_or_else(|error| panic!("{}: {error}", program.display()));
    writer.join().ok();
    reader.join().ok();
    let end = if silent {
        Some(format!("no answer within {} s", ANSWER_LIMIT.as_secs()))
    } else {
        (!status.success()).then(|| format!("a program that ended with {status}"))
    };
    (answers, end)
}

pub fn scratch_dir(pass: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("recompile-{}-{pass}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap_or_else(|error| panic!("{}: {error}", dir.display()));
    dir
}

pub fn physical_stack_signature(ir: &FunctionIr) -> Option<DeclaredSignature> {
    let profile = match (ir.isa, ir.declaration.convention) {
        (Isa::AArch64, Convention::Aapcs64) => Convention::Aapcs64,
        (Isa::X86_64, Convention::SysV) => Convention::SysV,
        (
            Isa::I386,
            Convention::Cdecl | Convention::Stdcall | Convention::Fastcall | Convention::Thiscall,
        ) => Convention::SysV,
        (Isa::X86_64, Convention::Win64) => Convention::Win64,
        _ => return None,
    };
    let bytes = vlk::arch::pointer_bytes(ir.isa);
    let scalar_integer = |ty: &CType| {
        if ir.isa == Isa::I386 {
            ty.integer().is_some_and(|(bits, _)| bits == 32)
        } else {
            matches!(ty, CType::Int { bytes: width, .. } if *width == bytes)
        }
    };
    if (ir.isa != Isa::I386 && ir.declaration.signature.is_some())
        || ir.declaration.variadic
        || ir.declaration.stack_params.is_empty()
        || ir.declaration.params.len() + ir.declaration.stack_params.len() > 16
        || !scalar_integer(&ir.declaration.ret_type)
        || !ir
            .declaration
            .params
            .iter()
            .all(|param| scalar_integer(&param.ty))
    {
        return None;
    }
    let registers = ir.declaration.convention.arguments();
    if !ir
        .declaration
        .params
        .iter()
        .enumerate()
        .all(|(position, param)| {
            registers
                .get(position)
                .is_some_and(|index| *index == param.index)
        })
    {
        return None;
    }
    let start = ir.declaration.convention.stack_arguments()?;
    // Each stack argument is a scalar of a slot, or a structure of two
    // slots, in the slots after the one before it.
    let pair = |param: &vlk::types::StackParam| {
        ir.isa != Isa::I386
            && param.size == 2 * u64::from(bytes)
            && matches!(&param.ty, CType::Named(name) if name.starts_with("struct "))
    };
    let mut offset = start;
    for (slot, param) in ir.declaration.stack_params.iter().enumerate() {
        if param.offset != offset
            || param.position != ir.declaration.params.len() + slot
            || !(pair(param) || param.size == u64::from(bytes) && scalar_integer(&param.ty))
        {
            return None;
        }
        offset += param.size as i64;
    }
    let scalar = |location| ValueAbi {
        aggregate: false,
        size: u64::from(bytes),
        alignment: u64::from(bytes),
        defined_bits: vec![(0, u64::from(bytes) * 8)],
        passing: Passing::Direct(vec![AbiPiece {
            low: 0,
            copy: None,
            location,
            object_offset: 0,
            bytes: u64::from(bytes),
            class: if matches!(location, AbiLocation::Register(_)) {
                Some(RegisterClass::Integer)
            } else {
                None
            },
        }]),
    };
    Some(DeclaredSignature {
        params: ir
            .declaration
            .params
            .iter()
            .map(|param| (param.name.clone(), param.ty.clone()))
            .chain(
                ir.declaration
                    .stack_params
                    .iter()
                    .map(|param| (param.name.clone(), param.ty.clone())),
            )
            .collect(),
        ret: ir.declaration.ret_type.clone(),
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: profile,
            arguments: ir
                .declaration
                .params
                .iter()
                .map(|param| AbiLocation::Register(param.index))
                .map(scalar)
                .chain(ir.declaration.stack_params.iter().map(|param| {
                    if pair(param) {
                        ValueAbi {
                            aggregate: true,
                            size: param.size,
                            alignment: u64::from(bytes),
                            defined_bits: vec![(0, param.size * 8)],
                            passing: Passing::Direct(vec![AbiPiece {
                                low: 0,
                                copy: None,
                                location: AbiLocation::Stack(param.offset),
                                object_offset: 0,
                                bytes: param.size,
                                class: None,
                            }]),
                        }
                    } else {
                        scalar(AbiLocation::Stack(param.offset))
                    }
                }))
                .collect(),
            result: Some(scalar(AbiLocation::Register(0))),
        }),
    })
}

pub fn physical_stack_call(ir: &FunctionIr, rows: usize) -> Option<AggregateCall> {
    let signature = physical_stack_signature(ir)?;
    let bytes = vlk::arch::pointer_bytes(ir.isa);
    Some(AggregateCall {
        signature,
        results: vec![ObjectSlice {
            offset: 0,
            bytes,
            mask: if bytes == 4 {
                u64::from(u32::MAX)
            } else {
                u64::MAX
            },
        }],
        upper_bits: vec![0; rows],
    })
}

pub fn incoming_stack_word(isa: Isa, trial: u64, offset: i64) -> u64 {
    let address = eval::entry_stack(isa).wrapping_add_signed(offset);
    u64::from_le_bytes(std::array::from_fn(|byte| {
        eval::hash(trial, address + byte as u64) as u8
    }))
}
