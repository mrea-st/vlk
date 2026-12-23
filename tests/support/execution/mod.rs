//! Compiles printed C and runs it against the IR interpreter.

pub mod cache;
pub mod calls;
pub mod oracle;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde::{Deserialize, Serialize};

use vlk::eval::trials;
use vlk::eval::{self, Outcome};
use vlk::ir::{BinOp, Call, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk::render::{SegmentBase, SegmentBaseRead};
use vlk::service::Binary;
use vlk::target::Isa;
use vlk::types::{
    AbiLocation, AbiPiece, CType, Convention, DeclaredSignature, Passing, Precision, RegisterClass,
    SignatureAbi, ValueAbi,
};

use calls::Called;

use crate::common;

thread_local! {
    pub static COMPILATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub fn compiler() -> PathBuf {
    std::env::var_os("VLK_TEST_CC")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("clang"))
}
pub const FLAGS: [&str; 4] = ["-fwrapv", "-fno-strict-aliasing", "-ffp-contract=off", "-w"];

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
static float vlk_float(uint64_t bits) {
    float value;
    __builtin_memcpy(&value, &bits, sizeof value);
    return value;
}
static double vlk_double(uint64_t bits) {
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
/// prints its result and the calls it makes, a trap, another signal, or a timeout. `r`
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
                printf("trap\n");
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
/// the bytes the interpreter's memory holds for the seed; a run also prints a checksum of
/// the region.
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
            uint64_t sum = 0xcbf29ce484222325ULL;
            for (uint64_t i = 0; i < REGION_BYTES; i++) {
                sum = (sum ^ ((volatile uint8_t *)REGION_START)[i]) * 0x100000001b3ULL;
            }
            printf("v %" PRIx64 " %" PRIx64 "%s\n", r, sum, vlk_notes);
        } else {
            vlk_timer(0);
            if (vlk_unreachable) {
                printf("unreachable\n");
            } else if (sig == SIGILL || sig == SIGTRAP) {
                printf("trap\n");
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
            clobbered: &[],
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
    pub entry_registers: Vec<(u16, u64)>,
    pub initial_memory: Vec<(u64, u64)>,
    pub functions: usize,
    pub excluded: BTreeMap<&'static str, usize>,
    pub candidates: Vec<Candidate>,
}

pub struct Candidate {
    pub label: String,
    pub ir: FunctionIr,
    pub code: String,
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

#[derive(Debug, Clone)]
pub struct AggregateCall {
    pub signature: DeclaredSignature,
    pub result: ObjectSlice,
    pub upper_bits: Vec<u64>,
}

#[derive(Debug, Clone, Copy)]
pub struct ObjectSlice {
    pub offset: u64,
    pub bytes: u8,
    pub mask: u64,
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

/// The function as the comparison of `mode` runs it, once for each value it
/// returns, or why the comparison leaves it out.
pub fn function_candidates(
    binary: &mut Binary,
    fixture: &Path,
    function: &vlk::loader::Function,
    mode: Mode,
) -> Result<Vec<Candidate>, &'static str> {
    // The comparison with the lifted code runs the calls of the others.
    if calls(binary.program(), function)
        && vlk::arch::pointer_bytes(binary.image().isa) == 8
        && binary.image().byte_order() == Some(object::Endianness::Little)
    {
        return Err("calls");
    }
    let analysis = binary
        .analysis(function.addr, None)
        .map_err(|_| "does not lift")?;
    qualifies(&analysis.ir, analysis.references.is_empty(), mode)?;
    let ir = analysis.ir.clone();
    let rendered = binary
        .decompile_with_dependencies(function.addr, None)
        .unwrap_or_else(|error| panic!("{error}"));
    if mode == Mode::Registers && !rendered.segment_bases.is_empty() {
        return Err("requires segment state");
    }
    let code = rendered.code;
    let callees = calls::callees(binary, &ir, &code)?;
    // Register inputs outside the signature have no defined C value.
    // Inspect the IR so the exclusion does not depend on local names.
    let foreign = |index: u16| {
        index < vlk::ir::TEMP_BASE
            && index != vlk::arch::stack_pointer(ir.isa)
            && !ir.params.iter().any(|param| param.index == index)
            && machine_register(&vlk::ir::reg_name(ir.isa, index, 64))
    };
    if ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        match &stmt.kind {
            StmtKind::Ret { .. } if ir.ret_type == CType::Void => false,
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
    }) {
        return Err("reads a register that is not a parameter");
    }
    let image = binary.image();
    let mut inputs: Vec<Vec<u64>> = (0..trials::TRIALS)
        .map(|trial| {
            let registers = trials::registers(image, trial);
            ir.params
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
                            ir.convention,
                            register,
                            &registers,
                            trial,
                            ir.big_endian,
                        );
                    }
                    registers
                        .iter()
                        .find(|(register, _)| *register == param.index)
                        .map_or_else(|| eval::hash(trial, u64::from(param.index)), |r| r.1)
                })
                .collect()
        })
        .collect();
    let marshalling = physical_stack_call(&ir, inputs.len());
    if marshalling.is_some() {
        for (trial, input) in inputs.iter_mut().enumerate() {
            let bytes = vlk::arch::pointer_bytes(ir.isa);
            input.extend(ir.stack_params.iter().flat_map(|param| {
                (0..param.size.div_ceil(u64::from(bytes))).map(move |word| {
                    incoming_stack_word(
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
        ir.params.iter().map(|param| param.ty.to_string()).collect()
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
        void: ir.ret_type == CType::Void,
        member: 0,
        states: if rendered.segment_bases.is_empty() {
            Vec::new()
        } else {
            segment_states()
        },
        segment_bases: rendered.segment_bases,
        ir,
        code,
        inputs,
        callees,
    }];
    // Each further value a structure of results holds compares as
    // the value the function returns.
    let first = &candidates[0];
    let mut further = Vec::new();
    for member in 1..returned_members(&first.code) {
        let mut ir = first.ir.clone();
        let mut held = true;
        for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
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
    let size = function.size.unwrap_or(vlk::analysis::UNKNOWN_SIZE);
    let Ok(blocks) = vlk::lift::lift(program, function.addr, size, &Default::default()) else {
        return false;
    };
    blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| match &stmt.kind {
            StmtKind::Call(Call { target, .. }) => !target.is_some_and(|target| {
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

pub fn returned_members(code: &str) -> usize {
    code.lines()
        .filter(|line| line.ends_with(") {"))
        .find_map(|line| line.strip_prefix("struct vlk_results"))
        .and_then(|rest| rest.split(' ').next())
        .and_then(|count| count.parse().ok())
        .unwrap_or(0)
}

pub fn qualifies(ir: &FunctionIr, no_references: bool, mode: Mode) -> Result<(), &'static str> {
    let memory = mode == Mode::Memory;
    let value = |ty: &CType| {
        integer(ty)
            || matches!(ty.to_string().as_str(), "float" | "double")
            || (memory && ty.is_pointer())
    };
    if let Some(ret) = std::iter::once(&ir.ret_type)
        .chain(ir.declared_signature.iter().map(|signature| &signature.ret))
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
    if ir.variadic || (!ir.stack_params.is_empty() && physical_stack_signature(ir).is_none()) {
        return Err("takes arguments on the stack");
    }
    if !ir
        .params
        .iter()
        .map(|param| &param.ty)
        .chain(
            ir.declared_signature
                .iter()
                .flat_map(|signature| signature.params.iter().map(|(_, ty)| ty)),
        )
        .all(value)
    {
        return Err("takes an argument that is neither an integer nor a float");
    }
    if ir.params.len() > 16 {
        return Err("takes more than 16 arguments");
    }
    if !no_references {
        return Err("refers to data");
    }
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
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
            | StmtKind::Trap
            | StmtKind::ExceptionReturn => {}
        }
        for operand in stmt.operands() {
            if let Err(reason) = pure(operand, memory) {
                return Err(reason);
            }
        }
    }
    // The other pass takes what this one leaves to memory.
    if memory
        && !ir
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
            Expr::Reg { .. } | Expr::Const(_) => false,
            Expr::Bin { lhs, rhs, .. } => loads(lhs) || loads(rhs),
            Expr::SignExtend { value, .. } => loads(value),
            Expr::Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } => loads(lhs) || loads(rhs) || loads(then) || loads(els),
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
        Expr::Reg { .. } | Expr::Const(_) => Ok(()),
        Expr::Load { addr, .. } if memory => pure(addr, memory),
        Expr::Load { .. } => Err("accesses memory"),
        Expr::Bin { lhs, rhs, .. } => pure(lhs, memory).and(pure(rhs, memory)),
        Expr::SignExtend { value, .. } => pure(value, memory),
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => pure(lhs, memory)
            .and(pure(rhs, memory))
            .and(pure(then, memory))
            .and(pure(els, memory)),
        Expr::Apply { op, args } => match op {
            Operation::LongDouble(_)
            | Operation::ExtendSignificand(_)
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

#[derive(Clone, PartialEq)]
pub enum ExecutionOutcome {
    /// The result, the region's checksum after the run in the memory pass,
    /// and the calls.
    Value(u64, Option<u64>, Vec<Called>),
    Other(String),
}

#[derive(Debug, PartialEq, Serialize, Deserialize)]
pub enum ExpectedOutcome {
    Return { value: u64 },
    Trap,
}

#[derive(Debug, PartialEq, Serialize, Deserialize)]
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

pub fn check_parallel(fixtures: &[Fixture], scratch: &Path, mode: Mode) -> Vec<Findings> {
    let mut batches = Vec::new();
    for (index, fixture) in fixtures.iter().enumerate() {
        for candidates in fixture.candidates.chunks(32) {
            batches.push((index, candidates));
        }
    }
    let indexed: Vec<_> = batches.iter().enumerate().collect();
    let checked = common::in_parallel(&indexed, |(index, (fixture, candidates))| {
        let directory = scratch.join(index.to_string());
        std::fs::create_dir_all(&directory)
            .unwrap_or_else(|error| panic!("{}: {error}", directory.display()));
        let candidates: Vec<&Candidate> = candidates.iter().collect();
        check_batch(&fixtures[*fixture], &candidates, &directory, mode, &[])
    });
    let mut results: Vec<Findings> = fixtures.iter().map(|_| Findings::default()).collect();
    for ((index, _), batch) in batches.iter().zip(checked) {
        let result = &mut results[*index];
        result.compiled += batch.compiled;
        result.failed += batch.failed;
        result.compared += batch.compared;
        result.runs += batch.runs;
        result.differing += batch.differing;
        for (reason, count) in batch.skipped {
            *result.skipped.entry(reason).or_default() += count;
        }
        result.lines.extend(batch.lines);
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
        } => {
            matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp)
                && matches!(rhs.as_ref(), Expr::Const(_))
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
    let mut arguments = compiler_args.to_vec();
    if let Some(candidate) = candidates.first() {
        arguments.extend(target_flags(candidate.ir.isa));
    }
    if cfg!(target_os = "macos")
        && candidates
            .first()
            .is_some_and(|candidate| vlk::arch::pointer_bytes(candidate.ir.isa) == 4)
    {
        arguments.extend(["-arch", "x86_64", "-Wl,-pagezero_size,0x1000"]);
    }
    let compiler_args = arguments.as_slice();
    let started = std::time::Instant::now();
    let mut result = Findings::default();
    let initial_memory: Vec<Vec<(u64, u64)>> = candidates
        .iter()
        .map(|candidate| {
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
        return result;
    }
    let source = program(
        candidates,
        &initial_memory,
        &(0..candidates.len()).collect::<Vec<_>>(),
        mode,
    );
    let inputs: Vec<_> = candidates
        .iter()
        .map(|candidate| &candidate.inputs)
        .collect();
    let cache = cache::Cache::new(&source.text, &inputs, compiler_args);
    let syntax_started = std::time::Instant::now();
    let (alive, failures) = cache.get_or_compute("syntax", &(), || {
        compiles(candidates, &initial_memory, &scratch.join("check.c"), mode)
    });
    let syntax_seconds = syntax_started.elapsed().as_secs_f64();
    for (index, message) in &failures {
        let candidate = candidates[*index];
        result.failed += 1;
        result
            .lines
            .push(format!("{}: does not compile: {message}", candidate.label));
    }
    result.compiled = alive.len();
    if alive.is_empty() {
        return result;
    }
    let source = program(candidates, &initial_memory, &alive, mode);
    let build_seconds = std::cell::Cell::new(0.0);
    let mut programs = None;
    let mut build_programs = || {
        programs
            .get_or_insert_with(|| {
                let start = std::time::Instant::now();
                let built = LEVELS
                    .iter()
                    .map(|level| build(&source, scratch, level, compiler_args))
                    .collect::<Vec<_>>();
                build_seconds.set(build_seconds.get() + start.elapsed().as_secs_f64());
                built
            })
            .clone()
    };

    let mut requests = String::new();
    for &index in &alive {
        for input in &candidates[index].inputs {
            requests.push_str(&request('c', index, input));
        }
    }
    let canonical_started = std::time::Instant::now();
    let printed = cache.get_or_compute_if(
        "canonical",
        &(&source.text, &requests),
        || run(&build_programs()[0], &requests),
        |output| can_cache_run(output),
    );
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
        // Another function's address differs between the binary and
        // the compiled program.
        if !declared_functions(&candidate.code).is_empty() {
            *result
                .skipped
                .entry("takes a function's address".to_owned())
                .or_default() += arguments.len();
            continue;
        }
        let interpreted = interpretations(fixture, candidate, &arguments, mode);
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
    let expectations: Vec<_> = expected
        .iter()
        .map(|run| match &run.outcome {
            ExpectedOutcome::Return { value } => {
                format!("value {value:x} {:?} {:?}", run.checksum, run.calls)
            }
            ExpectedOutcome::Trap => "trap".to_owned(),
        })
        .collect();
    let printed: Vec<String> = cache.get_or_compute_if(
        "execute",
        &(&source.text, &requests, expectations),
        || {
            build_programs()
                .iter()
                .map(|program| run(program, &requests))
                .collect()
        },
        |outputs: &Vec<String>| outputs.iter().all(|output| can_cache_run(output)),
    );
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
            ExpectedOutcome::Return { value } => {
                describe_value(value & mask(candidate), run.checksum, &run.calls)
            }
            ExpectedOutcome::Trap => "a trap".to_owned(),
        };
        result.lines.push(format!(
            "{}: trial {} ({}): pseudo-C gives {}, IR gives {wanted} ({})",
            candidate.label,
            run.trial,
            shown.join(", "),
            printed.join(", "),
            candidate.ir.ret_type
        ));
    }
    for same in agreeing.into_values() {
        result.compared += 1;
        result.differing += usize::from(!same);
    }
    eprintln!(
        "recompile phase {}: total={:.3} syntax={syntax_seconds:.3} canonical={canonical_seconds:.3} interpret={interpretation_seconds:.3} execute={execution_seconds:.3} build={:.3} compare={:.3}",
        fixture.name.display(),
        started.elapsed().as_secs_f64(),
        build_seconds.get(),
        comparison_started.elapsed().as_secs_f64()
    );
    result
}

pub fn project_result(
    ir: &FunctionIr,
    count: usize,
    selected: usize,
    bytes: u8,
) -> Result<FunctionIr, &'static str> {
    if count == 0 || selected >= count || !(1..=8).contains(&bytes) {
        return Err("invalid result projection");
    }
    let mut used: rustc_hash::FxHashSet<u16> = ir.params.iter().map(|param| param.index).collect();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        used.extend(vlk::ir::visit::statement_reads(stmt));
        used.extend(stmt.call_clobbers());
        match &stmt.kind {
            StmtKind::Assign { dest, .. } => {
                used.insert(dest.index);
            }
            StmtKind::Call(Call { outputs, .. }) => {
                used.extend(outputs.iter().map(|output| output.dest.index));
            }
            StmtKind::Unsupported { .. } => return Err("cannot project an unsupported statement"),
            _ => {}
        }
    }
    let temporaries: Vec<u16> = (0..=u16::MAX)
        .rev()
        .filter(|index| !used.contains(index))
        .take(count)
        .collect();
    if temporaries.len() != count {
        return Err("no registers remain for the result projection");
    }
    let mut projected = ir.clone();
    projected.ret_type = CType::U64;
    projected.declared_signature = None;
    let mut returns = 0;
    for block in &mut projected.blocks {
        let mut statements = Vec::new();
        for stmt in std::mem::take(&mut block.stmts) {
            let StmtKind::Ret { value } = stmt.kind else {
                statements.push(stmt);
                continue;
            };
            let values = match value {
                Expr::Apply {
                    op: Operation::Results,
                    args,
                } => args,
                value if count == 1 => vec![value],
                _ => return Err("return does not hold all result pieces"),
            };
            if values.len() != count {
                return Err("return has a different result piece count");
            }
            // Keep every operand evaluation, including faults in another piece.
            for (index, value) in values.into_iter().enumerate() {
                statements.push(Stmt::assign(
                    vlk::ir::RegRef {
                        index: temporaries[index],
                        width: 64,
                    },
                    value,
                ));
            }
            let value = Expr::reg(temporaries[selected], 64);
            statements.push(Stmt::ret(if bytes == 8 {
                value
            } else {
                Expr::bin(BinOp::And, value, Expr::Const((1u64 << (8 * bytes)) - 1))
            }));
            returns += 1;
        }
        block.stmts = statements;
    }
    if returns == 0 {
        return Err("result projection needs a return");
    }
    Ok(projected)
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

pub fn aggregate_candidates(
    ir: FunctionIr,
    inputs: Vec<Vec<u64>>,
    upper_bits: Vec<u64>,
) -> Vec<Candidate> {
    let signature = ir.declared_signature.as_ref().expect("a logical signature");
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
    let count = match direct {
        Some(pieces) => pieces.len(),
        None => ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| {
                let StmtKind::Ret { value, .. } = &stmt.kind else {
                    return None;
                };
                Some(match value {
                    Expr::Apply {
                        op: Operation::Results,
                        args,
                    } => args.len(),
                    _ => 1,
                })
            })
            .expect("a return"),
    };
    let mut candidates = Vec::new();
    for (selected, slice) in slices.into_iter().enumerate() {
        if slice.mask == 0 {
            continue;
        }
        let mut projected = project_result(
            &ir,
            count,
            if direct.is_some() { selected } else { 0 },
            slice.bytes,
        )
        .expect("all return expressions retained");
        for stmt in projected
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.stmts)
        {
            if let StmtKind::Ret { value, .. } = &mut stmt.kind {
                if direct.is_none() {
                    *value = Expr::Load {
                        addr: Box::new(Expr::Const(AGGREGATE_RESULT + slice.offset)),
                        width: slice.bytes,
                        signed: false,
                    };
                }
                *value = Expr::bin(BinOp::And, value.clone(), Expr::Const(slice.mask));
            }
        }
        candidates.push(Candidate {
            label: format!(
                "{} result {selected}",
                ir.name.as_deref().expect("a named function")
            ),
            ir: projected,
            code: rendered.code.clone(),
            segment_bases: Vec::new(),
            states: Vec::new(),
            marshalling: Some(AggregateCall {
                signature: signature.clone(),
                result: slice,
                upper_bits: upper_bits.clone(),
            }),
            params: vec!["uint64_t".to_owned(); words],
            inputs: inputs.clone(),
            void: false,
            member: 0,
            callees: BTreeMap::new(),
        });
    }
    assert!(!candidates.is_empty(), "the result needs defined bits");
    candidates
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

pub fn assert_aggregate_oracle(
    candidates: &[Candidate],
    oracle: impl Fn(&[u64], ObjectSlice) -> u64,
) {
    let fixture = Fixture {
        name: "aggregate oracle".into(),
        convention: eval::Convention {
            arguments: &[],
            clobbered: &[],
        },
        entry_registers: Vec::new(),
        initial_memory: Vec::new(),
        functions: candidates.len(),
        excluded: BTreeMap::new(),
        candidates: Vec::new(),
    };
    for candidate in candidates {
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
            assert_eq!(
                value,
                oracle(input, call.result) & call.result.mask,
                "{} trial {trial}",
                candidate.label
            );
            assert!(calls.is_empty(), "{} trial {trial}", candidate.label);
            assert!(memory.is_empty(), "{} trial {trial}", candidate.label);
        }
    }
}

pub type EntryState = (Vec<(u16, u64)>, Vec<(u64, u64)>);

pub fn aggregate_state(call: &AggregateCall, arguments: &[u64], trial: u64) -> EntryState {
    let abi = call.signature.abi.as_ref().expect("a supported ABI");
    let upper = call.upper_bits[trial as usize];
    let mut registers = Vec::new();
    let mut memory = BTreeMap::new();
    let mut cursor = 0;
    let mut bind = |location, value, bytes| match location {
        AbiLocation::Register(index) => registers.push((index, value)),
        AbiLocation::Stack(offset) => {
            let address = eval::STACK_TOP.wrapping_add_signed(offset);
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
    let input = (
        format!("{:?}", candidate.ir),
        arguments,
        mode == Mode::Memory,
        fixture.convention.arguments,
        fixture.convention.clobbered,
        &fixture.entry_registers,
        &fixture.initial_memory,
        format!("{:?}", candidate.marshalling),
        format!("{:?}", candidate.segment_bases),
        format!("{:?}", candidate.states),
        (
            candidate
                .code
                .contains("/* target frame's return-address slot */"),
            candidate.code.contains("/* target entry stack pointer */"),
        ),
        candidate.params.len(),
        (candidate.void, &candidate.callees, &candidate.code),
    );
    cache::Cache::expectations().get_or_compute("interpret", &input, || {
        let mut interpreted = Vec::new();
        let trials = arguments.iter().enumerate();
        for (trial, arguments) in trials {
            let trial = trial as u64;
            let (outcome, calls) =
                match interpret_noting(fixture, candidate, trial, arguments, mode) {
                    Ok(ran) => ran,
                    Err(reason) => {
                        interpreted.push(Err(reason.to_owned()));
                        continue;
                    }
                };
            let checksum =
                (mode == Mode::Memory).then(|| region_checksum(&outcome, trial, candidate.ir.isa));
            let outcome = match outcome {
                Outcome::Return { value, .. } => ExpectedOutcome::Return { value },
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
    })
}

pub fn interpret(
    fixture: &Fixture,
    candidate: &Candidate,
    trial: u64,
    arguments: &[u64],
    mode: Mode,
) -> Result<Outcome, &'static str> {
    interpret_noting(fixture, candidate, trial, arguments, mode).map(|(outcome, _)| outcome)
}

/// The outcome, and the calls as the printed code gives them.
fn interpret_noting(
    fixture: &Fixture,
    candidate: &Candidate,
    trial: u64,
    arguments: &[u64],
    mode: Mode,
) -> Result<(Outcome, Vec<Called>), &'static str> {
    if arguments.len() != candidate.params.len() {
        return Err("the driver gave no arguments");
    }
    let (mut registers, mut aggregate_memory): EntryState =
        if let Some(call) = &candidate.marshalling {
            aggregate_state(call, arguments, trial)
        } else {
            (
                candidate
                    .ir
                    .params
                    .iter()
                    .map(|param| param.index)
                    .zip(arguments.iter().copied())
                    .collect(),
                Vec::new(),
            )
        };
    if vlk::arch::pointer_bytes(candidate.ir.isa) == 4 {
        for (address, _) in &mut aggregate_memory {
            *address = address
                .wrapping_sub(eval::STACK_TOP)
                .wrapping_add(eval::stack_top(candidate.ir.isa));
        }
    }
    registers.extend_from_slice(&fixture.entry_registers);
    let mut memory = Vec::new();
    // The region holds what the trial's seed hashes, whatever seed reads
    // the rest, so a second seed tells registers apart and not memory.
    if mode == Mode::Memory {
        let region = region_start(candidate.ir.isa);
        memory.extend((region..region + REGION_SIZE).step_by(8).map(|addr| {
            let word = (0..8).fold(0, |word, byte| {
                word | (eval::hash(trial, addr + byte) & 0xff) << (8 * byte)
            });
            (addr, word)
        }));
    }
    memory.extend_from_slice(&fixture.initial_memory);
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
    if candidate
        .code
        .contains("/* target frame's return-address slot */")
        || candidate.code.contains("/* target entry stack pointer */")
        || candidate.code.contains("/* entry stack offset: ")
    {
        let sp = vlk::arch::stack_pointer(candidate.ir.isa);
        if candidate.marshalling.is_some()
            || candidate
                .ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp))
        {
            return Err("requires an unnormalized target frame");
        }
        // Use a frame address the host can map for both C and IR execution.
        let mut ir = candidate.ir.clone();
        for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            for value in stmt.operands_mut() {
                *value = vlk::ir::visit::substitute_values(
                    value.clone(),
                    &[(sp, Expr::Const(frame_base(candidate.ir.isa)))],
                );
            }
        }
        relocated = Some(ir);
    }
    let ir = relocated.as_ref().unwrap_or(&candidate.ir);
    let run = |setup: &eval::Setup<'_>| {
        let mut noted = calls::Noted::new(candidate, ir, trial);
        let outcome = eval::run_with_data(ir, setup, &eval::Data::new(Vec::new()), &mut noted);
        (outcome, noted)
    };
    let (outcome, noted) = run(&setup);
    if noted.local {
        return Err("passes the address of a local");
    }
    if let Outcome::Unknown(reason) = outcome {
        return Err(reason);
    }
    let reseeded = eval::Setup {
        seed: OTHER_SEED + trial,
        ..setup
    };
    if !same_outcome(&outcome, &run(&reseeded).0, candidate) {
        return Err("reads a register that is not a parameter");
    }
    Ok((outcome, noted.calls))
}

pub fn mask(candidate: &Candidate) -> u64 {
    if candidate.ir.ret_type.precision() == Some(Precision::Single) {
        return 0xffff_ffff;
    }
    match trials::return_bits(&candidate.ir.ret_type) {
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
        (ExecutionOutcome::Value(value, sum, calls), ExpectedOutcome::Return { value: wanted }) => {
            (candidate.void
                || (value ^ wanted) & mask(candidate) == 0
                || candidate.ir.ret_type.precision().is_some_and(|precision| {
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
        (ExecutionOutcome::Other(text), ExpectedOutcome::Trap) => text == "trap",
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
    let mut text = format!("0x{value:x}");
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
        ExecutionOutcome::Other(text) => text.clone(),
    }
}

pub fn parse_execution_outcome(line: &str) -> ExecutionOutcome {
    match line.strip_prefix("v ") {
        Some(words) => {
            let mut words = words.split_whitespace().peekable();
            let hex = |word: &str| u64::from_str_radix(word, 16).expect("a hex value");
            let value = hex(words.next().expect("a value"));
            let sum = words.next_if(|word| !word.starts_with('@')).map(hex);
            ExecutionOutcome::Value(value, sum, calls::parse(words))
        }
        None => ExecutionOutcome::Other(line.to_owned()),
    }
}

/// The checksum the driver prints of the region after a run: FNV-1a over
/// its bytes, as the run leaves them.
pub fn region_checksum(outcome: &Outcome, trial: u64, isa: Isa) -> u64 {
    let region = region_start(isa);
    let memory = match outcome {
        Outcome::Return { memory, .. } | Outcome::Trap { memory, .. } => memory,
        Outcome::Unknown(_) => return 0,
    };
    (region..region + REGION_SIZE).fold(0xcbf2_9ce4_8422_2325, |sum, addr| {
        let byte = memory
            .get(&addr)
            .copied()
            .unwrap_or(eval::hash(trial, addr) as u8);
        (sum ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3)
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
        COMPILATIONS.set(COMPILATIONS.get() + 1);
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
        assert!(
            rejected,
            "{} rejects the test's own code in {}:\n{errors}",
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
    COMPILATIONS.set(COMPILATIONS.get() + 1);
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
    let mut code = bound_globals(&renamed(&candidate.code, index));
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
        code = replace_c_identifier(&code, &dependency.provider, &name);
        providers.push((name, dependency.segment));
    }
    (calls::bound(candidate, code, index), providers)
}

/// Where the name of the object stands in its C declaration: before its arrays, and after
/// `(*` in a pointer to a function.
fn declared_name(declaration: &str) -> std::ops::Range<usize> {
    let end = match declaration.find("(*") {
        Some(at) => declaration[at..].find(['[', ')']).map(|end| at + end),
        None => declaration.find('['),
    }
    .unwrap_or(declaration.len());
    let start = declaration[..end]
        .rfind(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .map_or(0, |at| at + 1);
    start..end
}

pub fn bound_globals(code: &str) -> String {
    let mut bindings = Vec::new();
    let mut output = String::new();
    for line in code.lines() {
        let Some((declaration, address)) = line.split_once("; /* address: 0x") else {
            writeln!(output, "{line}").expect("writing to a String");
            continue;
        };
        let Some(declaration) = declaration.strip_prefix("extern ") else {
            assert!(
                declaration.starts_with("static const ") || declaration == "}",
                "invalid global declaration: {line}"
            );
            writeln!(output, "{line}").expect("writing to a String");
            continue;
        };
        let Some(address) = address.strip_suffix(" */") else {
            panic!("invalid global address: {line}");
        };
        let place = declared_name(declaration);
        let name = &declaration[place.clone()];
        let mut ty = declaration.to_owned();
        ty.replace_range(place, "");
        // The type of an object is its declaration without the name.
        let value = format!("(*(__typeof__({ty}) *)(uintptr_t)0x{address}ULL)");
        bindings.push((name, value));
    }
    for (name, value) in bindings {
        output = replace_c_identifier(&output, name, &value);
    }
    output
}

/// The tables the printed code defines, as memory words: the IR reads them from
/// memory, which holds what the image does there.
pub fn table_words(ir: &FunctionIr) -> Vec<(u64, u64)> {
    let mut words = Vec::new();
    for table in &ir.constant_tables {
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
    writeln!(text, "        uint64_t vlk_word = 0;").expect("formatting into a String cannot fail");
    writeln!(text, "        for (unsigned byte = 0; byte < {}; byte++) vlk_word |= (uint64_t)((const unsigned char *)&vlk_result)[{} + byte] << (8 * byte);", call.result.bytes, call.result.offset).expect("formatting into a String cannot fail");
    writeln!(
        text,
        "        return vlk_word & 0x{:x}ULL;\n    }}",
        call.result.mask
    )
    .expect("formatting into a String cannot fail");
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
    let mut text = format!("{HEADER}{}", calls::support());
    let frame_providers: BTreeSet<_> = alive
        .iter()
        .flat_map(|&index| {
            candidates[index].code.lines().filter_map(|line| {
                line.strip_prefix("uint64_t *").and_then(|line| {
                    line.strip_suffix("(void); /* target frame's return-address slot */")
                })
            })
        })
        .collect();
    for provider in frame_providers {
        writeln!(
            text,
            "uint64_t *{provider}(void) {{ return (uint64_t *)(uintptr_t)0x{:x}ULL; }}",
            frame
        )
        .expect("formatting into a String cannot fail");
    }
    let stack_providers: BTreeSet<_> = alive
        .iter()
        .flat_map(|&index| {
            candidates[index].code.lines().filter_map(|line| {
                line.strip_prefix("uint64_t ")
                    .and_then(|line| line.strip_suffix("(void); /* target entry stack pointer */"))
            })
        })
        .collect();
    for provider in stack_providers {
        writeln!(
            text,
            "uint64_t {provider}(void) {{ return 0x{frame:x}ULL; }}"
        )
        .expect("formatting into a String cannot fail");
    }
    let mut argument_providers = BTreeSet::new();
    for &index in alive {
        for line in candidates[index].code.lines() {
            let Some(line) = line.strip_prefix("extern uint8_t *") else {
                continue;
            };
            let Some((provider, offset)) = line.split_once("; /* entry stack offset: 0x") else {
                continue;
            };
            let Some(offset) = offset.strip_suffix(" */") else {
                continue;
            };
            let offset = u64::from_str_radix(offset, 16).expect("a rendered stack offset");
            argument_providers.insert((provider, offset));
        }
    }
    for (provider, offset) in argument_providers {
        writeln!(
            text,
            "uint8_t *{provider} = (uint8_t *)(uintptr_t)0x{:x}ULL;",
            frame
                .checked_add(offset)
                .expect("a bounded test frame offset")
        )
        .expect("writing to a String");
    }
    if mode == Mode::Memory {
        writeln!(
            text,
            "#define REGION_START 0x{region:x}ULL\n#define REGION_BYTES 0x{REGION_SIZE:x}ULL"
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
    let declared: BTreeMap<&str, FunctionAddressDeclaration<'_>> = alive
        .iter()
        .flat_map(|&index| function_address_declarations(&candidates[index].code))
        .map(|declaration| (declaration.name, declaration))
        .collect();
    for declaration in declared.values() {
        let body = if declaration.returns_void {
            ""
        } else {
            " __builtin_trap(); "
        };
        writeln!(text, "{} {{{body}}}", declaration.signature).expect("writing to a String");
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
                _ if ty == "float" => format!("vlk_float(a[{position}])"),
                _ if ty == "double" => format!("vlk_double(a[{position}])"),
                Mode::Registers => format!("a[{position}]"),
                Mode::Memory if ty.trim_end().ends_with('*') => {
                    format!("(void *)(uintptr_t)a[{position}]")
                }
                Mode::Memory => format!("({ty})a[{position}]"),
            })
            .collect();
        let call = format!("vlk_f{index}({})", arguments.join(", "));
        if candidate.void {
            writeln!(text, "    case {index}: {call}; return 0;")
        } else if returns_several(&candidate.code) {
            // The interpreter's value of several results is the first;
            // the candidates for the others return each alone.
            writeln!(
                text,
                "    case {index}: return (uint64_t){call}.r{};",
                candidate.member
            )
        } else {
            let convert = match candidate.ir.ret_type.precision() {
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
        let Some(declaration) = line
            .strip_suffix("();")
            .or_else(|| line.strip_suffix("(void);"))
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
            let Some((declaration, _)) = line.split_once(" {") else {
                return None;
            };
            let Some(name) = declaration
                .strip_prefix("struct ")
                .or_else(|| declaration.strip_prefix("union "))
            else {
                return None;
            };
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

pub fn renamed(code: &str, index: usize) -> String {
    let code = scoped_type(code, code, index);
    let mut out = String::new();
    let mut done = false;
    for line in code.lines() {
        if !done
            && !line.starts_with([' ', '/'])
            && !line.starts_with("static inline ")
            && line.trim_end().ends_with('{')
            && let Some(open) = line.find('(')
        {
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

pub fn can_cache_run(output: &str) -> bool {
    !timed_out(output) && !output.lines().any(|line| line == "unreachable")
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
/// randomization when the system allows it.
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
        Command::new(program)
    }
}

pub fn run_once(program: &Path, input: &str) -> String {
    let mut child = program_command(program)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| panic!("{}: {error}", program.display()));
    let mut stdin = child.stdin.take().expect("a pipe");
    let input = input.to_owned();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()).ok());
    let output = child
        .wait_with_output()
        .unwrap_or_else(|error| panic!("{}: {error}", program.display()));
    writer.join().ok();
    assert!(
        output.status.success(),
        "{} failed with {}:\n{}",
        program.display(),
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).into_owned()
}

pub fn scratch_dir(pass: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("recompile-{}-{pass}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap_or_else(|error| panic!("{}: {error}", dir.display()));
    dir
}

pub fn physical_stack_signature(ir: &FunctionIr) -> Option<DeclaredSignature> {
    let profile = match (ir.isa, ir.convention) {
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
    if (ir.isa != Isa::I386 && ir.declared_signature.is_some())
        || ir.variadic
        || ir.stack_params.is_empty()
        || ir.params.len() + ir.stack_params.len() > 16
        || !scalar_integer(&ir.ret_type)
        || !ir.params.iter().all(|param| scalar_integer(&param.ty))
    {
        return None;
    }
    let registers = ir.convention.arguments();
    if !ir.params.iter().enumerate().all(|(position, param)| {
        registers
            .get(position)
            .is_some_and(|index| *index == param.index)
    }) {
        return None;
    }
    let Some(start) = ir.convention.stack_arguments() else {
        return None;
    };
    // Each stack argument is a scalar of a slot, or a structure of two
    // slots, in the slots after the one before it.
    let pair = |param: &vlk::types::StackParam| {
        ir.isa != Isa::I386
            && param.size == 2 * u64::from(bytes)
            && matches!(&param.ty, CType::Named(name) if name.starts_with("struct "))
    };
    let mut offset = start;
    for (slot, param) in ir.stack_params.iter().enumerate() {
        if param.offset != offset
            || param.position != ir.params.len() + slot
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
            .params
            .iter()
            .map(|param| (param.name.clone(), param.ty.clone()))
            .chain(
                ir.stack_params
                    .iter()
                    .map(|param| (param.name.clone(), param.ty.clone())),
            )
            .collect(),
        ret: ir.ret_type.clone(),
        variadic: false,
        abi: Ok(SignatureAbi {
            convention: profile,
            arguments: ir
                .params
                .iter()
                .map(|param| AbiLocation::Register(param.index))
                .map(scalar)
                .chain(ir.stack_params.iter().map(|param| {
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
    let Some(signature) = physical_stack_signature(ir) else {
        return None;
    };
    let bytes = vlk::arch::pointer_bytes(ir.isa);
    Some(AggregateCall {
        signature,
        result: ObjectSlice {
            offset: 0,
            bytes,
            mask: if bytes == 4 {
                u64::from(u32::MAX)
            } else {
                u64::MAX
            },
        },
        upper_bits: vec![0; rows],
    })
}

pub fn incoming_stack_word(trial: u64, offset: i64) -> u64 {
    let address = eval::STACK_TOP.wrapping_add_signed(offset);
    u64::from_le_bytes(std::array::from_fn(|byte| {
        eval::hash(trial, address + byte as u64) as u8
    }))
}
