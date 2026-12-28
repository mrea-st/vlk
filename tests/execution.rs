//! The printed C of the fixtures' functions, run beside the IR interpreter
//! on the functions as lifted, with every call caught on both sides; see
//! tests/support/execution/oracle.rs. The fixtures run in four parts, each
//! with its report in target/reports/execution_<part>.txt.

use crate::common;
#[allow(
    dead_code,
    reason = "the oracle uses the compiler and cache of the recompile harness alone"
)]
use crate::support::execution;
use crate::support::execution::oracle;
use vlk::target::Isa;

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

const PARTS: usize = 4;

const HOST: Isa = if cfg!(target_arch = "x86_64") {
    Isa::X86_64
} else {
    Isa::AArch64
};

/// The functions of each fixture that must be compared on x86-64 Linux: one
/// that no longer is hides what it may have wrong.
fn compared_before() -> BTreeMap<String, usize> {
    let path = common::root().join("tests/execution_compared.tsv");
    std::fs::read_to_string(path)
        .expect("read the compared functions")
        .lines()
        .skip(1)
        .map(|line| {
            let (fixture, count) = line.split_once('\t').expect("a fixture and a count");
            (fixture.to_owned(), count.parse().expect("a count"))
        })
        .collect()
}

/// The fixtures with fewer functions compared than `before`, and those with some that
/// `before` does not know.
fn no_longer_compared(
    before: &BTreeMap<String, usize>,
    fixtures: &[PathBuf],
    verdicts: &[(String, oracle::Verdict)],
) -> Vec<String> {
    let mut compared: BTreeMap<&str, usize> = BTreeMap::new();
    for (label, verdict) in verdicts {
        if !matches!(verdict, oracle::Verdict::NotComparable(_)) {
            let fixture = label.split(' ').next().unwrap_or(label);
            *compared.entry(fixture).or_default() += 1;
        }
    }
    fixtures
        .iter()
        .filter_map(|fixture| {
            let fixture = fixture.to_str()?;
            let count = compared.get(fixture).copied().unwrap_or_default();
            match before.get(fixture) {
                Some(wanted) if count < *wanted => Some(format!(
                    "compares {count} functions, {wanted} before: {fixture}"
                )),
                None if count > 0 => Some(format!(
                    "compares {count} functions, none recorded: {fixture}"
                )),
                _ => None,
            }
        })
        .collect()
}

/// The fixture functions known to differ, by fixture and address, and why.
/// Any other that differs fails the test, and so does one listed here that
/// agrees: the line goes with the fix.
const KNOWN: &[(&str, &str)] = &[];

/// How many functions of a fixture may pass a register that vlk finds unset on entry.
const PASS_UNSET: &[(&str, usize)] = &[
    ("compilers/rust_probe.rust1.83", 11),
    ("rust_demo_arm64", 2),
    ("rust_probe_arm64", 2),
    ("rust_probe_arm64_stripped", 2),
];

/// The fixtures with more such functions among `passing`, by label, than `recorded`.
fn more_pass_unset(recorded: &[(&str, usize)], passing: &[String]) -> Vec<String> {
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for label in passing {
        *counts
            .entry(label.split(' ').next().unwrap_or(label))
            .or_default() += 1;
    }
    let allowed = |fixture| {
        let found = recorded.iter().find(|(recorded, _)| *recorded == fixture);
        found.map_or(0, |(_, count)| *count)
    };
    (counts.into_iter())
        .filter(|(fixture, count)| *count > allowed(*fixture))
        .map(|(fixture, count)| {
            let recorded = allowed(fixture);
            format!(
                "{count} functions pass a register unset on entry, {recorded} recorded: {fixture}"
            )
        })
        .collect()
}

/// What is wrong with the `known` differences given the `verdicts`, by
/// label, of the functions of `fixtures`. One whose printed C does not
/// compile is wrong; any other that this host cannot compare says nothing
/// either way.
fn unexpected(
    known: &[(&str, &str)],
    fixtures: &[PathBuf],
    verdicts: &[(String, oracle::Verdict)],
) -> Vec<String> {
    let names = |label: &str, function: &str| {
        label
            .strip_prefix(function)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with(' '))
    };
    let mut wrong = Vec::new();
    for (label, verdict) in verdicts {
        let listed = known.iter().find(|(function, _)| names(label, function));
        match (verdict, listed) {
            (oracle::Verdict::Disagree { detail }, None) => {
                wrong.push(format!("differs: {label}: {detail}"));
            }
            (oracle::Verdict::NotComparable(reason), None)
                if reason.starts_with(oracle::UNCOMPILED) =>
            {
                wrong.push(format!("{reason}: {label}"));
            }
            (oracle::Verdict::Agree { .. }, Some((_, reason))) => {
                wrong.push(format!("agrees, though listed as \"{reason}\": {label}"));
            }
            _ => {}
        }
    }
    for (function, _) in known {
        let fixture = function.split(' ').next().unwrap_or(function);
        if fixtures
            .iter()
            .any(|path| path == std::path::Path::new(fixture))
            && !verdicts.iter().any(|(label, _)| names(label, function))
        {
            wrong.push(format!("listed, but no function: {function}"));
        }
    }
    wrong
}

fn ready() -> Option<oracle::Host> {
    if !common::tool_available(execution::compiler(), "execution") {
        return None;
    }
    let host = oracle::host(HOST);
    if host.is_none() {
        vlk_base::skip_test("execution: no call recorder for this host");
    }
    host
}

/// A binary to run: where it is, the label its functions are reported
/// under, and the functions to run, if not all.
type Binary = (PathBuf, PathBuf, Option<BTreeSet<String>>);

/// Runs the oracle over `binaries` and writes the report `name` and the
/// table `correctness`. Gives each function's verdict too, and the labels of those that
/// pass a register unset on entry.
fn run(
    binaries: &[Binary],
    name: &str,
    correctness: &str,
) -> (oracle::Counts, Vec<(String, oracle::Verdict)>, Vec<String>) {
    let scratch = execution::scratch_dir(name);
    // Each binary is prepared and checked on one thread, the binaries side
    // by side: preparing decompiles every function, which costs the most.
    let indexed: Vec<(usize, &Binary)> = binaries.iter().enumerate().collect();
    let results = common::in_parallel(&indexed, |(index, (path, label, only))| {
        let started = std::time::Instant::now();
        let mut unit = oracle::prepare(path, label, only.as_ref());
        let prepared = started.elapsed();
        let checked = match oracle::host(unit.isa) {
            Some(host) => oracle::check(&unit, &host, &scratch.join(index.to_string())),
            None => {
                let reason = "the host builds no program for its ISA".to_owned();
                unit.settled.extend(unit.cases.drain(..).map(|case| {
                    let verdict = oracle::Verdict::NotComparable(reason.clone());
                    (case.label, case.address, verdict)
                }));
                Vec::new()
            }
        };
        let settled = std::mem::take(&mut unit.settled);
        // Each binary's results as it finishes, which a run stopped for its
        // time or by another binary's failure still shows.
        let (counts, _) = oracle::report(&[(&unit, settled.clone(), checked.clone())]);
        eprintln!(
            "{}: {} of {} agree ({} discovered), prepared in {:.1} s, checked in {:.1} s",
            label.display(),
            counts.agree,
            counts.comparable,
            counts.discovered,
            prepared.as_secs_f64(),
            (started.elapsed() - prepared).as_secs_f64()
        );
        for checked in &checked {
            if let oracle::Verdict::Disagree { detail } = &checked.verdict {
                eprintln!("  {}: {detail}", checked.label);
            }
        }
        (unit, settled, checked)
    });
    std::fs::remove_dir_all(&scratch).ok();
    let borrowed: Vec<_> = results
        .iter()
        .map(|(unit, settled, checked)| (unit, settled.clone(), checked.clone()))
        .collect();
    let (counts, text) = oracle::report(&borrowed);
    let rewrites = oracle::Rewrites::read(&common::root().join("target/validate-verdicts.tsv"));
    let (table, summary) = oracle::correctness(&borrowed, rewrites.as_ref());
    common::report(name, &format!("{summary}\n{text}"));
    let path = common::root().join(format!("target/reports/{correctness}.tsv"));
    std::fs::write(&path, table).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    eprintln!("{summary}");
    let checked = results.iter().flat_map(|(_, _, checked)| checked);
    let passing = checked
        .filter(|checked| checked.passes_unset)
        .map(|checked| checked.label.clone())
        .collect();
    let verdicts = results
        .into_iter()
        .flat_map(|(_, settled, checked)| {
            settled
                .into_iter()
                .map(|(label, _, verdict)| (label, verdict))
                .chain(
                    checked
                        .into_iter()
                        .map(|checked| (checked.label, checked.verdict)),
                )
        })
        .collect();
    (counts, verdicts, passing)
}

#[test]
fn printed_code_runs_as_the_machine_code_does_0() {
    printed_code_runs_as_the_machine_code_does(0);
}

#[test]
fn printed_code_runs_as_the_machine_code_does_1() {
    printed_code_runs_as_the_machine_code_does(1);
}

#[test]
fn printed_code_runs_as_the_machine_code_does_2() {
    printed_code_runs_as_the_machine_code_does(2);
}

#[test]
fn printed_code_runs_as_the_machine_code_does_3() {
    printed_code_runs_as_the_machine_code_does(3);
}

/// One of four parts of the fixtures, so that the parts run on different
/// test jobs, each within its own time.
fn printed_code_runs_as_the_machine_code_does(part: usize) {
    if ready().is_none() {
        return;
    }
    let mut fixtures = common::fixtures();
    fixtures.sort();
    let paths: Vec<Binary> = fixtures
        .into_iter()
        .enumerate()
        .filter(|(index, _)| index % PARTS == part)
        .map(|(_, fixture)| (common::fixtures_dir().join(&fixture), fixture, None))
        .collect();
    let (_, verdicts, passing) = run(
        &paths,
        &format!("execution_{part}"),
        &format!("correctness_{part}"),
    );
    let fixtures: Vec<PathBuf> = paths.into_iter().map(|(_, label, _)| label).collect();
    let mut wrong = unexpected(KNOWN, &fixtures, &verdicts);
    wrong.extend(more_pass_unset(PASS_UNSET, &passing));
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        wrong.extend(no_longer_compared(&compared_before(), &fixtures, &verdicts));
    }
    assert!(
        wrong.is_empty(),
        "unexpected results, see target/reports/execution_{part}.txt and correctness_{part}.tsv:\n{}",
        wrong.join("\n")
    );
}

#[test]
fn a_function_no_longer_compared_is_reported() {
    let before = BTreeMap::from([("a.elf".to_owned(), 2), ("b.elf".to_owned(), 1)]);
    let fixtures = ["a.elf", "b.elf", "new.elf"].map(PathBuf::from);
    let agree = oracle::Verdict::Agree { trials: 1 };
    let verdicts = [
        ("a.elf 0x0 f".to_owned(), agree.clone()),
        (
            "a.elf 0x8 g".to_owned(),
            oracle::Verdict::NotComparable("the interpreter stopped".to_owned()),
        ),
        ("b.elf 0x0 f".to_owned(), agree.clone()),
        ("new.elf 0x0 f".to_owned(), agree),
    ];
    assert_eq!(
        no_longer_compared(&before, &fixtures, &verdicts),
        [
            "compares 1 functions, 2 before: a.elf",
            "compares 1 functions, none recorded: new.elf"
        ]
    );
}

#[test]
fn printed_code_that_does_not_compile_is_wrong() {
    let reason = format!("{}: use of undeclared identifier 'v1'", oracle::UNCOMPILED);
    let verdicts = [
        (
            "a.elf 0x0 f".to_owned(),
            oracle::Verdict::NotComparable(reason.clone()),
        ),
        (
            "a.elf 0x8 g".to_owned(),
            oracle::Verdict::NotComparable("the interpreter stopped".to_owned()),
        ),
    ];
    assert_eq!(
        unexpected(&[], &["a.elf".into()], &verdicts),
        [format!("{reason}: a.elf 0x0 f")]
    );
}

#[test]
fn the_name_of_a_header_is_no_identifier() {
    let names = oracle::identifiers("#include <sys/time.h>\nint f(void) { return g(); }\n");
    assert_eq!(
        names.iter().map(String::as_str).collect::<Vec<_>>(),
        ["f", "g", "int", "return", "void"]
    );
}

/// Binaries outside the repository: every function of each binary
/// `VLK_EXECUTION_BINARIES` names, separated by the path separator, and the
/// functions `VLK_EXECUTION_FUNCTIONS` lists, a file with a line for each:
/// the binary's path, relative to the file, a tab, and the function's name
/// or its address in hexadecimal.
#[test]
#[ignore = "set VLK_EXECUTION_BINARIES or VLK_EXECUTION_FUNCTIONS to the binaries to run"]
fn printed_code_of_other_binaries_runs_as_their_machine_code_does() {
    if ready().is_none() {
        return;
    }
    let mut binaries: Vec<Binary> = std::env::var_os("VLK_EXECUTION_BINARIES")
        .map(|value| std::env::split_paths(&value).collect::<Vec<_>>())
        .unwrap_or_default()
        .into_iter()
        .map(|path| (path.clone(), path, None))
        .collect();
    if let Some(list) = std::env::var_os("VLK_EXECUTION_FUNCTIONS").map(PathBuf::from) {
        let text = std::fs::read_to_string(&list)
            .unwrap_or_else(|error| panic!("{}: {error}", list.display()));
        let mut listed: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
        for line in text.lines().filter(|line| !line.trim().is_empty()) {
            let (binary, function) = line
                .split_once('\t')
                .unwrap_or_else(|| panic!("{}: no tab in `{line}`", list.display()));
            listed
                .entry(PathBuf::from(binary))
                .or_default()
                .insert(function.trim().to_owned());
        }
        let base = list.parent().unwrap_or(std::path::Path::new("."));
        binaries.extend(
            listed
                .into_iter()
                .map(|(binary, functions)| (base.join(&binary), binary, Some(functions))),
        );
    }
    assert!(!binaries.is_empty(), "no binary to run");
    run(&binaries, "execution_binaries", "correctness_binaries");
}

/// The driver catches a direct call, a call through a pointer and a tail
/// call where nothing is mapped, records their targets, arguments and
/// string arguments, and returns to the caller with the values the
/// interpreter gives each ordinal, or ends the run at a callee it is told
/// does not return; memory nothing wrote holds the image's bytes or the
/// trial's hash, and the run reports what it wrote.
#[test]
fn calls_fault_into_the_recorder_and_return_the_interpreters_values() {
    let Some(host) = ready() else {
        return;
    };
    let scratch = execution::scratch_dir("execution-recorder");
    let function = r#"#include <stdint.h>
#include <stdio.h>
long helper(long, double);
int compare(const char *, const char *);
long tail(long);
/* end vlk prelude */
#define helper (*(__typeof__(helper) *)(uintptr_t)0x100200000)
#define compare (*(__typeof__(compare) *)(uintptr_t)0x2000)
#define tail (*(__typeof__(tail) *)(uintptr_t)0x3000)
long vlk_function_0(long a, char *p, long (*through)(long)) {
    char text[8] = "abc";
    fputs("1 2 3\n", stdout);
    long r = helper(a + 1, 2.5);
    r += compare(text, (const char *)(uintptr_t)0x200000000000);
    p[3] = (char)*(volatile uint8_t *)(uintptr_t)0x200000000004;
    r += through(r);
    return tail(r);
}
unsigned long long vlk_entry_0(const unsigned long long *vlk_a) {
    return (unsigned long long)vlk_function_0((long)vlk_a[0], (char *)(uintptr_t)vlk_a[1],
                                              (long (*)(long))(uintptr_t)vlk_a[2]);
}
"#;
    let callees = r#"#include <stdint.h>
struct vlk_callee { uint64_t address; uint32_t strings; };
const struct vlk_callee vlk_callees[] = {{0x100200000, 0}, {0x2000, 3}, {0x3000, 0}, {0, 0}};
const unsigned vlk_callee_count = 3;
const uint64_t vlk_result_keys[4] = {0x20000, 0x20002, 0x20012, 0x20014};
unsigned long long vlk_entry_0(const unsigned long long *);
unsigned long long (*const vlk_entries[])(const unsigned long long *) = {vlk_entry_0, 0};
"#;
    std::fs::write(scratch.join("f0.c"), function).expect("the function");
    std::fs::write(scratch.join("callees.c"), callees).expect("the callees");
    std::fs::write(
        scratch.join("driver.c"),
        format!(
            "{}\n{}",
            host.header,
            include_str!("support/execution/oracle/driver.c")
        ),
    )
    .expect("the driver");
    let mut flags = execution::FLAGS.to_vec();
    flags.extend([
        "-fno-builtin",
        oracle::LEVEL,
        "-o",
        "program",
        "driver.c",
        "callees.c",
        "f0.c",
    ]);
    if cfg!(target_os = "linux") {
        flags.push("-ldl");
    }
    let built = std::process::Command::new(execution::compiler())
        .current_dir(&scratch)
        .args(&flags)
        .output()
        .expect("the compiler runs");
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    // The image holds a string, and after it the byte 0x51. Its code lies
    // where a system may place the program itself.
    let data = vlk::eval::Data::new(vec![
        vlk::eval::DataRange {
            start: 0x1_0000_0000,
            bytes: vec![0; 0x40_0000],
            read_only: true,
        },
        vlk::eval::DataRange {
            start: 0x2000_0000_0000,
            bytes: b"xyz\0Q".to_vec(),
            read_only: true,
        },
    ]);
    let image = scratch.join("image.bin");
    oracle::write_image(&data, &[0x1_0020_0000, 0x2000, 0x3000], &image);
    let region = execution::REGION + 0x2000;
    let request = format!("r 0 7 3 5 {region:x} 4000 0\nr 0 7 3 5 {region:x} 4000 1 2000\n");
    let start = || oracle::run_program(&scratch.join("program"), &image, &request).0;
    let output = start();
    // Every start leaves the binary's addresses to it.
    let calls = |output: &str| -> Vec<Vec<u64>> {
        let runs = oracle::parse(output, 2).unwrap_or_else(|reason| panic!("{reason}\n{output}"));
        assert!(runs.iter().all(|run| run.occupied.is_empty()), "{output}");
        runs.iter()
            .map(|run| run.calls.iter().map(|call| call.target).collect())
            .collect()
    };
    for _ in 0..16 {
        assert_eq!(calls(&start()), calls(&output));
    }
    std::fs::remove_dir_all(&scratch).ok();
    let runs = oracle::parse(&output, 2).unwrap_or_else(|reason| panic!("{reason}\n{output}"));
    let run = &runs[0];
    let results = |ordinal: u64| vlk::eval::hash(7 ^ ordinal, 0x2_0000);
    let targets: Vec<u64> = run.calls.iter().map(|call| call.target).collect();
    assert_eq!(targets, [0x1_0020_0000, 0x2000, 0x4000, 0x3000], "{output}");
    assert_eq!(run.calls[0].integers[0], 6, "{output}");
    assert_eq!(run.calls[0].floats[0], 2.5f64.to_bits(), "{output}");
    assert_eq!(run.calls[1].strings[&0], b"abc\0", "{output}");
    assert_eq!(run.calls[1].strings[&1], b"xyz\0", "{output}");
    let first = results(1).wrapping_add(i64::from(results(2) as i32) as u64);
    assert_eq!(run.calls[2].integers[0], first, "{output}");
    assert_eq!(
        run.calls[3].integers[0],
        first.wrapping_add(results(3)),
        "{output}"
    );
    assert_eq!(run.end, ("v".to_owned(), results(4)), "{output}");
    assert_eq!(run.written, [(region + 3, b'Q')].into(), "{output}");
    // A run told that a callee does not return ends at its call.
    let ended = &runs[1];
    let targets: Vec<u64> = ended.calls.iter().map(|call| call.target).collect();
    assert_eq!(targets, [0x1_0020_0000, 0x2000], "{output}");
    assert_eq!(ended.end, ("trap".to_owned(), 0x2000), "{output}");
    assert!(ended.written.is_empty(), "{output}");
}

/// What the machine code leaves to chance is no difference: the second word
/// of a result where the first says there is none, what a call left above a
/// byte set in it, and the low byte of an address in the frame.
#[test]
fn undefined_words_and_parts_of_frame_addresses_agree() {
    let Some(host) = ready() else {
        return;
    };
    let object = common::compiler::assembled_file(
        "undefined-words",
        "x86_64-linux-gnu",
        "
        .globl above_five, passes_place, reads_low_byte, reads_both_words
        .globl keeps_above_five, reads_both_kept
        .globl marks_a_byte, reads_the_mark, marks_after_a_copy, reads_the_mark_after
        .type above_five,@function
        above_five:
            xorl %eax, %eax
            cmpq $5, %rdi
            jbe 1f
            movl $1, %eax
            movq %rdi, %rdx
        1:  retq
        .size above_five, .-above_five
        .type reads_low_byte,@function
        reads_low_byte:
            andl $1, %edi
            movl %edi, %eax
            retq
        .size reads_low_byte, .-reads_low_byte
        .type passes_place,@function
        passes_place:
            subq $24, %rsp
            movq %rdi, 8(%rsp)
            leaq 8(%rsp), %rdi
            callq reads_low_byte
            addq $24, %rsp
            retq
        .size passes_place, .-passes_place
        .type reads_both_words,@function
        reads_both_words:
            subq $8, %rsp
            callq above_five
            addq %rdx, %rax
            addq $8, %rsp
            retq
        .size reads_both_words, .-reads_both_words
        .type keeps_above_five,@function
        keeps_above_five:
            subq $24, %rsp
            xorl %eax, %eax
            cmpq $5, %rdi
            jbe 1f
            movl $1, %eax
            movq %rdi, 8(%rsp)
        1:  movq 8(%rsp), %rdx
            addq $24, %rsp
            retq
        .size keeps_above_five, .-keeps_above_five
        .type reads_both_kept,@function
        reads_both_kept:
            subq $8, %rsp
            callq keeps_above_five
            addq %rdx, %rax
            addq $8, %rsp
            retq
        .size reads_both_kept, .-reads_both_kept
        .type marks_a_byte,@function
        marks_a_byte:
            subq $8, %rsp
            movq %rdi, %r8
            testb $1, %dil
            je 1f
            callq outside
        1:  movb $28, %r8b
            movl %r8d, %edx
            movl $1, %eax
            addq $8, %rsp
            retq
        .size marks_a_byte, .-marks_a_byte
        .type reads_the_mark,@function
        reads_the_mark:
            subq $8, %rsp
            callq marks_a_byte
            movzbl %dl, %edx
            addq %rdx, %rax
            addq $8, %rsp
            retq
        .size reads_the_mark, .-reads_the_mark
        .type marks_after_a_copy,@function
        marks_after_a_copy:
            pushq %rbx
            movq %rdi, %rbx
            callq memcpy
            movb $28, %dl
            movl (%rbx), %eax
            popq %rbx
            retq
        .size marks_after_a_copy, .-marks_after_a_copy
        .type reads_the_mark_after,@function
        reads_the_mark_after:
            subq $8, %rsp
            callq marks_after_a_copy
            movzbl %dl, %edx
            addq %rdx, %rax
            addq $8, %rsp
            retq
        .size reads_the_mark_after, .-reads_the_mark_after
        ",
    );
    let unit = oracle::prepare(&object, std::path::Path::new("undefined-words"), None);
    let scratch = execution::scratch_dir("execution-undefined-words");
    let checked = oracle::check(&unit, &host, &scratch);
    assert_eq!(checked.len(), 10, "{:?}", unit.settled);
    for (checked, case) in checked.iter().zip(&unit.cases) {
        assert!(
            matches!(checked.verdict, oracle::Verdict::Agree { .. }) && checked.skipped.is_empty(),
            "{}: {:?}, {:?}\n{}",
            checked.label,
            checked.verdict,
            checked.skipped,
            case.code
        );
    }
    // The first word of a run that leaves the second undefined still counts, and so does a
    // byte set in the second.
    for (label, right, wrong) in [
        ("above_five", "v1 = 0;", "v1 = 2;"),
        ("marks_a_byte", "| 0x1c", "| 0x1d"),
        ("marks_after_a_copy", "| 0x1c", "| 0x1d"),
    ] {
        let case = unit.cases.iter().find(|case| case.label.ends_with(label));
        let case = case.expect(label);
        let wrong = oracle::Case {
            code: case.code.replace(right, wrong),
            ..case.clone()
        };
        assert_ne!(wrong.code, case.code);
        let checked = oracle::check_cases(&unit, &[wrong], &host, &scratch, 1);
        assert!(
            matches!(checked[0].verdict, oracle::Verdict::Disagree { .. }),
            "{label}: {:?}",
            checked[0].verdict
        );
    }
    std::fs::remove_dir_all(&scratch).ok();
}

/// On i386 a call passes every argument on the stack and returns a float on
/// the x87 stack: right C agrees, and C with one value changed does not.
#[test]
fn i386_code_is_compared_by_the_words_of_its_stack() {
    if ready().is_none() {
        return;
    }
    let Some(host) = oracle::host(Isa::I386) else {
        vlk_base::skip_test("execution: the host builds no i386 programs");
        return;
    };
    let scratch = execution::scratch_dir("execution-i386-words");
    for (fixture, function, right, wrong) in [
        ("i386/calls.O2.elf", "is_odd", "- 1)", "- 2)"),
        (
            "i386/calls.O2.elf",
            "call_sum9",
            "0x400000003",
            "0x400000009",
        ),
        ("i386/calls.O2.elf", "apply_pointer", "f(x)", "f(x + 1)"),
        ("i386/float.O2.elf", "lerp", " + a;", " - a;"),
        ("i386/divmod_x64.O0.elf", "l3", ", 3, 0)", ", 4, 0)"),
    ] {
        let path = common::fixtures_dir().join(fixture);
        let only = BTreeSet::from([function.to_owned()]);
        let unit = oracle::prepare(&path, std::path::Path::new(fixture), Some(&only));
        let [case] = unit.cases.as_slice() else {
            panic!("{function}: {:?}", unit.settled);
        };
        let changed = oracle::Case {
            code: case.code.replace(right, wrong),
            ..case.clone()
        };
        assert_ne!(changed.code, case.code);
        let cases = [case.clone(), changed];
        let checked = oracle::check_cases(&unit, &cases, &host, &scratch.join(function), 1);
        assert!(
            matches!(checked[0].verdict, oracle::Verdict::Agree { .. })
                && matches!(checked[1].verdict, oracle::Verdict::Disagree { .. }),
            "{function}: {:?} and {:?}\n{}",
            checked[0].verdict,
            checked[1].verdict,
            case.code
        );
    }
    std::fs::remove_dir_all(&scratch).ok();
}

/// What a function leaves undefined, a local or a structure its callee was
/// to fill, is the same in every run, whatever ran before it.
#[test]
fn undefined_values_are_the_same_in_every_run() {
    let Some(host) = ready() else {
        return;
    };
    let scratch = execution::scratch_dir("execution-undefined");
    let code = r#"#include <stdint.h>
struct large { long words[6]; };
struct large fill(long);
#define fill (*(__typeof__(fill) *)(uintptr_t)0x1000)
unsigned long long vlk_entry_0(const unsigned long long *a) {
    struct large filled = fill((long)a[0]);
    return (unsigned long long)filled.words[3];
}
unsigned long long vlk_entry_1(const unsigned long long *a) {
    volatile long local[4];
    return (unsigned long long)local[2] + a[0];
}
struct vlk_callee { uint64_t address; uint32_t strings; };
const struct vlk_callee vlk_callees[] = {{0x1000, 0}, {0, 0}};
const unsigned vlk_callee_count = 1;
const uint64_t vlk_result_keys[4] = {0x20000, 0x20002, 0x20012, 0x20014};
unsigned long long (*const vlk_entries[])(const unsigned long long *) = {
    vlk_entry_0, vlk_entry_1, 0};
"#;
    std::fs::write(scratch.join("code.c"), code).expect("the functions");
    let driver = include_str!("support/execution/oracle/driver.c");
    std::fs::write(
        scratch.join("driver.c"),
        format!("{}\n{driver}", host.header),
    )
    .expect("the driver");
    let mut flags = oracle::flags();
    flags.extend(["-w", oracle::LEVEL, "-o", "program", "driver.c", "code.c"]);
    if cfg!(target_os = "linux") {
        flags.push("-ldl");
    }
    let built = std::process::Command::new(execution::compiler())
        .current_dir(&scratch)
        .args(&flags)
        .output()
        .expect("the compiler runs");
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let image = scratch.join("image.bin");
    oracle::write_image(&vlk::eval::Data::default(), &[0x1000], &image);
    let undefined = 0xaaaa_aaaa_aaaa_aaaa;
    for _ in 0..4 {
        let requests = "r 0 7 1 5 0\nr 1 7 1 5 0\nr 0 8 1 9 0\n";
        let (output, _) = oracle::run_program(&scratch.join("program"), &image, requests);
        let runs = oracle::parse(&output, 3).unwrap_or_else(|reason| panic!("{reason}\n{output}"));
        let ends: Vec<_> = runs.iter().map(|run| run.end.clone()).collect();
        assert_eq!(
            ends,
            [undefined, undefined + 5, undefined].map(|value| ("v".to_owned(), value)),
            "{output}"
        );
    }
    std::fs::remove_dir_all(&scratch).ok();
}

/// The bits above a narrow argument are undefined: a function that passes
/// them on agrees with C that extends the argument where a declaration of
/// the function or of its callee is known, and disagrees where the C loses
/// bits within the argument.
#[test]
fn bits_above_a_narrow_argument_count_only_where_nothing_defines_them() {
    let Some(host) = ready() else {
        return;
    };
    let fixture = "cpp_demo.o";
    let path = common::fixtures_dir().join(fixture);
    let unit = oracle::prepare(&path, std::path::Path::new(fixture), None);
    let case = unit
        .cases
        .iter()
        .find(|case| case.address == 0x10)
        .expect("use(int) is compared");
    assert_eq!(case.proved, [true], "the mangled name gives the width");
    let mut unproved = case.clone();
    unproved.proved = vec![false];
    let mut cut = case.clone();
    cut.code = case.code.replacen("(a0", "(a0 & 0xffff", 2);
    assert_ne!(cut.code, case.code);
    let scratch = execution::scratch_dir("execution-widths");
    let checked = oracle::check_cases(&unit, &[case.clone(), unproved, cut], &host, &scratch, 1);
    for checked in &checked[..2] {
        assert!(
            matches!(checked.verdict, oracle::Verdict::Agree { .. }),
            "{:?}",
            checked.verdict
        );
    }
    assert!(
        matches!(checked[2].verdict, oracle::Verdict::Disagree { .. }),
        "{:?}",
        checked[2].verdict
    );
    std::fs::remove_dir_all(&scratch).ok();
}

/// A difference must be listed, and a listed one must differ, unless the
/// host cannot compare it; a line names a function of its fixture.
#[test]
fn only_listed_differences_pass() {
    let verdict = |label: &str, verdict| (label.to_owned(), verdict);
    let agree = || oracle::Verdict::Agree { trials: 1 };
    let differ = || oracle::Verdict::Disagree {
        detail: "returns 1".to_owned(),
    };
    let fixtures = [PathBuf::from("a.o")];
    let known = [("a.o 0x10", "a reason")];
    let wrong = |verdicts: &[(String, oracle::Verdict)]| unexpected(&known, &fixtures, verdicts);
    assert!(
        wrong(&[
            verdict("a.o 0x10 f", differ()),
            verdict("a.o 0x20 g", agree())
        ])
        .is_empty()
    );
    let skipped = oracle::Verdict::NotComparable("no page".to_owned());
    assert!(wrong(&[verdict("a.o 0x10 f", skipped)]).is_empty());
    assert_eq!(
        wrong(&[verdict("a.o 0x10 f", agree())]),
        ["agrees, though listed as \"a reason\": a.o 0x10 f"]
    );
    assert_eq!(
        wrong(&[
            verdict("a.o 0x10 f", differ()),
            verdict("a.o 0x100 g", differ())
        ]),
        ["differs: a.o 0x100 g: returns 1"]
    );
    assert_eq!(
        wrong(&[verdict("a.o 0x20 g", agree())]),
        ["listed, but no function: a.o 0x10"]
    );
    assert!(unexpected(&known, &[PathBuf::from("b.o")], &[]).is_empty());
}

/// A mangled name gives the widths of a function's integer parameters, but
/// none where the function may be a member or a parameter is no integer.
#[test]
fn a_mangled_name_gives_the_widths_of_its_integers() {
    for (name, widths) in [
        ("use(int)", vec![32]),
        (
            "f(bool, char const*, unsigned short, long)",
            vec![8, 64, 16, 64],
        ),
        ("f()", vec![]),
        ("f(int, double)", vec![]),
        ("f(int, Record)", vec![]),
        ("space::f(int)", vec![]),
        ("f<int>(int)", vec![]),
        ("f", vec![]),
    ] {
        assert_eq!(oracle::mangled_widths(name), widths, "{name}");
    }
}

/// A run of the machine code reaches the addresses the host holds by the
/// memory it reads or writes and by the calls it makes, and by nothing else.
#[test]
fn a_run_reaches_the_ranges_it_touches_or_calls() {
    let call = |target| oracle::IrCall {
        at: None,
        target: Some(target),
        integers: Vec::new(),
        floats: Vec::new(),
        stack: Vec::new(),
        strings: BTreeMap::new(),
    };
    let run = oracle::IrRun {
        outcome: vlk::eval::Outcome::Unknown("not run"),
        calls: vec![call(0x9_0008)],
        blocks: BTreeSet::new(),
        undefined: None,
        unset: Vec::new(),
        touched: [0x20].into(),
    };
    for (range, reached) in [
        (0x2_0000..0x2_4000, true),
        (0x2_0800..0x2_0900, true),
        (0x1_c000..0x2_0000, false),
        (0x2_1000..0x2_4000, false),
        (0x9_0000..0x9_4000, true),
        (0x9_4000..0x9_8000, false),
    ] {
        assert_eq!(
            run.reaches(std::slice::from_ref(&range)),
            reached,
            "{range:x?}"
        );
    }
    assert!(!run.reaches(&[]));
}

/// A callee's printed declaration gives the widths a call passes, whether
/// it may pass more than it names, and the width of a narrow result.
#[test]
fn a_declaration_gives_each_parameters_width() {
    let code = "struct S1; int8_t f(struct S1 *a0, int32_t a1, double a2, uint8_t a3);\n\
                void g(void);\n\
                void h();\n\
                int printf(const char *__format, ...);\n\
                int64_t k(int64_t (*a0)(int, int), unsigned int a1);\n\
                uint8_t *p(void);\n";
    let declared = |name| oracle::declaration(code, name, Isa::AArch64).expect("a declaration");
    let f = declared("f");
    assert_eq!(
        (f.integers, f.floats, f.further),
        (vec![64, 32, 8], vec![64], false)
    );
    assert_eq!(
        (declared("g").integers, declared("g").ret),
        (vec![], Some(0))
    );
    assert!(declared("h").further);
    let printf = declared("printf");
    assert_eq!((printf.integers, printf.further), (vec![64], true));
    assert_eq!(declared("k").integers, vec![64, 32]);
    assert_eq!(
        [
            declared("f").ret,
            declared("printf").ret,
            declared("k").ret,
            declared("p").ret
        ],
        [Some(8), Some(32), None, None]
    );
    assert!(oracle::declaration(code, "m", Isa::AArch64).is_none());
}

/// Of a declaration printed for System V and for other hosts, the one the host compiles counts.
#[test]
fn the_declaration_the_host_compiles_counts() {
    let code = "#if defined(__x86_64__) && !defined(_WIN32)\n\
                uint64_t f();\n\
                #else\n\
                uint64_t f(int32_t, uint8_t);\n\
                #endif\n";
    let declared = |isa| oracle::declaration(code, "f", isa).expect("a declaration");
    assert_eq!(declared(Isa::I386).integers, [32, 8]);
    let native = declared(Isa::X86_64);
    assert_eq!(native.further, cfg!(target_arch = "x86_64"));
    assert_eq!(native.integers.is_empty(), native.further);
}

/// A callee that shares its name with a structure is bound at its calls
/// alone, and a function that calls itself is declared before it is bound.
#[test]
fn callees_named_as_a_structure_or_the_function_itself_compile() {
    let Some(host) = ready() else {
        return;
    };
    let fixture = "l1_branch_x64.o";
    let unit = oracle::prepare(
        &common::fixtures_dir().join(fixture),
        std::path::Path::new(fixture),
        Some(&["0x0".to_owned()].into()),
    );
    let mut case = unit.cases[0].clone();
    assert_eq!((case.params.len(), case.ret_type.as_str()), (1, "int32_t"));
    let parameter = case.param_types[0].clone();
    case.code = format!(
        "#include <stdint.h>\nstruct probe {{ int32_t f_0; }};\nint32_t probe(struct probe *);\n\
         /* end vlk prelude */\nint32_t vlk_function({parameter} a0) {{\n    \
         struct probe local = {{ 0 }};\n    \
         return a0 == 77 ? probe(&local) + itself(a0) : a0 >= 0 ? a0 != 0 : -1;\n}}\n"
    );
    case.callees = [
        ("probe".to_owned(), 0x9000),
        ("itself".to_owned(), case.address),
    ]
    .into();
    let scratch = execution::scratch_dir("execution-names");
    let checked = oracle::check_cases(&unit, &[case], &host, &scratch, 1);
    std::fs::remove_dir_all(&scratch).ok();
    assert!(
        matches!(checked[0].verdict, oracle::Verdict::Agree { .. }),
        "{:?}",
        checked[0].verdict
    );
}

/// Each run reaches the oracle as a frame of its length and its records:
/// a frame the program did not finish ends the output, and anything else
/// that does not read as records is a reason, not a panic.
#[test]
fn the_runs_records_read_only_as_whole_frames() {
    let runs = oracle::parse("= 7\nv 2a\n.\n= 9\nv", 2).expect("one whole frame");
    assert_eq!(runs[0].end, ("v".to_owned(), 0x2a));
    assert_eq!(runs[1].end, ("stopped".to_owned(), 0));
    for (output, reason) in [
        ("1 2 3\n= 7\nv 2a\n.\n", "outside a frame"),
        ("= 5\nv 2a\n", "does not end its run"),
        ("= 7\nh 2g\n.\n", "not a hexadecimal value"),
        ("= 6\nc 1\n.\n", "is short"),
        ("= b\noverflow\n.\n", "outgrew"),
    ] {
        let error = oracle::parse(output, 1).expect_err(output);
        assert!(error.contains(reason), "{output}: {error}");
    }
}

/// Printed code broken on purpose disagrees, one fault for each thing the
/// oracle compares: a flipped comparison changes the result, swapped call
/// arguments and a dropped call change the calls, a dropped store changes
/// memory, and an endless loop never returns. Each function agrees as printed.
#[test]
fn seeded_faults_disagree() {
    let Some(host) = ready() else {
        return;
    };
    let faults = [
        ("l1_branch_x64.o", 0x0, "a0 >= 0", "a0 < 0"),
        (
            "library_types_gcc",
            0x16b0,
            "execle(path, path, 0, a1)",
            "execle(path, path, a1, 0)",
        ),
        ("l6_abi_x64.o", 0x10, "tail_target(a0 + 2)", "(a0 + 2)"),
        // A run that does not end.
        (
            "l6_abi_x64.o",
            0x10,
            "tail_target(a0 + 2)",
            "({ for (;;) __asm__ volatile(\"\"); 0; })",
        ),
        // An argument left out, which the callee's code reads.
        (
            "l6_abi_x64.o",
            0x10,
            "tail_target(a0 + 2)",
            "((int32_t (*)())tail_target)()",
        ),
        // An argument left out on the stack.
        (
            "metrics/calls.x86_64.O2.debug.elf",
            0x20_14b0,
            "sum9(x, 1, 2, 3, 4, 5, 6, 7, 8)",
            "((long (*)())sum9)(x, 1, 2, 3, 4, 5, 6, 7)",
        ),
        // The first of the arguments a variadic function does not name
        // passed over, in registers and on the stack.
        (
            "metrics/calls.x86_64.O2.stripped.elf",
            0x20_14f0,
            "va_start(varargs, a0);",
            "va_start(varargs, a0);\n    va_arg(varargs, int);",
        ),
        (
            "metrics/calls.aarch64.O0.debug.elf",
            0x21_05b0,
            "va_start(varargs, count);",
            "va_start(varargs, count);\n    va_arg(varargs, int);",
        ),
        ("cpp_virtual_x64.elf", 0x20_1440, "    a0->f_c = a2;\n", ""),
        // Structures passed and returned in registers and by address.
        (
            "metrics/aggregate_abi.x86_64.O2.debug.elf",
            0x20_1220,
            " ^ value.high",
            " ^ value.low",
        ),
        (
            "metrics/aggregate_abi.x86_64.O2.debug.elf",
            0x20_13a0,
            "result.third = ",
            "result.third = 1 + ",
        ),
        (
            "metrics/aggregate_abi.aarch64.O2.debug.elf",
            0x21_024c,
            "result.b = ",
            "result.b = 1 + ",
        ),
    ];
    let scratch = execution::scratch_dir("execution-seeded");
    let check = |index: usize, (fixture, address, from, to): (&str, u64, &str, &str)| {
        let path = common::fixtures_dir().join(fixture);
        let unit = oracle::prepare(&path, std::path::Path::new(fixture), None);
        let Some(case) = unit.cases.iter().find(|case| case.address == address) else {
            let settled = unit.settled.iter().find(|(_, at, _)| *at == address);
            return Err(format!("is not compared: {settled:?}"));
        };
        if !case.code.contains(from) {
            return Err(format!("no `{from}`:\n{}", case.code));
        }
        let mut broken = case.clone();
        broken.code = case.code.replacen(from, to, 1);
        let directory = scratch.join(index.to_string());
        let checked = oracle::check_cases(&unit, &[case.clone(), broken], &host, &directory, 1);
        match (&checked[0].verdict, &checked[1].verdict) {
            (oracle::Verdict::Agree { .. }, oracle::Verdict::Disagree { .. }) => Ok(()),
            (oracle::Verdict::Agree { .. }, verdict) => {
                Err(format!("with `{from}` made `{to}`: {verdict:?}"))
            }
            (verdict, _) => Err(format!("as printed: {verdict:?}")),
        }
    };
    let mut wrong = Vec::new();
    for (index, fault) in faults.into_iter().enumerate() {
        if let Err(problem) = check(index, fault) {
            wrong.push(format!("{} 0x{:x}: {problem}", fault.0, fault.1));
        }
    }
    std::fs::remove_dir_all(&scratch).ok();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The source of a variadic function agrees with its machine code, and the
/// first argument it does not name passed over is found, whatever is printed.
#[test]
fn a_variadic_function_is_compared_by_its_further_arguments() {
    let Some(host) = ready() else {
        return;
    };
    let source = |first: &str| {
        format!(
            "#include <stdarg.h>
#include <stdint.h>
int vlk_function(int count, ...) {{
    va_list args;
    va_start(args, count);
    {first}
    int sum = 0;
    for (int i = 0; i < count; i++) {{
        sum += va_arg(args, int);
    }}
    va_end(args);
    return sum;
}}
"
        )
    };
    let scratch = execution::scratch_dir("execution-variadic");
    for (fixture, address) in [
        ("metrics/calls.x86_64.O2.debug.elf", 0x20_14f0),
        ("metrics/calls.aarch64.O0.debug.elf", 0x21_05b0),
    ] {
        let path = common::fixtures_dir().join(fixture);
        let unit = oracle::prepare(&path, std::path::Path::new(fixture), None);
        let case = unit
            .cases
            .iter()
            .find(|case| case.address == address)
            .unwrap_or_else(|| panic!("{fixture} is not compared: {:?}", unit.settled));
        let cases = ["", "(void)va_arg(args, int);"].map(|first| oracle::Case {
            code: source(first),
            ..case.clone()
        });
        let checked = oracle::check_cases(&unit, &cases, &host, &scratch, 1);
        assert!(
            matches!(checked[0].verdict, oracle::Verdict::Agree { .. }),
            "{fixture}: {:?}",
            checked[0].verdict
        );
        assert!(
            matches!(checked[1].verdict, oracle::Verdict::Disagree { .. }),
            "{fixture}: {:?}",
            checked[1].verdict
        );
    }
    std::fs::remove_dir_all(&scratch).ok();
}

/// An argument left out of a call through a pointer, which the function was
/// given in the same register.
#[test]
fn an_argument_left_in_its_register_is_not_passed() {
    let Some(host) = ready() else {
        return;
    };
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let Some(object) = common::compiler::object_file(
            "argument-left-in-register",
            &[&format!("--target={target}"), "-O2", "-g"],
            "long handed(long (*f)(void *, long), long x) { return f((void *)f, x) + 1; }",
        ) else {
            continue;
        };
        let unit = oracle::prepare(&object, std::path::Path::new(target), None);
        let [case] = unit.cases.as_slice() else {
            panic!("{target}: {:?}", unit.settled);
        };
        let passing = |arguments: &str| {
            const CALL: &str = "f((void *)f, x)";
            assert!(case.code.contains(CALL), "{}", case.code);
            let call = format!("((long (*)())f)({arguments})");
            oracle::Case {
                code: case.code.replace(CALL, &call),
                ..case.clone()
            }
        };
        let cases = [case.clone(), passing("(void *)f"), passing("")];
        let scratch = execution::scratch_dir("execution-register");
        let checked = oracle::check_cases(&unit, &cases, &host, &scratch, 1);
        std::fs::remove_dir_all(&scratch).ok();
        assert!(
            matches!(checked[0].verdict, oracle::Verdict::Agree { .. }),
            "{target}: {:?}",
            checked[0].verdict
        );
        for (checked, argument) in checked[1..].iter().zip([2, 1]) {
            match &checked.verdict {
                oracle::Verdict::Disagree { detail } => assert!(
                    detail.contains(&format!("passes no argument {argument}")),
                    "{target}: {detail}"
                ),
                verdict => panic!("{target}: {verdict:?}"),
            }
        }
    }
}

/// The frame of the host moves from run to run, and with it the lowest byte of an address in it.
#[test]
fn an_address_that_ends_like_the_mark_is_passed() {
    assert!(oracle::unpassed(0x5ead_beef_5a58, 8));
    assert!(oracle::unpassed(0xbeef_5a58, 32));
    assert!(!oracle::unpassed(0x0001_6fdf_e358, 8));
}

/// A register vlk finds unset on entry may be an argument, but no more: a function that
/// branches on it, returns it, stores it or passes it where vlk does not say so reads a
/// parameter. What the function computes is no such argument.
#[test]
fn a_register_unset_on_entry_may_only_be_passed_on() {
    let Some(host) = ready() else {
        return;
    };
    let source = "long ext(long, long);\n\
        long passes(long a, long b) { if (a & 1) b = a * 3; return ext(a, b); }\n\
        long branches(long a, long b) { if (b & 1) a++; return ext(a, b); }\n\
        long returns(long a, long b) { return ext(a, b) + b; }\n\
        long stores(long *a, long b) { *a = b; return ext(1, b); }\n\
        long moves(long a, long b) { return ext(b, a); }\n\
        long always(long a, long b) { return ext(a, b); }\n\
        long computes(long a, long b) { return ext(a, a * 3); }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let flags = [&*format!("--target={target}"), "-O1"];
        let Some(object) = common::compiler::object_file("unset-on-entry", &flags, source) else {
            continue;
        };
        let unit = oracle::prepare(&object, std::path::Path::new(target), None);
        let cases: Vec<oracle::Case> = (unit.cases.iter().cloned())
            .map(|mut case| {
                let undefined = ["always", "computes"]
                    .iter()
                    .any(|name| case.label.ends_with(name));
                if undefined {
                    for site in case.sites.values_mut() {
                        site.undefined[1] = true;
                    }
                }
                if case.label.ends_with("computes") {
                    case.code = case.code.replace("* 3", "* 5");
                    return case;
                }
                let (register, _) = case.params.pop().expect("a second parameter");
                case.param_types.pop();
                case.arguments.pop();
                case.proved.pop();
                let head = (case.code.lines())
                    .find(|line| line.starts_with("int64_t ") && line.ends_with(") {"))
                    .expect("the definition")
                    .to_owned();
                let (first, second) = head[..head.len() - 3].rsplit_once(", ").expect("two");
                let unset = format!("{first}) {{\n    {second} = 0;");
                case.code = case.code.replace(&head, &unset);
                for site in case.sites.values_mut() {
                    site.entered[1].insert(register);
                }
                case
            })
            .collect();
        assert_eq!(cases.len(), 7, "{target}: {:?}", unit.settled);
        let scratch = execution::scratch_dir("execution-unset");
        let checked = oracle::check_cases(&unit, &cases, &host, &scratch, 1);
        std::fs::remove_dir_all(&scratch).ok();
        for checked in checked {
            let passes = [" passes", " always"]
                .iter()
                .any(|name| checked.label.ends_with(name));
            assert_eq!(checked.passes_unset, passes, "{target}: {checked:?}");
            match &checked.verdict {
                oracle::Verdict::Agree { .. } => assert!(passes, "{target}: {checked:?}"),
                oracle::Verdict::Disagree { detail } => assert!(
                    !passes && detail.contains("which is no parameter"),
                    "{target}: {checked:?}"
                ),
                oracle::Verdict::NotComparable(_) => {
                    assert!(
                        checked.label.ends_with(" computes"),
                        "{target}: {checked:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn more_functions_that_pass_an_unset_register_are_reported() {
    let passing = ["a.elf 0x0 f", "a.elf 0x8 g", "b.elf 0x0 f"].map(str::to_owned);
    assert!(more_pass_unset(&[("a.elf", 2), ("b.elf", 1)], &passing).is_empty());
    assert_eq!(more_pass_unset(&[("a.elf", 1)], &passing).len(), 2);
}

/// A register the machine code takes an argument from is a parameter, and
/// a function returns what its callers or its declaration say it does.
#[test]
fn a_missing_parameter_or_result_disagrees() {
    let Some(host) = ready() else {
        return;
    };
    let fixture = "l6_abi_x64.o";
    let unit = oracle::prepare(
        &common::fixtures_dir().join(fixture),
        std::path::Path::new(fixture),
        None,
    );
    let printed = unit
        .cases
        .iter()
        .find(|case| case.address == 0x40)
        .expect("wide_add is compared");
    let mut missing = printed.clone();
    missing.code = printed
        .code
        .replace(", uint64_t a1) {", ") {\n    uint64_t a1 = 0;");
    assert_ne!(missing.code, printed.code);
    missing.params.pop();
    missing.param_types.pop();
    missing.arguments.pop();
    missing.proved.pop();
    let scratch = execution::scratch_dir("execution-missing");
    let checked = oracle::check_cases(&unit, &[missing], &host, &scratch, 1);
    std::fs::remove_dir_all(&scratch).ok();
    match &checked[0].verdict {
        oracle::Verdict::Disagree { detail } => {
            assert!(detail.contains("which is no parameter"), "{detail}");
        }
        verdict => panic!("{verdict:?}"),
    }

    let returns = |unit: &oracle::Unit, address, ret| {
        oracle::returned_as_used(&unit.program, &unit.data, address, ret, false)
    };
    let integer = |bits| oracle::Kind::Integer { bits, signed: true };
    let fixture = "metrics/calls.aarch64.O2.debug.elf";
    let unit = oracle::prepare(
        &common::fixtures_dir().join(fixture),
        std::path::Path::new(fixture),
        None,
    );
    let (address, _) = unit
        .names
        .iter()
        .find(|(_, name)| *name == "sum9")
        .expect("the callee");
    assert!(returns(&unit, *address, None).is_err());
    assert!(returns(&unit, *address, Some(oracle::Kind::Float { bits: 64 })).is_err());
    assert!(returns(&unit, *address, Some(integer(32))).is_ok());
}

#[test]
fn a_structure_tag_is_no_callee() {
    let names = oracle::identifiers("fstat(0, (struct stat *)p); /* open */ q->close;");
    assert!(names.contains("fstat"), "{names:?}");
    for other in ["stat", "open", "close"] {
        assert!(!names.contains(other), "{names:?}");
    }
    assert!(oracle::identifiers("struct stat s; stat(p, &s);").contains("stat"));
}

/// A constant passed to a function nothing declares counts wherever it is passed: in a
/// register, in a pair of them, or on the stack, with all its bits.
#[test]
fn a_changed_constant_argument_disagrees() {
    let Some(host) = ready() else {
        return;
    };
    let i386 = oracle::host(Isa::I386);
    let sources = [
        ("register", "long f(long x) { return outside(x, 77) + 1; }"),
        (
            "negative",
            "long f(long x) { return outside(x, -77L) + 1; }",
        ),
        (
            "stack",
            "long f(long x) { return outside(x, 1, 2, 3, 4, 5, 6, 7, 8, 77) + 1; }",
        ),
        (
            "low-word",
            "long f(long x) { return outside(x, 5, (wide)3 << HALF | 77) + 1; }",
        ),
        (
            "high-word",
            "long f(long x) { return outside(x, 5, (wide)77 << HALF | 3) + 1; }",
        ),
    ];
    for (target, wide) in [
        ("x86_64-linux-gnu", "unsigned __int128"),
        ("aarch64-linux-gnu", "unsigned __int128"),
        ("i386-linux-gnu", "unsigned long long"),
    ] {
        let host = if target.starts_with("i386") {
            let Some(host) = &i386 else {
                vlk_base::skip_test("execution: the host builds no i386 programs");
                continue;
            };
            host
        } else {
            &host
        };
        for (place, source) in sources {
            let source = format!(
                "typedef {wide} wide;\n#define HALF (sizeof(wide) * 4)\nlong outside();\n{source}"
            );
            let name = format!("constant-{place}");
            let built_for = format!("--target={target}");
            let flags = [built_for.as_str(), "-O2", "-std=gnu99"];
            let Some(object) = common::compiler::object_file(&name, &flags, &source) else {
                continue;
            };
            let unit = oracle::prepare(&object, std::path::Path::new(target), None);
            let [case] = unit.cases.as_slice() else {
                panic!("{target}, {place}: {:?}", unit.settled);
            };
            // A pair printed as one number has the other word beside it.
            let changes = [
                ("(int64_t)-77", "0xffffffb3"),
                ("0xffffffb3", "0xffffffb4"),
                ("77", "78"),
                ("0x30000004d", "0x30000004e"),
                ("0x4d00000003", "0x4e00000003"),
            ];
            let changed = changes
                .iter()
                .find(|(from, _)| case.code.contains(from))
                .map(|(from, to)| case.code.replace(from, to))
                .unwrap_or_else(|| panic!("{target}, {place}: {}", case.code));
            let changed = oracle::Case {
                code: changed,
                ..case.clone()
            };
            let scratch = execution::scratch_dir("execution-constant");
            let cases = [case.clone(), changed];
            let checked = oracle::check_cases(&unit, &cases, host, &scratch, 1);
            std::fs::remove_dir_all(&scratch).ok();
            assert!(
                matches!(checked[0].verdict, oracle::Verdict::Agree { .. })
                    && matches!(checked[1].verdict, oracle::Verdict::Disagree { .. }),
                "{target}, {place}: {:?} and {:?}\n{}",
                checked[0].verdict,
                checked[1].verdict,
                case.code
            );
        }
    }
}

/// The same on the stack of i386, with the run of the compiled code made up, which needs
/// no host that builds programs for it.
#[test]
fn a_changed_constant_on_the_stack_of_i386_disagrees() {
    let fixture = "i386/divmod_x64.O0.elf";
    let only = BTreeSet::from(["l3".to_owned()]);
    let path = common::fixtures_dir().join(fixture);
    let unit = oracle::prepare(&path, std::path::Path::new(fixture), Some(&only));
    let [case] = unit.cases.as_slice() else {
        panic!("{:?}", unit.settled);
    };
    let trials = oracle::trials(case, &unit.rows, &unit.entry);
    let trial = &trials[0];
    let run = oracle::interpret(
        &unit,
        &unit.data,
        case,
        trial,
        &trial.registers,
        oracle::Flip::None,
    );
    let vlk::eval::Outcome::Return { value, memory, .. } = &run.outcome else {
        panic!("{:?}", run.outcome);
    };
    let [call] = run.calls.as_slice() else {
        panic!("{:?}", run.calls);
    };
    assert_eq!(call.stack[2..4], [3, 0]);
    let compiled = |stack: Vec<u64>| oracle::CRun {
        calls: vec![oracle::CCall {
            target: call.target.expect("a known callee"),
            integers: call.integers.clone(),
            floats: call.floats.clone(),
            stack,
            strings: BTreeMap::new(),
            pointees: BTreeMap::new(),
        }],
        end: ("v".to_owned(), *value),
        written: memory.clone(),
        ..oracle::CRun::default()
    };
    let compared = |stack| oracle::compare(&unit, case, trial, &run, &compiled(stack));
    let right = compared(call.stack.clone());
    assert!(matches!(right, oracle::Compared::Agree(_)), "{right:?}");
    for word in 0..4 {
        let mut stack = call.stack.clone();
        stack[word] ^= 1;
        let wrong = compared(stack);
        assert!(
            matches!(wrong, oracle::Compared::Differ(_)),
            "word {word}: {wrong:?}"
        );
    }
}

/// A pointer loaded from memory leads to memory in some trials, so what the code does there
/// is compared.
#[test]
fn code_that_follows_a_loaded_pointer_is_compared() {
    let Some(host) = ready() else {
        return;
    };
    let source = "struct node { struct node *next; long value; };\n\
                  long f(struct node *p) { return p->next->next->value + 41; }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let built_for = format!("--target={target}");
        let flags = [built_for.as_str(), "-O2"];
        let Some(object) = common::compiler::object_file("linked-memory", &flags, source) else {
            continue;
        };
        let unit = oracle::prepare(&object, std::path::Path::new(target), None);
        let [case] = unit.cases.as_slice() else {
            panic!("{target}: {:?}", unit.settled);
        };
        let changed = oracle::Case {
            code: case.code.replace("41", "42"),
            ..case.clone()
        };
        assert_ne!(changed.code, case.code);
        let scratch = execution::scratch_dir("execution-linked-memory");
        let cases = [case.clone(), changed];
        let checked = oracle::check_cases(&unit, &cases, &host, &scratch, 1);
        std::fs::remove_dir_all(&scratch).ok();
        assert!(
            matches!(checked[0].verdict, oracle::Verdict::Agree { .. })
                && matches!(checked[1].verdict, oracle::Verdict::Disagree { .. }),
            "{target}: {:?} and {:?}\n{}",
            checked[0].verdict,
            checked[1].verdict,
            case.code
        );
    }
}
