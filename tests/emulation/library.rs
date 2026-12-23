use std::fs;
use std::process::Command;

use serde_json::{Value, json};
use vlk::service::Binary;
use vlk::symbolic;

use super::execute;
use crate::common;

/// `source` as a shared object for `target` that imports the library
/// functions it calls.
fn library_caller(name: &str, source: &str, target: &str, arguments: &[&str]) -> Binary {
    let directory = common::scratch(&format!("library-{name}-{target}"));
    let path = directory.join("caller.c");
    fs::write(&path, source).expect("writing the fixture");
    let object = directory.join("caller.so");
    let output = common::compiler::run(
        Command::new("clang")
            .args(["-target", target])
            .args(arguments)
            .args([
                "-O2",
                "-fno-builtin",
                "-fPIC",
                "-shared",
                "-nostdlib",
                "-fuse-ld=lld",
            ])
            .arg(path)
            .arg("-o")
            .arg(&object),
        None,
    );
    assert!(output.status.success(), "{target}: {output:?}");
    Binary::open(&object).expect("opening the fixture")
}

const TARGETS: [(&str, &[&str]); 9] = [
    ("x86_64-linux-gnu", &[]),
    ("i386-linux-gnu", &[]),
    ("aarch64-linux-gnu", &[]),
    ("armv7-linux-gnueabihf", &[]),
    ("riscv64-linux-gnu", &["-march=rv64gc", "-mabi=lp64d"]),
    ("riscv32-linux-gnu", &["-march=rv32gc", "-mabi=ilp32d"]),
    ("mipsel-linux-gnu", &["-march=mips32r2"]),
    ("mips64el-linux-gnuabi64", &["-march=mips64r2"]),
    ("powerpc64le-linux-gnu", &[]),
];

fn result(binary: &Binary, function: &str, text: &str, input: &str) -> u32 {
    let mut bytes = text.as_bytes().to_vec();
    bytes.push(0);
    let options: Value = json!({
        "arguments": ["0x10000000", "0x10000100"],
        "memory": [
            {"address": "0x10000000", "bytes": bytes},
            {"address": "0x10000100", "bytes": [109, 0]},
        ],
        "stdin": {"text": input},
    });
    let report = execute(binary, function, options);
    assert_eq!(report.reason, "return", "{function}: {report:?}");
    vlk::addr::parse(&report.return_value).expect("a returned value") as u32
}

/// The calling conventions say how an `int` fills a 64-bit register, and
/// compiled code compares the whole register.
#[test]
fn negative_int_results_are_negative_to_the_caller() {
    let source = r#"
int getchar(void);
int strcmp(const char *, const char *);
int ended(const char *text) { (void)text; return getchar() < 0 ? 1 : 2; }
int ordered(const char *left, const char *right) { return strcmp(left, right) < 0 ? 1 : 2; }
int high(const char *text) { (void)text; return (int)((long long)getchar() >> 32); }
"#;
    for (target, arguments) in TARGETS {
        let binary = library_caller("negative", source, target, arguments);
        assert_eq!(result(&binary, "ended", "", ""), 1, "{target}");
        assert_eq!(result(&binary, "ended", "", "a"), 2, "{target}");
        assert_eq!(result(&binary, "ordered", "a", ""), 1, "{target}");
        assert_eq!(result(&binary, "ordered", "z", ""), 2, "{target}");
        assert_eq!(result(&binary, "high", "", ""), u32::MAX, "{target}");
    }
}

#[test]
fn a_long_long_result_fills_both_registers_of_a_32_bit_target() {
    let source = r#"
long long strtoll(const char *, char **, int);
unsigned long long strtoull(const char *, char **, int);
int high(const char *text) { return (int)(strtoll(text, 0, 10) >> 32); }
int low(const char *text) { return (int)strtoll(text, 0, 10); }
int unsigned_high(const char *text) { return (int)(strtoull(text, 0, 10) >> 32); }
"#;
    for (target, arguments) in TARGETS {
        let binary = library_caller("wide", source, target, arguments);
        assert_eq!(
            result(&binary, "high", "-4294967297", ""),
            0xffff_fffe,
            "{target}"
        );
        assert_eq!(
            result(&binary, "low", "-4294967297", ""),
            u32::MAX,
            "{target}"
        );
        assert_eq!(
            result(&binary, "unsigned_high", "12884901889", ""),
            3,
            "{target}"
        );
    }
}

#[test]
fn a_vertical_tab_is_white_space() {
    let source = r#"
int atoi(const char *);
int sscanf(const char *, const char *, ...);
int converted(const char *text) { return atoi(text); }
int scanned(const char *text) { int value = 0; sscanf(text, "%d", &value); return value; }
int matched(const char *text) { int value = 0; sscanf(text, "a\v%d", &value); return value; }
"#;
    let (target, arguments) = TARGETS[0];
    let binary = library_caller("space", source, target, arguments);
    assert_eq!(result(&binary, "converted", "\t\u{b}42", ""), 42);
    assert_eq!(result(&binary, "scanned", "\u{b}42", ""), 42);
    assert_eq!(result(&binary, "matched", "a  42", ""), 42);
}

const MODELS: [&str; 9] = [
    "memory_functions",
    "search_functions",
    "comparison_functions",
    "copy_functions",
    "character_functions",
    "allocation_functions",
    "integer_functions",
    "print_functions",
    "scan_functions",
];

/// Each function of the fixture returns zero where the library does what
/// the C standard says, otherwise the line of the check that failed.
#[test]
fn library_models_do_what_the_standard_says_in_both_engines() {
    let source = include_str!("library_models.c");
    let solver = common::solver_available("library models");
    for (target, arguments) in TARGETS {
        let binary = library_caller("models", source, target, arguments);
        let explored = ["x86_64", "i386", "aarch64"]
            .iter()
            .any(|architecture| target.starts_with(architecture));
        for function in MODELS {
            let line = result(&binary, function, "", "");
            assert_eq!(line, 0, "{target} {function}");
            if !solver || !explored {
                continue;
            }
            let options = serde_json::from_value(json!({
                "returns": {"eq": 0},
                "stepLimit": 1_000_000,
            }))
            .expect("exploration options");
            let report = symbolic::solve(&binary, function, &options, None).expect("exploration");
            assert!(report.found, "{target} {function}: {report:?}");
            assert_eq!(report.paths, 1, "{target} {function}");
        }
    }
}

/// `mprotect` changes whole pages, also outside unpacking.
#[test]
fn a_program_changes_the_protection_of_its_pages() {
    let source = r#"
int mprotect(void *, unsigned long, int);
int *__errno_location(void);
static _Alignas(65536) char pages[2 * 65536];
int reopened(void) {
    pages[0] = 3;
    if (mprotect(pages, 1, 1)) return 1;
    if (pages[0] != 3) return 2;
    if (mprotect(pages, 65536, 3)) return 3;
    pages[0]++;
    return pages[0] == 4 ? 0 : 4;
}
int written(void) {
    pages[65535] = 1;
    if (mprotect(pages, 65536, 1)) return 1;
    pages[65536] = 1;
    pages[65535] = 2;
    return 0;
}
int hidden(void) { return mprotect(pages, 65536, 0) ? 1 : *(volatile char *)pages; }
int refused(void) {
    if (mprotect(pages + 1, 1, 1) != -1 || *__errno_location() != 22) return 1;
    if (mprotect((void *)0x50000000, 1, 1) != -1 || *__errno_location() != 12) return 2;
    return 0;
}
"#;
    for (target, arguments) in TARGETS {
        let binary = library_caller("protection", source, target, arguments);
        assert_eq!(result(&binary, "reopened", "", ""), 0, "{target}");
        assert_eq!(result(&binary, "refused", "", ""), 0, "{target}");
        for (function, access) in [("written", "write to"), ("hidden", "read from")] {
            let report = execute(&binary, function, json!({}));
            let error = report.error.expect("an access that faults");
            assert!(
                error.contains(&format!("{access} protected mapping")),
                "{target} {function}: {error}"
            );
        }
    }
}

/// A compiler keeps the stack aligned with a push of any register and a pop
/// into another, whatever they hold.
#[test]
fn a_register_without_a_value_is_saved_and_restored() {
    let source = r#"
void free(void *);
int moved(void) {
    free(0);
    __asm__("push %%rax\n\tpop %%rcx" ::: "rcx", "memory");
    return 7;
}
int used(void) {
    int value;
    free(0);
    __asm__("push %%rax\n\tpop %%rcx\n\tadd $1, %%ecx\n\tmov %%ecx, %0" : "=r"(value) :: "rcx", "memory");
    return value;
}
"#;
    let binary = library_caller("restored", source, "x86_64-linux-gnu", &[]);
    assert_eq!(result(&binary, "moved", "", ""), 7);
    assert_eq!(execute(&binary, "used", json!({})).return_value, "unknown");
}
