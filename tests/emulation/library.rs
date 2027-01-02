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

/// A program that calls a function of a library and uses its address too has a slot of the
/// linkage table for the call and one of the offset table for the address.
#[test]
fn an_import_with_two_slots_is_called() {
    let source = r"
unsigned long strlen(const char *);
unsigned long (*volatile kept)(const char *);
int both(const char *text) { kept = strlen; return strlen(text) + 10; }
";
    for (target, arguments) in TARGETS {
        let binary = library_caller("two-slots", source, target, arguments);
        assert_eq!(result(&binary, "both", "four", ""), 14, "{target}");
    }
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

const BIG_ENDIAN: [(&str, &[&str]); 4] = [
    ("mips-linux-gnu", &["-march=mips32r2"]),
    ("mips64-linux-gnuabi64", &["-march=mips64r2"]),
    ("powerpc-linux-gnu", &[]),
    ("powerpc64-linux-gnu", &["-mabi=elfv2"]),
];

/// The high word comes first, and where registers are paired it is in the
/// first of a pair.
#[test]
fn a_big_endian_target_passes_a_long_long_high_word_first() {
    let source = r#"
int sprintf(char *, const char *, ...);
int strcmp(const char *, const char *);
int wide(char *text) {
    sprintf(text, "%lld %d %llx", 1LL, 7, 0x123456789abcdef0LL);
    return strcmp(text, "1 7 123456789abcdef0");
}
"#;
    for (target, arguments) in BIG_ENDIAN {
        let binary = library_caller("big-pairs", source, target, arguments);
        assert_eq!(result(&binary, "wide", &" ".repeat(64), ""), 0, "{target}");
    }
}

#[test]
fn a_big_endian_list_holds_an_int_at_the_end_of_its_slot() {
    let source = r#"
int vsprintf(char *, const char *, __builtin_va_list);
int strcmp(const char *, const char *);
static void print(char *text, const char *format, ...) {
    __builtin_va_list list;
    __builtin_va_start(list, format);
    vsprintf(text, format, list);
    __builtin_va_end(list);
}
int listed(char *text) {
    print(text, "%d %lld %x", 5, 1LL << 40, 0xabcu);
    return strcmp(text, "5 1099511627776 abc");
}
"#;
    // The list of 32-bit PowerPC is not modeled.
    for (target, arguments) in BIG_ENDIAN
        .into_iter()
        .filter(|(target, _)| *target != "powerpc-linux-gnu")
    {
        let binary = library_caller("big-lists", source, target, arguments);
        assert_eq!(
            result(&binary, "listed", &" ".repeat(64), ""),
            0,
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

/// The functions that C23 headers name read the prefix `0b`, the ones of the
/// standards before do not.
#[test]
fn the_functions_of_c23_read_binary_numbers() {
    let source = r#"
long __isoc23_strtol(const char *, char **, int);
long strtol(const char *, char **, int);
int __isoc23_sscanf(const char *, const char *, ...);
int sscanf(const char *, const char *, ...);
int any(const char *text) { char *end; long value = __isoc23_strtol(text, &end, 0); return value * 100 + (end - text); }
int two(const char *text) { char *end; long value = __isoc23_strtol(text, &end, 2); return value * 100 + (end - text); }
int older(const char *text) { char *end; long value = strtol(text, &end, 0); return value * 100 + (end - text); }
int scanned(const char *text) { int value = 9; __isoc23_sscanf(text, "%i", &value); return value; }
int scanned_older(const char *text) { int value = 9; sscanf(text, "%i", &value); return value; }
"#;
    let (target, arguments) = TARGETS[0];
    let binary = library_caller("binary-prefix", source, target, arguments);
    for (function, text, expected) in [
        ("any", "0b1012", 505),
        ("any", "0B11", 304),
        ("any", "0b2", 1),
        ("any", "0x1f", 3104),
        ("any", "017", 1503),
        ("two", "0b101", 505),
        ("two", "101", 503),
        ("older", "0b101", 1),
        ("scanned", "0b101", 5),
        ("scanned_older", "0b101", 0),
    ] {
        assert_eq!(
            result(&binary, function, text, ""),
            expected,
            "{function} {text}"
        );
    }
}

const MODELS: [&str; 20] = [
    "memory_functions",
    "search_functions",
    "comparison_functions",
    "copy_functions",
    "character_functions",
    "allocation_functions",
    "integer_functions",
    "print_functions",
    "scan_functions",
    "file_functions",
    "thread_functions",
    "fraction_functions",
    "fraction_text_functions",
    "text_functions",
    "locale_functions",
    "stored_functions",
    "wide_functions",
    "error_functions",
    "signal_functions",
    "segment_functions",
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
        let wide = vlk::arch::pointer_bits(binary.image().isa) == 64;
        for function in MODELS {
            if function == "fraction_functions" && !wide {
                continue;
            }
            // The relocations of this target that have no addend are not read.
            if function == "stored_functions" && target.starts_with("mips64el") {
                continue;
            }
            // Its structure has another order there.
            if function == "signal_functions" && target.starts_with("mips") {
                continue;
            }
            let line = result(&binary, function, "", "");
            assert_eq!(line, 0, "{target} {function}");
            if !solver || !explored || function == "segment_functions" {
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

/// A text that a search finds for a fraction is read as that fraction.
#[test]
fn the_text_of_a_fraction_is_found() {
    if !common::solver_available("library models") {
        return;
    }
    let source = "double atof(const char *);\n\
         int matches(const char *text) { double value = atof(text); \
         return value > 2.2 && value < 2.4; }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let binary = library_caller("fraction", source, target, &[]);
        let options = serde_json::from_value(json!({
            "argumentValues": ["0x10000000"],
            "memory": [{"address": "0x10000000", "size": 3}],
            "returns": {"eq": 1},
        }))
        .expect("exploration options");
        let report = symbolic::solve(&binary, "matches", &options, None).expect("exploration");
        assert!(report.found, "{target}: {report:?}");
        let found = report.inputs.expect("the inputs found");
        let text: Vec<u8> = (found.memory.into_values())
            .take_while(|byte| *byte != 0)
            .collect();
        let text = String::from_utf8(text).expect("a number");
        assert_eq!(result(&binary, "matches", &text, ""), 1, "{target}: {text}");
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

/// MIPS and PowerPC say in a register of its own that a system call failed,
/// and give the error number as it is; elsewhere it is given negated.
#[test]
fn a_failed_system_call_is_told_as_the_kernel_tells_it() {
    let source = r#"
static long protect(char *address, long length) {
#if defined(__mips__)
    register long number __asm__("$2") = sizeof(long) == 8 ? 5010 : 4125;
    register long first __asm__("$4") = (long)address;
    register long second __asm__("$5") = length;
    register long third __asm__("$6") = 1;
    register long failed __asm__("$7");
    __asm__ volatile("syscall" : "+r"(number), "=r"(failed) : "r"(first), "r"(second), "r"(third)
                     : "$1", "$3", "$8", "$9", "$10", "$11", "$12", "$13", "$14", "$15", "$24", "$25", "memory");
    return failed == 1 ? 1000 + number : failed == 0 ? number : -1;
#elif defined(__powerpc__)
    register long number __asm__("r0") = 125;
    register long first __asm__("r3") = (long)address;
    register long second __asm__("r4") = length;
    register long third __asm__("r5") = 1;
    __asm__ volatile("sc\n\tbns 1f\n\taddi 3, 3, 1000\n1:" : "+r"(first), "+r"(number), "+r"(second), "+r"(third)
                     :: "r6", "r7", "r8", "r9", "r10", "r11", "r12", "cr0", "memory");
    return first;
#else
    long number = 10;
    __asm__ volatile("syscall" : "+a"(number) : "D"(address), "S"(length), "d"(1L) : "rcx", "r11", "memory");
    return number < 0 ? 1000 - number : number;
#endif
}
int refused(char *text) { return (int)protect(text + 1, 1); }
int accepted(char *text) { return (int)protect(text, 0); }
"#;
    let (x86, _) = TARGETS.split_at(1);
    let little = ["mipsel-linux-gnu", "powerpc64le-linux-gnu"];
    for &(target, arguments) in x86
        .iter()
        .chain(TARGETS.iter().filter(|(target, _)| little.contains(target)))
        .chain(&BIG_ENDIAN)
    {
        let binary = library_caller("system-call", source, target, arguments);
        assert_eq!(result(&binary, "refused", "", ""), 1022, "{target}");
        assert_eq!(result(&binary, "accepted", "", ""), 0, "{target}");
    }
}

/// Functions that end in jumps to each other use no more stack however often
/// they do, as a function does with a part placed elsewhere.
#[test]
fn jumps_between_functions_do_not_count_as_calls() {
    let source = r#"
__asm__(".text\n"
        ".globl bounced\n.type bounced, @function\n"
        "bounced: mov $1000, %eax\n\tjmp first\n.size bounced, . - bounced\n"
        ".type first, @function\n"
        "first: sub $1, %eax\n\tjnz second\n\tmov $7, %eax\n\tret\n.size first, . - first\n"
        ".type second, @function\n"
        "second: jmp first\n.size second, . - second\n");
"#;
    let binary = library_caller("jumps", source, "x86_64-linux-gnu", &[]);
    assert_eq!(result(&binary, "bounced", "", ""), 7);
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
