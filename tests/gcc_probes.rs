//! Optimized code of GCC: local functions with conventions of their own,
//! copies with other parameters, and values split into words. The printed C
//! runs on this host next to its source. GCC for MIPS and PowerPC is not
//! part of the test image; those targets are checked with clang only.

use crate::common;

use std::path::Path;
use std::process::Command;

use vlk::loader::NameSource;
use vlk::service::Binary;

pub struct Target {
    pub name: &'static str,
    /// The names its compiler goes by.
    pub compilers: &'static [&'static str],
    pub flags: &'static [&'static str],
    /// Addresses are 32 bits: what takes one runs only where the host's own
    /// addresses can be that short.
    narrow: bool,
}

impl Target {
    /// The name under which the compiler is installed here.
    pub fn compiler(&self) -> Option<&'static str> {
        self.compilers.iter().copied().find(|compiler| {
            Command::new(compiler)
                .arg("--version")
                .output()
                .is_ok_and(|output| output.status.success())
        })
    }
}

pub const TARGETS: &[Target] = &[
    Target {
        name: "i686",
        compilers: &["i686-w64-mingw32-gcc"],
        flags: &[],
        narrow: true,
    },
    Target {
        name: "arm",
        compilers: &["arm-linux-gnueabihf-gcc", "arm-none-eabi-gcc"],
        flags: ARM,
        narrow: true,
    },
    Target {
        name: "thumb",
        compilers: &["arm-linux-gnueabihf-gcc", "arm-none-eabi-gcc"],
        flags: THUMB,
        narrow: true,
    },
    Target {
        name: "x86_64-windows",
        compilers: &["x86_64-w64-mingw32-gcc"],
        flags: &[],
        narrow: false,
    },
    Target {
        name: "x86_64",
        compilers: &["x86_64-linux-gnu-gcc"],
        flags: &[],
        narrow: false,
    },
    Target {
        name: "aarch64",
        compilers: &["aarch64-linux-gnu-gcc"],
        flags: &[],
        narrow: false,
    },
];

/// What the compilers' own libraries provide on the targets.
const HELPERS: &str = "\
long long __moddi3(long long a, long long b) { return a % b; }
long long __aeabi_ldivmod(long long a, long long b) { return a / b; }
";

const ARM: &[&str] = &["-marm", "-mcpu=cortex-a15", "-mfloat-abi=softfp"];
const THUMB: &[&str] = &["-mthumb", "-mcpu=cortex-a15", "-mfloat-abi=softfp"];

/// Each function with the arguments it is compared for.
const CALLS: &[(&str, &str)] = &[
    ("wide_stdcall", "a, b, c"),
    ("wide_fastcall", "a, b, c"),
    ("wide_between", "a, b, c"),
    ("wide_mixed", "a, b, c, d"),
    ("wide_negated", "a"),
    ("wide_absolute", "a"),
    ("wide_shifts", "a, b"),
    ("calls_one", "a, b"),
    ("calls_five", "a, b, c"),
    ("calls_wide", "a, b"),
    ("calls_split", "a, b, c"),
    ("calls_stacked", "a, b, c, d"),
    ("calls_narrow", "a, b, c"),
    ("calls_unused", "a, b"),
    ("calls_product", "a, b"),
    ("calls_recursive", "a, b"),
    ("narrow_many", "a, b, c, d, a ^ b, a ^ c, b, c, d, a & 1"),
    ("narrow_written", "a, b, c, d, a ^ b, c"),
    ("narrow_compared", "a, b, c, d, a ^ b, c"),
    ("narrow_joined", "a, b, c, d, a ^ b, c"),
    ("remainder_int", "a"),
    ("remainder_wide", "a"),
    ("difference", "a, b"),
    ("difference_scaled", "a, b"),
    ("multiples", "a"),
];

/// The same for those that take or make an address.
const ADDRESSES: &[(&str, &str)] = &[
    ("through_wide", "wide_callback, a, b"),
    ("through_twice", "callback, a, b"),
    ("through_stdcall", "callback_of_three, a, b"),
    ("calls_members", "a, b"),
];

/// Those whose first argument is the structure of function pointers.
const MEMBERS: &[(&str, &str)] = &[("through_member", "a, b"), ("through_wide_member", "a, b")];

/// Those whose first argument is the cells.
const CELLS: &[(&str, &str)] = &[
    ("element", "i"),
    ("element_sum", "i, j"),
    ("element_loop", "i"),
];

/// The same for one that returns nothing.
const STORED: &[(&str, &str)] = &[("element_stored", "i, a")];

/// Cases vlk does not get right: the target, the function and the reason.
/// One that comes right fails the test until its line is removed.
const KNOWN: &[(&str, &str, &str)] = &[];

/// `text` with each whole word that is `from` replaced.
fn renamed(text: &str, from: &str, to: &str) -> String {
    let word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let mut out = String::with_capacity(text.len());
    let mut rest = 0;
    for (at, _) in text.match_indices(from) {
        let end = at + from.len();
        let bytes = text.as_bytes();
        if at >= rest
            && (at == 0 || !word(bytes[at - 1]))
            && bytes.get(end).is_none_or(|byte| !word(*byte))
        {
            out.push_str(&text[rest..at]);
            out.push_str(to);
            rest = end;
        }
    }
    out.push_str(&text[rest..]);
    out
}

/// The name in the source of the symbol `name`: without the prefix and the
/// suffix of a Windows convention, or the suffix of a copy.
fn source_name(name: &str) -> &str {
    let name = name.trim_start_matches(['_', '@']);
    name.split(['@', '.']).next().unwrap_or(name)
}

/// What is wrong with the functions of `object`, one line each.
fn compare(target: &Target, object: &Path) -> Vec<String> {
    let mut binary = Binary::open(object).unwrap_or_else(|error| panic!("{error}"));
    let mut functions: Vec<(u64, String)> = binary
        .functions()
        .into_iter()
        .filter(|function| !function.sources.contains(&NameSource::Plt))
        .filter_map(|function| Some((function.addr, function.name?)))
        .collect();
    functions.sort_unstable();
    let addresses: Vec<u64> = functions.iter().map(|(address, _)| *address).collect();
    let printed = binary
        .decompile_many(&addresses, None)
        .expect("the functions are printed");
    let mut wrong = Vec::new();
    let mut left_out = Vec::new();
    let mut texts = Vec::new();
    for ((_, name), printed) in functions.iter().zip(printed) {
        let printed = printed.unwrap_or_else(|error| panic!("{name}: {error}"));
        // The frame of such a function is not separated from its caller's.
        if printed.code().contains("vlk_entry_stack_pointer") {
            left_out.push(source_name(name));
        } else {
            texts.push((source_name(name), printed));
        }
    }
    let names: Vec<&str> = functions.iter().map(|(_, name)| name.as_str()).collect();
    let known: Vec<&str> = KNOWN
        .iter()
        .filter(|(name, ..)| *name == target.name)
        .map(|(_, function, _)| *function)
        .collect();
    let (expected, ran) = match run(target, object, &names, &texts, &left_out) {
        Ok(ran) => ran,
        // A known function may keep the whole program from compiling.
        Err(errors) => {
            texts.retain(|(name, _)| !known.contains(name));
            left_out.extend(&known);
            match run(target, object, &names, &texts, &left_out) {
                Ok(ran) if !known.is_empty() => {
                    left_out.retain(|name| !known.contains(name));
                    wrong.extend(
                        known
                            .iter()
                            .map(|name| format!("{name}: does not compile: {errors}")),
                    );
                    ran
                }
                _ => {
                    wrong.push(format!("does not compile: {errors}"));
                    return wrong;
                }
            }
        }
    };
    wrong.extend(
        left_out
            .iter()
            .filter(|name| cases().any(|(case, ..)| case == **name))
            .map(|name| format!("{name}: reads the stack pointer")),
    );
    let output = String::from_utf8_lossy(&ran.stdout);
    for (position, name) in expected.iter().enumerate() {
        let right = format!("right {name}");
        let failed = format!("wrong {name} ");
        if output.lines().any(|line| line == right) {
            continue;
        }
        let Some(line) = output.lines().find_map(|line| line.strip_prefix(&failed)) else {
            wrong.push(format!(
                "{name}: ended the program ({}); not run after it: {}",
                ran.status,
                expected[position + 1..].join(", ")
            ));
            break;
        };
        wrong.push(format!("{name}: {line}"));
    }
    wrong
}

/// The functions compared, with their arguments and the macro that compares them.
fn cases() -> impl Iterator<Item = (&'static str, &'static str, &'static str)> {
    [
        (CALLS, "SAME"),
        (ADDRESSES, "SAME"),
        (MEMBERS, "SAME_MEMBERS"),
        (CELLS, "SAME_CELLS"),
        (STORED, "SAME_STORED"),
    ]
    .into_iter()
    .flat_map(|(cases, kind)| {
        cases
            .iter()
            .map(move |(name, arguments)| (*name, *arguments, kind))
    })
}

/// Runs the functions printed as `texts` next to their source, without those
/// `left_out`: the functions compared in order and what came of it, or the errors of
/// the compiler. `names` are the symbols of the object.
fn run(
    target: &Target,
    object: &Path,
    names: &[&str],
    texts: &[(&str, vlk::render::Unit)],
    left_out: &[&str],
) -> Result<(Vec<&'static str>, std::process::Output), String> {
    let mut code = vlk::render::join(texts.iter().map(|(_, unit)| unit));
    for name in names {
        let to = format!("printed_{}", source_name(name));
        code = renamed(&code, &vlk::types::sanitize(name), &to);
    }
    code = code.replace("struct source_", "struct printed_");
    for convention in ["stdcall", "fastcall", "thiscall", "regparm(3)"] {
        code = code.replace(&format!("__attribute__(({convention}))"), "");
    }
    let host_addresses = !target.narrow || cfg!(target_os = "linux");
    if !host_addresses {
        eprintln!(
            "SKIP functions of {} that take addresses: they run on Linux only",
            target.name
        );
    }
    let mut calls = String::new();
    let mut expected = Vec::new();
    for (name, arguments, kind) in cases() {
        let takes_no_address = CALLS.iter().any(|(case, _)| *case == name);
        if !left_out.contains(&name) && (host_addresses || takes_no_address) {
            calls.push_str(&format!("{kind}({name}, {arguments})\n"));
            expected.push(name);
        }
    }
    let directory = object.with_extension("checks");
    std::fs::create_dir_all(&directory).expect("the scratch directory");
    std::fs::write(directory.join("calls.h"), calls).expect("the calls are written");
    let source = directory.join("printed.c");
    let address = if target.narrow {
        "uint32_t"
    } else {
        "uint64_t"
    };
    std::fs::write(
        &source,
        format!(
            "#include <math.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n\
             {code}\n#define CHECKS\n#define ADDRESS {address}\n{}",
            include_str!("gcc_probes.c")
        ),
    )
    .expect("the program is written");
    let helpers = directory.join("helpers.c");
    std::fs::write(&helpers, HELPERS).expect("the helpers are written");
    let program = directory.join("printed");
    let mut command = Command::new(std::env::var("VLK_TEST_CC").unwrap_or("clang".into()));
    command.args(["-w", "-O1", "-fwrapv", "-fno-strict-aliasing"]);
    if cfg!(target_os = "linux") {
        // Addresses of the program then fit in 32 bits.
        command.args(["-no-pie", "-static"]);
    }
    let compiled = command
        .args([&source, &helpers])
        .arg("-lm")
        .arg("-o")
        .arg(&program)
        .output()
        .expect("running the C compiler");
    if !compiled.status.success() {
        return Err(String::from_utf8_lossy(&compiled.stderr).into_owned());
    }
    let ran = Command::new(&program)
        .output()
        .expect("running the compiled checks");
    Ok((expected, ran))
}

#[test]
fn optimized_code_of_gcc_does_what_its_source_does() {
    let scratch = common::scratch("gcc-probes");
    let source = common::root().join("tests/gcc_probes.c");
    let builds: Vec<(&Target, &str)> = TARGETS
        .iter()
        .flat_map(|target| ["-O1", "-O2", "-Os"].map(|level| (target, level)))
        .collect();
    let outcomes = common::in_parallel(&builds, |(target, level)| {
        let object = scratch.join(format!("{}{level}.o", target.name));
        let Some(compiler) = target.compiler() else {
            vlk_base::skip_test(format!("GCC's code for {}: no compiler", target.name));
            return None;
        };
        let built = Command::new(compiler)
            .args(target.flags)
            // A distribution may turn on a check of the stack that the source does
            // not have, against a value only the target's own library holds.
            .args([level, "-g", "-fno-stack-protector", "-c", "-o"])
            .arg(&object)
            .arg(&source)
            .output()
            .expect("the compiler runs");
        assert!(
            built.status.success(),
            "{} {level}: {}",
            target.name,
            String::from_utf8_lossy(&built.stderr)
        );
        Some(compare(target, &object))
    });
    let mut unexpected = String::new();
    let mut unseen: Vec<_> = KNOWN
        .iter()
        .filter(|(name, ..)| {
            let mut built = builds.iter().zip(&outcomes);
            built.any(|((target, _), outcome)| target.name == *name && outcome.is_some())
        })
        .collect();
    for ((target, level), wrong) in builds.iter().zip(outcomes) {
        for line in wrong.into_iter().flatten() {
            let known = KNOWN.iter().find(|(name, function, _)| {
                *name == target.name && line.starts_with(&format!("{function}:"))
            });
            match known {
                Some(known) => unseen.retain(|left| *left != known),
                None => unexpected.push_str(&format!("{} {level} {line}\n", target.name)),
            }
        }
    }
    for (target, function, reason) in unseen {
        unexpected.push_str(&format!(
            "{target} {function} is right now; take it out of KNOWN: {reason}\n"
        ));
    }
    assert!(unexpected.is_empty(), "{unexpected}");
}

/// The startup code of the C library takes the address of `main` and calls nothing itself,
/// which does not show that nobody reads what `main` returns.
#[test]
fn main_returns_the_result_of_its_last_call_in_a_linked_program() {
    let scratch = common::scratch("linked-main");
    let source = scratch.join("main.c");
    std::fs::write(
        &source,
        "__attribute__((noipa)) unsigned next(unsigned x) { return x + 1; }\n\
         __attribute__((noipa)) unsigned forward(unsigned x) { return next(x); }\n\
         int main(void) { return forward(1); }\n",
    )
    .expect("the source is written");
    let mut targets = vec![
        ("aarch64-linux-gnu-gcc", &[][..]),
        ("arm-linux-gnueabihf-gcc", &[]),
        ("x86_64-linux-gnu-gcc", &[]),
    ];
    // Only the compiler of an x86-64 host has the libraries of both widths.
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        targets.push(("x86_64-linux-gnu-gcc", &["-m32"]));
    }
    for (compiler, flags) in targets {
        if !common::tool_available(compiler, "a program linked with the C library") {
            continue;
        }
        let program = scratch.join("program");
        let linked = Command::new(compiler)
            .args(["-O2", "-fPIE", "-pie"])
            .args(flags)
            .arg(&source)
            .arg("-o")
            .arg(&program)
            .output()
            .expect("the compiler runs");
        assert!(linked.status.success(), "{compiler} {flags:?}: {linked:?}");
        let mut binary = Binary::open(&program).expect("the program");
        let code = common::printed(&mut binary, "main");
        assert!(
            code.contains("return forward(1);"),
            "{compiler} {flags:?}: {code}"
        );
    }
}
