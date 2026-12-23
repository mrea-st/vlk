//! The listing of every fixture of each target, instruction by instruction,
//! against the one the toolchain's disassembler prints: the only check of
//! decoded text and operand order that does not come from the decoder itself.
//! Skipped without that tool.

use crate::common;

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

use vlk::service::Binary;
use vlk::target::Isa;

/// Where a WebAssembly module's code section lies: the disassembler gives an
/// instruction's offset in the file, and the listing that offset past this.
const WASM_CODE: u64 = 1 << 32;

const MIPS32_NAMES: [&str; 32] = [
    "zero", "at", "v0", "v1", "a0", "a1", "a2", "a3", "t0", "t1", "t2", "t3", "t4", "t5", "t6",
    "t7", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t9", "k0", "k1", "gp", "sp", "fp",
    "ra",
];
const MIPS64_NAMES: [&str; 32] = [
    "zero", "at", "v0", "v1", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "t0", "t1", "t2",
    "t3", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "t8", "t9", "k0", "k1", "gp", "sp", "fp",
    "ra",
];

/// A target's fixtures, by the start of their path and a part of their name,
/// whether a line of the listing (address and text) and the reference's text
/// name one instruction, and the fewest instructions it must compare.
struct Target {
    directories: &'static [&'static str],
    named: &'static str,
    agree: fn(Isa, (u64, &str), &str) -> bool,
    at_least: usize,
}

const TARGETS: [Target; 15] = [
    Target {
        directories: &["i386"],
        named: "",
        agree: x86,
        at_least: 5000,
    },
    Target {
        directories: &["mips32", "mips32be"],
        named: "",
        agree: mips,
        at_least: 10_000,
    },
    Target {
        directories: &["mips64", "mips64be"],
        named: "",
        agree: mips,
        at_least: 10_000,
    },
    Target {
        directories: &["mips32r6", "mips32r6be", "mips64r6", "mips64r6be"],
        named: "",
        agree: mips_r6,
        at_least: 20_000,
    },
    Target {
        directories: &["powerpc"],
        named: "",
        agree: same,
        at_least: 5000,
    },
    Target {
        directories: &["powerpc64"],
        named: "",
        agree: same,
        at_least: 5000,
    },
    Target {
        directories: &["riscv32"],
        named: "",
        agree: same,
        at_least: 5000,
    },
    Target {
        directories: &["riscv64"],
        named: "",
        agree: same,
        at_least: 5000,
    },
    Target {
        directories: &["wasm"],
        named: "",
        agree: wasm,
        at_least: 5000,
    },
    Target {
        directories: &["metrics"],
        named: ".x86_64.",
        agree: x86,
        at_least: 8000,
    },
    Target {
        directories: &["metrics"],
        named: ".win64.",
        agree: x86,
        at_least: 8000,
    },
    Target {
        directories: &["metrics"],
        named: ".i386.",
        agree: x86,
        at_least: 400,
    },
    Target {
        directories: &["rust_demo"],
        named: "",
        agree: x86,
        at_least: 7000,
    },
    Target {
        directories: &["metrics"],
        named: ".aarch64.",
        agree: aarch64,
        at_least: 8000,
    },
    Target {
        directories: &["go_probe_arm64"],
        named: "",
        agree: aarch64,
        at_least: 2000,
    },
];

fn same(_: Isa, (_, listed): (u64, &str), reference: &str) -> bool {
    listed == reference
}

/// The reference names most registers by number; this gives them the names
/// the listing uses.
fn mips(isa: Isa, (_, listed): (u64, &str), reference: &str) -> bool {
    listed == mips_names(isa, reference)
}

fn mips_names(isa: Isa, text: &str) -> String {
    let names = if isa == Isa::Mips64 {
        &MIPS64_NAMES
    } else {
        &MIPS32_NAMES
    };
    let mut named = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('$') {
        named.push_str(&rest[..=at]);
        rest = &rest[at + 1..];
        let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
        if let Ok(number) = digits.parse::<usize>() {
            named.push_str(names[number & 31]);
            rest = &rest[digits.len()..];
        }
    }
    named.push_str(rest);
    named
}

/// Release 6 as release 2, except that the reference prints `lui` as `aui`
/// from zero, and a division whose destination is its dividend with two
/// operands.
fn mips_r6(isa: Isa, (_, listed): (u64, &str), reference: &str) -> bool {
    let text = mips_names(isa, reference);
    if let Some(rest) = text.strip_prefix("aui ")
        && let Some((register, immediate)) = rest.split_once(", $zero, ")
    {
        return listed == format!("lui {register}, {immediate}");
    }
    if let Some(rest) = text.strip_prefix("div ")
        && let Some((dividend, divisor)) = rest.split_once(", ")
        && !divisor.contains(',')
    {
        return listed == format!("div {dividend}, {dividend}, {divisor}");
    }
    listed == text
}

/// The reference names the select that takes its type from its operands
/// `f32.select` whatever that type is.
fn wasm(_: Isa, (_, listed): (u64, &str), reference: &str) -> bool {
    listed == reference || (listed == "select" && reference == "f32.select")
}

/// The text with its numbers taken out: signs, `0x`, a final `h` and spaces
/// around operators are spelling, and so is the case.
fn numbers_apart(text: &str) -> (String, Vec<i128>) {
    let text = text
        .to_lowercase()
        .replace(" + ", "+")
        .replace(" - ", "-")
        .replace(", ", ",")
        .replace('#', "");
    let word = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '.');
    let mut form = String::new();
    let mut numbers = Vec::new();
    let mut rest = text.as_str();
    while let Some(first) = rest.chars().next() {
        let length = rest.find(|c| !word(c)).unwrap_or(rest.len()).max(1);
        let (token, after) = rest.split_at(length);
        rest = after;
        let number = if !first.is_ascii_digit() {
            None
        } else if let Some(digits) = token.strip_prefix("0x") {
            i128::from_str_radix(digits, 16).ok()
        } else if let Some(digits) = token.strip_suffix('h') {
            i128::from_str_radix(digits, 16).ok()
        } else {
            token.parse().ok()
        };
        let Some(number) = number else {
            // Of a fraction the reference writes every digit.
            match token.parse::<f64>() {
                Ok(fraction) if first.is_ascii_digit() => form.push_str(&fraction.to_string()),
                _ => form.push_str(token),
            }
            continue;
        };
        let negative = form.ends_with('-');
        if negative || form.ends_with('+') {
            form.pop();
        }
        numbers.push(if negative { -number } else { number });
        form.push('#');
    }
    (form, numbers)
}

/// Equal but for spelling, where a negative number may be given by its bits.
fn same_values(listed: &str, reference: &str) -> bool {
    let (listed, listed_numbers) = numbers_apart(listed);
    let (reference, reference_numbers) = numbers_apart(reference);
    listed == reference
        && listed_numbers
            .iter()
            .zip(&reference_numbers)
            .all(|(listed, reference)| {
                listed == reference
                    || (*reference < 0
                        && [8, 16, 32, 64]
                            .iter()
                            .any(|bits| *listed == reference + (1 << bits)))
            })
}

/// The listing gives a branch by its distance, `adrp` by that of its page, and
/// a move of an immediate always as `mov`. It gives system registers by their
/// encoding, says where its decoder has no name, and shows data as `udf`.
fn aarch64(_: Isa, (addr, listed): (u64, &str), reference: &str) -> bool {
    if listed.starts_with("(undecodable: incomplete")
        || (reference == "<unknown>"
            && (listed.starts_with("(undecodable") || listed.starts_with("udf ")))
        || (listed == "sys #0x3, c7, c4, #0x1, x0" && reference == "dc zva, x0")
    {
        return true;
    }
    let mut listed = listed.to_owned();
    if let Some((before, distance)) = listed.split_once('$') {
        let from = if before.starts_with("adrp") {
            addr & !0xfff
        } else {
            addr
        };
        let (sign, digits) = distance.split_at(1);
        let distance = u64::from_str_radix(digits.trim_start_matches("0x"), 16)
            .unwrap_or_else(|error| panic!("{distance}: {error}"));
        let target = if sign == "-" {
            from.wrapping_sub(distance)
        } else {
            from.wrapping_add(distance)
        };
        listed = format!("{before}{target:#x}");
    }
    let mut reference = reference
        .replace("{ ", "{")
        .replace(" }", "}")
        .replace("DCZID_EL0", "s3_3_c0_c0_7")
        .replace("NZCV", "s3_3_c4_c2_0")
        .replace("FPSR", "s3_3_c4_c4_1");
    if let Some(operands) = reference.strip_prefix("orr ") {
        for zero in ["xzr, ", "wzr, "] {
            if let Some((register, value)) = operands.split_once(zero) {
                reference = format!("mov {register}{value}");
                break;
            }
        }
    }
    same_values(&listed, &reference)
}

/// The listing leaves out the size of an operand where a register gives it and
/// the segment of an address without a base, names one instruction differently
/// (`mov` for `movabs`), and has a repeated operand once.
fn x86(isa: Isa, (_, listed): (u64, &str), reference: &str) -> bool {
    let mut listed = listed
        .replace("short ", "")
        .replace("near ptr ", "")
        .replace("ds:[", "[")
        .to_lowercase();
    let mut reference = reference.replace("movabs ", "mov ").to_lowercase();
    // 64-bit code ignores the prefix.
    if isa == Isa::X86_64 {
        reference = reference.replace("cs:[", "[");
    }
    match (listed.as_str(), reference.as_str()) {
        ("int 3", "int3") | ("xchg ax,ax", "nop") | ("(bad)", "<unknown>") => return true,
        _ => {}
    }
    for scale in ["2", "4", "8"] {
        // `2*rax` of the reference is `rax*2` in the listing.
        while let Some(at) = reference.find(&format!("{scale}*")) {
            let start = reference[..at].strip_suffix("0x").map_or(at, str::len);
            let register = &reference[at + 2..];
            let end = register
                .find(|c: char| !c.is_ascii_alphanumeric())
                .unwrap_or(register.len());
            reference = format!(
                "{}{}@{scale}{}",
                &reference[..start],
                &register[..end],
                &register[end..]
            );
        }
        listed = listed.replace(&format!("*{scale}"), &format!("@{scale}"));
    }
    if !listed.contains(" ptr ") {
        // The names of the other sizes end in one of these.
        for size in ["byte ptr ", "word ptr "] {
            while let Some(at) = reference.find(size) {
                let start = reference[..at]
                    .rfind(|c: char| !c.is_ascii_alphabetic())
                    .map_or(0, |before| before + 1);
                reference.replace_range(start..at + size.len(), "");
            }
        }
    }
    let (opcode, operands) = reference.split_once(' ').unwrap_or((&reference, ""));
    let operands: Vec<&str> = operands.split(", ").collect();
    let alternative = match (opcode, operands.as_slice()) {
        ("shl" | "shr" | "sar" | "rol" | "ror" | "rcl" | "rcr", [value]) => {
            format!("{opcode} {value}, 1")
        }
        ("imul", [result, value, factor]) if result == value => {
            format!("imul {result}, {factor}")
        }
        ("xchg", [left, right]) => format!("xchg {right}, {left}"),
        // The operands of a string instruction are fixed.
        ("rep" | "repe" | "repne", _) => {
            let name = operands[0].split(' ').next().unwrap_or_default();
            format!("{opcode} {name}")
        }
        _ => String::new(),
    };
    same_values(&listed, &reference) || same_values(&listed, &alternative)
}

/// The reference's instructions by address, without its comments and the
/// symbols it names targets by.
fn reference(path: &Path, isa: Isa) -> BTreeMap<u64, String> {
    let output = Command::new("llvm-objdump")
        .args(["-d", "-z", "--no-show-raw-insn", "--x86-asm-syntax=intel"])
        .arg(path)
        .output()
        .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    assert!(output.status.success(), "{}: {output:?}", path.display());
    let base = if isa == Isa::Wasm32 { WASM_CODE } else { 0 };
    let comment = match isa {
        Isa::AArch64 => " //",
        _ => " # ",
    };
    let mut expected = BTreeMap::new();
    // A lock prefix has a line of its own.
    let mut prefix = None;
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        let fields: Vec<&str> = line.split('\t').collect();
        let Some((address, _)) = fields[0].split_once(':') else {
            continue;
        };
        let Ok(address) = u64::from_str_radix(address.trim(), 16) else {
            continue;
        };
        let text = fields[1..]
            .iter()
            .map(|field| field.trim())
            .filter(|field| !field.is_empty())
            .collect::<Vec<_>>()
            .join(" ");
        if text.is_empty() {
            continue;
        }
        let (text, note) = text.split_once(comment).unwrap_or((&text, ""));
        let text = text.split(" <").next().unwrap_or_default().trim_end();
        if text == "lock" {
            prefix = Some(address);
            continue;
        }
        let mut text = text.to_owned();
        // The comment gives the address that a distance from the program counter means.
        if let Some(at) = text.find("[rip ")
            && let Some(end) = text[at..].find(']')
        {
            let target = note.split_whitespace().next().unwrap_or_default();
            text.replace_range(at + 1..at + end, target);
        }
        let address = match prefix.take() {
            Some(start) => {
                text.insert_str(0, "lock ");
                start
            }
            None => address,
        };
        expected.insert(base + address, text);
    }
    expected
}

#[test]
fn listings_match_the_toolchain_disassembler() {
    let available = Command::new("llvm-objdump")
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success());
    if !available {
        vlk_base::skip_test("the listing comparison: no disassembler on PATH");
        return;
    }
    let fixtures = common::fixtures();
    let mut differences = Vec::new();
    for target in &TARGETS {
        let mut compared = 0;
        for fixture in fixtures.iter().filter(|fixture| {
            target
                .directories
                .iter()
                .any(|directory| fixture.starts_with(directory))
                && fixture.to_string_lossy().contains(target.named)
        }) {
            let name = fixture.to_string_lossy();
            // The reference shows an object's code before relocation, and
            // cannot read a module without a name section.
            if name.ends_with(".o") || (name.starts_with("wasm") && name.contains("stripped")) {
                continue;
            }
            let path = common::fixtures_dir().join(fixture);
            let binary = Binary::open(&path).unwrap_or_else(|error| panic!("{name}: {error}"));
            let isa = binary.image().isa;
            let expected = reference(&path, isa);
            // A module's imported functions have no code in it.
            let functions = binary
                .image()
                .functions
                .values()
                .filter(|function| binary.image().section_at(function.addr).is_some());
            for function in functions {
                let size = function.size.expect("a function's size");
                let lines =
                    vlk::disasm::listing(binary.image(), function.addr, size, usize::MAX, &[])
                        .unwrap_or_else(|error| panic!("{name}: {error}"));
                assert!(!lines.is_empty(), "{name} {:#x}", function.addr);
                for line in lines {
                    if line.instruction.starts_with(".local") {
                        continue;
                    }
                    // The reference leaves out the type of an indirect call.
                    let text = line.instruction.split(" (type").next().unwrap_or_default();
                    let reference = expected.get(&line.addr).map(String::as_str);
                    // It names no instruction for the word zero that pads code.
                    let reference = match reference {
                        Some("<unknown>") if text == ".long 0x0" => Some(text),
                        reference => reference,
                    };
                    if !reference
                        .is_some_and(|reference| (target.agree)(isa, (line.addr, text), reference))
                    {
                        differences.push(format!(
                            "{name} at {:#x}: {text} against {reference:?}",
                            line.addr
                        ));
                    }
                    compared += 1;
                }
            }
        }
        assert!(
            compared > target.at_least,
            "{:?} {}: {compared} compared",
            target.directories,
            target.named
        );
    }
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
