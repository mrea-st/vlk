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

/// A target's fixture directories, how its reference text is brought to the
/// listing's spelling, and the fewest instructions it must compare.
struct Target {
    directories: &'static [&'static str],
    spelling: fn(Isa, &str) -> String,
    at_least: usize,
}

const TARGETS: [Target; 8] = [
    Target {
        directories: &["mips32", "mips32be"],
        spelling: mips,
        at_least: 10_000,
    },
    Target {
        directories: &["mips64", "mips64be"],
        spelling: mips,
        at_least: 10_000,
    },
    Target {
        directories: &["mips32r6", "mips32r6be", "mips64r6", "mips64r6be"],
        spelling: mips_r6,
        at_least: 20_000,
    },
    Target {
        directories: &["powerpc"],
        spelling: same,
        at_least: 5000,
    },
    Target {
        directories: &["powerpc64"],
        spelling: same,
        at_least: 5000,
    },
    Target {
        directories: &["riscv32"],
        spelling: same,
        at_least: 5000,
    },
    Target {
        directories: &["riscv64"],
        spelling: same,
        at_least: 5000,
    },
    Target {
        directories: &["wasm"],
        spelling: wasm,
        at_least: 5000,
    },
];

fn same(_: Isa, text: &str) -> String {
    text.to_owned()
}

/// The reference names most registers by number; this gives them the names
/// the listing uses.
fn mips(isa: Isa, text: &str) -> String {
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
fn mips_r6(isa: Isa, text: &str) -> String {
    let text = mips(isa, text);
    if let Some(rest) = text.strip_prefix("aui ")
        && let Some((register, immediate)) = rest.split_once(", $zero, ")
    {
        return format!("lui {register}, {immediate}");
    }
    if let Some(rest) = text.strip_prefix("div ")
        && let Some((dividend, divisor)) = rest.split_once(", ")
        && !divisor.contains(',')
    {
        return format!("div {dividend}, {dividend}, {divisor}");
    }
    text
}

/// The reference names the select that takes its type from its operands
/// `f32.select` whatever that type is.
fn wasm(_: Isa, text: &str) -> String {
    match text {
        "f32.select" => "select".to_owned(),
        text => text.to_owned(),
    }
}

/// The reference's instructions by address, without its comments and the
/// symbols it names targets by.
fn reference(path: &Path, isa: Isa, spelling: fn(Isa, &str) -> String) -> BTreeMap<u64, String> {
    let output = Command::new("llvm-objdump")
        .args(["-d", "-z", "--no-show-raw-insn"])
        .arg(path)
        .output()
        .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    assert!(output.status.success(), "{}: {output:?}", path.display());
    let base = if isa == Isa::Wasm32 { WASM_CODE } else { 0 };
    let mut expected = BTreeMap::new();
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
        let text = text.split(" <").next().unwrap_or_default();
        let text = text.split(" #").next().unwrap_or_default().trim_end();
        expected.insert(base + address, spelling(isa, text));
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
            let expected = reference(&path, isa, target.spelling);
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
                    if reference != Some(text) {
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
            "{:?}: {compared} compared",
            target.directories
        );
    }
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
