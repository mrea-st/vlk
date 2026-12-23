//! Divisions by constants in the optimized code of clang and GCC for each target: the
//! printed C divides by the constant of the source, and gives what the source does.

use crate::{abi_probes, common, gcc_probes};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use vlk::loader::NameSource;
use vlk::service::Binary;

struct Division {
    bits: u32,
    signed: bool,
    divisor: i128,
}

impl Division {
    fn name(&self) -> String {
        format!(
            "{}{}_{}{}",
            if self.signed { "i" } else { "u" },
            self.bits,
            if self.divisor < 0 { "m" } else { "" },
            self.divisor.unsigned_abs()
        )
    }

    fn ty(&self) -> String {
        let sign = if self.signed { "" } else { "u" };
        format!("{sign}int{}_t", self.bits)
    }

    /// Whether the machine code is more than a shift or a mask.
    fn told(&self) -> bool {
        self.signed || !self.divisor.unsigned_abs().is_power_of_two()
    }
}

/// Every form of a quotient and a remainder: alone, together, and read beside the value
/// they are of.
const FORMS: [(&str, &str, &str); 4] = [
    ("quotient", "x / D", "/"),
    ("remainder", "x % D", "%"),
    ("both", "x / D + x % D * 7", "/%"),
    ("beside", "x % D + x", "%"),
];

fn divisions(widest: u32) -> Vec<Division> {
    let mut divisions = Vec::new();
    for bits in [8u32, 16, 32, 64]
        .into_iter()
        .filter(|bits| *bits <= widest)
    {
        for signed in [false, true] {
            let top = (1i128 << (bits - u32::from(signed))) - 1;
            let mut divisors: BTreeSet<i128> = (2..=17).collect();
            divisors.extend([19, 21, 24, 28, 31, 33, 60, 100, 125, 127, 255, 256, 641]);
            divisors.extend([
                1000, 3600, 10_000, 65_535, 65_537, 86_400, 1_000_000, 1_000_003,
            ]);
            divisors.extend([
                1_000_000_000,
                1 << 31,
                (1 << 32) - 1,
                1 << 32,
                1_000_000_000_000,
            ]);
            divisors.extend([top / 3, top / 2 + 1, top - 1, top]);
            divisors.retain(|divisor| (2..=top).contains(divisor));
            for divisor in divisors {
                divisions.push(Division {
                    bits,
                    signed,
                    divisor,
                });
                if signed {
                    divisions.push(Division {
                        bits,
                        signed,
                        divisor: -divisor,
                    });
                }
            }
        }
    }
    divisions
}

fn source(divisions: &[Division]) -> String {
    let mut source = String::from("#include <stdint.h>\n");
    for division in divisions {
        let (name, ty) = (division.name(), division.ty());
        let divisor = match (division.bits, division.signed) {
            (64, true) => format!("INT64_C({})", division.divisor),
            (64, false) => format!("UINT64_C({})", division.divisor),
            (_, true) => format!("({})", division.divisor),
            (_, false) => format!("{}u", division.divisor),
        };
        for (form, value, _) in FORMS {
            let value = value.replace('D', &divisor);
            writeln!(source, "{ty} {form}_{name}({ty} x) {{ return {value}; }}")
                .expect("writing to a String");
        }
    }
    source
}

/// Whether `code` has a division `operator` by `divisor` or its negative: `-(x / 2)` and
/// `x / -2` are the same code, and a remainder has the sign of its dividend. The printed
/// functions are run too, which tells a wrong sign.
fn divides(code: &str, operator: char, divisor: i128, bits: u32) -> bool {
    code.match_indices(operator).any(|(at, _)| {
        let mut rest = code[at + 1..].trim_start();
        while let Some(cast) = rest.strip_prefix('(') {
            rest = match cast.split_once(')') {
                Some((ty, after)) if ty.ends_with("_t") => after,
                _ => cast,
            };
        }
        let negative = rest.starts_with('-');
        let rest = rest.trim_start_matches('-');
        let end = rest
            .find(|byte: char| !byte.is_ascii_alphanumeric())
            .unwrap_or(rest.len());
        let number = rest[..end].trim_end_matches(['u', 'U', 'l', 'L']);
        let value = match number.strip_prefix("0x") {
            Some(digits) => i128::from_str_radix(digits, 16),
            None => number.parse(),
        };
        value.is_ok_and(|value| {
            let value = if negative { -value } else { value };
            let wrapped = value - (1 << bits.max(32));
            [value, wrapped]
                .iter()
                .any(|value| value.unsigned_abs() == divisor.unsigned_abs())
        })
    })
}

#[derive(Default)]
struct Outcome {
    /// Functions not found, and printed code that does not compile or gives another value.
    wrong: Vec<String>,
    /// Functions printed without the division, which are right.
    missed: Vec<String>,
}

/// The functions printed without their division, by compiler and level, on x86-64 Linux.
fn missed_before() -> BTreeMap<String, usize> {
    let path = common::root().join("tests/divisions_missed.tsv");
    std::fs::read_to_string(path)
        .expect("read the missed divisions")
        .lines()
        .skip(1)
        .map(|line| {
            let (build, count) = line.rsplit_once('\t').expect("a build and a count");
            (build.to_owned(), count.parse().expect("a count"))
        })
        .collect()
}

/// The builds with another number of missed divisions than `before`.
fn changed(before: &BTreeMap<String, usize>, missed: &BTreeMap<String, usize>) -> Vec<String> {
    missed
        .iter()
        .filter_map(|(build, count)| match before.get(build) {
            Some(recorded) if count > recorded => {
                Some(format!("{build}: {count} missed, {recorded} before"))
            }
            Some(recorded) if count < recorded => Some(format!(
                "{build}: {count} missed, record it in place of {recorded}"
            )),
            None => Some(format!("{build}: {count} missed, none recorded")),
            _ => None,
        })
        .collect()
}

#[test]
fn a_changed_number_of_missed_divisions_is_reported() {
    let counts = |counts: &[(&str, usize)]| {
        counts
            .iter()
            .map(|(build, count)| ((*build).to_owned(), *count))
            .collect()
    };
    let before = counts(&[("more", 1), ("fewer", 2), ("same", 3), ("not built", 4)]);
    let missed = counts(&[("more", 2), ("fewer", 1), ("same", 3), ("new", 0)]);
    assert_eq!(
        changed(&before, &missed),
        [
            "fewer: 1 missed, record it in place of 2",
            "more: 2 missed, 1 before",
            "new: 0 missed, none recorded",
        ]
    );
}

fn compare(object: &Path, divisions: &[Division]) -> Outcome {
    let mut binary = Binary::open(object).unwrap_or_else(|error| panic!("{error}"));
    let functions: Vec<(u64, String)> = binary
        .functions()
        .into_iter()
        .filter(|function| !function.sources.contains(&NameSource::Plt))
        .filter_map(|function| Some((function.addr, function.name?)))
        .collect();
    let addresses: Vec<u64> = functions.iter().map(|(address, _)| *address).collect();
    let units: Vec<_> = binary
        .decompile_many(&addresses, None)
        .expect("the functions are printed")
        .into_iter()
        .zip(&functions)
        .map(|(unit, (_, name))| unit.unwrap_or_else(|error| panic!("{name}: {error}")))
        .collect();
    let printed: std::collections::HashMap<&str, String> = functions
        .iter()
        .map(|(_, name)| name.trim_start_matches('_'))
        .zip(units.iter().map(vlk::render::Unit::code))
        .collect();
    let Outcome {
        mut wrong,
        mut missed,
    } = Outcome::default();
    // One function for each: a compiler takes longer than in proportion to the size of one.
    let (mut checks, mut calls) = (String::new(), String::new());
    for division in divisions {
        let name = division.name();
        for (form, _, operators) in FORMS {
            let function = format!("{form}_{name}");
            let Some(code) = printed.get(function.as_str()) else {
                wrong.push(format!("{function}: not found"));
                continue;
            };
            let body = code.split_once('{').map_or("", |(_, body)| body);
            if division.told()
                && !operators
                    .chars()
                    .all(|operator| divides(body, operator, division.divisor, division.bits))
            {
                missed.push(format!(
                    "{function}: no division by {}\n{code}",
                    division.divisor
                ));
            }
            writeln!(
                checks,
                "__attribute__((noinline)) static void check_{function}(void) {{\n    \
                 for (int i = 0; i < 64; i++) {{ {ty} x = ({ty})value(i, {divisor}); \
                 if (({ty}){function}(x) != ({ty})source_{function}(x)) \
                 {{ printf(\"{function} %llx\\n\", (unsigned long long)x); failed = 1; break; }} }}\n}}",
                ty = division.ty(),
                divisor = division.divisor.unsigned_abs(),
            )
            .expect("writing to a String");
            writeln!(calls, "    check_{function}();").expect("writing to a String");
        }
    }
    let mut renamed = source(divisions);
    for (form, ..) in FORMS {
        renamed = renamed.replace(&format!(" {form}_"), &format!(" source_{form}_"));
    }
    let mut code = vlk::render::join(&units);
    for (_, name) in &functions {
        if let Some(plain) = name.strip_prefix('_') {
            code = code.replace(&format!("{name}("), &format!("{plain}("));
        }
    }
    let program = object.with_extension("printed.c");
    std::fs::write(
        &program,
        format!(
            "#include <stdint.h>\n#include <stdio.h>\n{renamed}\n{code}\n{VALUES}\n\
             static int failed = 0;\n{checks}int main(void) {{\n{calls}    return failed;\n}}\n",
        ),
    )
    .expect("the program is written");
    if let Err(error) = common::compiler::compile_and_run(&program) {
        wrong.push(format!("{}: {error}", program.display()));
    }
    Outcome { wrong, missed }
}

/// Dividends at the ends of each range and around multiples of the divisor.
const VALUES: &str = "\
static uint64_t value(int i, uint64_t d) {
    static const uint64_t ends[] = {0, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff,
        0x80000000, 0xffffffff, INT64_MAX, (uint64_t)INT64_MAX + 1, UINT64_MAX};
    static uint64_t state = 0x9e3779b97f4a7c15;
    if (i < 13) return ends[i];
    if (i < 28) return d * (uint64_t)((i - 13) / 3) + (uint64_t)((i - 13) % 3) - 1;
    if (i < 40) return UINT64_MAX / d * d - (uint64_t)(i - 28) / 3 * d + (uint64_t)(i % 3) - 1;
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state >> (i % 4 * 16);
}
";

#[test]
fn divisions_by_constants_are_recovered_from_optimized_code() {
    let (clang, has_every_target) = common::compiler::cross();
    let clang = clang.display().to_string();
    let mut builds: Vec<(String, String, Vec<&str>)> = abi_probes::TARGETS
        .iter()
        .map(|target| {
            let flags = [target.flags, target.fixed].concat();
            (format!("clang.{}", target.name), clang.clone(), flags)
        })
        .collect();
    for target in gcc_probes::TARGETS {
        let Some(compiler) = target.compiler() else {
            vlk_base::skip_test(format!("divisions by GCC for {}: no compiler", target.name));
            continue;
        };
        builds.push((
            format!("{compiler}.{}", target.name),
            compiler.to_owned(),
            target.flags.to_vec(),
        ));
    }
    let builds: Vec<_> = builds
        .iter()
        .flat_map(|build| ["-O1", "-O2", "-Os"].map(|level| (build, level)))
        .collect();
    let scratch = common::scratch("divisions");
    let outcomes = common::in_parallel(&builds, |((name, compiler, flags), level)| {
        // A 32-bit target divides 64 bits by a call. The objects declare their types:
        // code that relies on its caller to extend an argument does not show its width.
        let narrow = [
            "i386", "i686", "arm", "thumb", "mips32", "powerpc", "riscv32",
        ]
        .iter()
        .any(|narrow| {
            let target = name.rsplit('.').next().unwrap_or(name);
            target.starts_with(narrow) && target != "powerpc64"
        });
        let divisions = divisions(if narrow { 32 } else { 64 });
        let path = scratch.join(format!("{name}{level}.c"));
        std::fs::write(&path, source(&divisions)).expect("the source is written");
        let object = path.with_extension("o");
        let built = Command::new(compiler)
            .args(flags)
            .args([*level, "-g", "-ffreestanding", "-c"])
            .arg(&path)
            .arg("-o")
            .arg(&object)
            .output()
            .expect("the compiler runs");
        if !built.status.success() {
            let reason = format!("{name} {level}: {}", String::from_utf8_lossy(&built.stderr));
            assert!(!has_every_target, "{reason}");
            vlk_base::skip_test(reason);
            return None;
        }
        Some((format!("{name}\t{level}"), compare(&object, &divisions)))
    });
    let (mut wrong, mut missed) = (Vec::new(), BTreeMap::new());
    let mut report = String::new();
    for (build, outcome) in outcomes.into_iter().flatten() {
        wrong.extend(outcome.wrong.iter().map(|what| format!("{build}: {what}")));
        for what in &outcome.missed {
            writeln!(report, "{build}: {what}").expect("writing to a String");
        }
        missed.insert(build, outcome.missed.len());
    }
    let reports = common::root().join("target/reports");
    std::fs::create_dir_all(&reports).expect("the reports have a directory");
    std::fs::write(reports.join("divisions_missed.txt"), report).expect("the report is written");
    assert!(
        wrong.is_empty(),
        "{} wrong:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
    // Other versions of the compilers write other code.
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let changed = changed(&missed_before(), &missed);
        assert!(
            changed.is_empty(),
            "see target/reports/divisions_missed.txt:\n{}",
            changed.join("\n")
        );
    }
}

/// Code for x86-64 System V reads the whole register of a narrow argument. Where nothing
/// declares the argument's width, the product is no quotient: 1535 * 171 >> 9 is 512.
#[test]
fn a_narrow_dividend_is_divided_only_where_it_is_declared() {
    let clang = common::compiler::cross().0.display().to_string();
    let scratch = common::scratch("narrow-division");
    let source = scratch.join("narrow.c");
    std::fs::write(
        &source,
        "unsigned char third(unsigned char x) { return x / 3; }\n",
    )
    .expect("the source is written");
    for (flags, expected, other) in [(&["-g"][..], "x / 3", "171"), (&[], "a0 * 171 >> 9", "/ 3")] {
        let object = source.with_extension(format!("{}.o", flags.len()));
        let built = Command::new(&clang)
            .args(["--target=x86_64-linux-gnu", "-O2", "-ffreestanding", "-c"])
            .args(flags)
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .status()
            .expect("clang runs");
        assert!(built.success());
        let mut binary = Binary::open(&object).unwrap_or_else(|error| panic!("{error}"));
        let address = binary
            .functions()
            .into_iter()
            .find(|function| function.name.as_deref() == Some("third"))
            .expect("the function is found")
            .addr;
        let printed = binary
            .decompile_many(&[address], None)
            .expect("the function is printed")
            .remove(0)
            .unwrap_or_else(|error| panic!("{error}"))
            .code();
        let body = printed.split_once('{').map_or("", |(_, body)| body);
        assert!(
            body.contains(expected) && !body.contains(other),
            "{printed}"
        );
    }
}
