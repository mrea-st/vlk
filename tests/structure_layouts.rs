//! The structures of printed C must have the target's layout when this host
//! compiles them, since the code beside them computes with the target's offsets.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use crate::common;
use vlk::service::Binary;

/// Each structure and union `code` defines, with its definition.
fn definitions(code: &str) -> BTreeMap<&str, &str> {
    let mut found = BTreeMap::new();
    let mut start = 0;
    for line in code.split_inclusive('\n') {
        let at = start;
        start += line.len();
        let Some((name, _)) = line.split_once(" {") else {
            continue;
        };
        if !(name.starts_with("struct ") || name.starts_with("union "))
            || name.split_whitespace().count() != 2
        {
            continue;
        }
        let end = if line.trim_end().ends_with(';') {
            start
        } else {
            at + code[at..].find("\n}").expect("the end of a definition") + 1
        };
        let end = end
            + code[end..]
                .find('\n')
                .map_or(0, |rest| if end == start { 0 } else { rest + 1 });
        found.insert(name, &code[at..end]);
    }
    found
}

/// The names of the members a recovered structure declares, which hold their offsets.
fn recovered_members(definition: &str) -> Vec<(&str, u64)> {
    let body = definition.split_once('{').expect("a body").1;
    body.split(';')
        .filter_map(|member| {
            let name = member.trim_end_matches(']').split('[').next()?;
            let name = name
                .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .next()?;
            Some((
                name,
                u64::from_str_radix(name.strip_prefix("f_")?, 16).ok()?,
            ))
        })
        .collect()
}

/// What this host's compiler says against the layouts of the structures the
/// whole of the file at `path` prints, and how many structures it printed.
fn wrong_layouts(path: &Path, scratch: &Path) -> (String, usize) {
    let mut binary = Binary::open(path).unwrap_or_else(|error| panic!("{error}"));
    let addresses: Vec<u64> = binary.image().functions.keys().copied().collect();
    let units: Vec<_> = binary
        .decompile_many(&addresses, None)
        .expect("the program is printed")
        .into_iter()
        .flatten()
        .collect();
    let code = vlk::render::join(&units);
    let definitions = definitions(&code);
    let mut checks = String::new();
    let mut check = |name: &str, what: &str, value: u64| {
        writeln!(checks, "_Static_assert({what} == {value}, \"{name}\");").expect("a String");
    };
    let mut declared = std::collections::BTreeSet::new();
    for address in addresses {
        let Some(types) = vlk::loader::dwarf::function_types(binary.image(), address) else {
            continue;
        };
        let unit = vlk::loader::dwarf::unit_types(binary.image(), &types);
        for definition in &unit.definitions {
            let Some(text) = definitions.get(definition.name.as_str()) else {
                continue;
            };
            if !declared.insert(definition.name.clone()) {
                continue;
            }
            check(
                &definition.name,
                &format!("sizeof({})", definition.name),
                definition.size,
            );
            for member in unit.members.iter().chain(&unit.embedded_members) {
                let first = member.name.split('.').next().expect("a name");
                if definition.name.split_once(' ').expect("a tag").1 != member.structure
                    || !definition.fields.iter().any(|field| field == first)
                    || !text.contains(first)
                    || member.name.contains('.')
                {
                    continue;
                }
                let place = format!("{}, {}", definition.name, member.name);
                check(
                    &place,
                    &format!("__builtin_offsetof({place})"),
                    member.offset as u64,
                );
            }
        }
    }
    for (name, text) in &definitions {
        if !declared.contains(*name) {
            for (member, offset) in recovered_members(text) {
                let place = format!("{name}, {member}");
                check(&place, &format!("__builtin_offsetof({place})"), offset);
            }
        }
    }
    let mut source = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
    // A structure held by value is defined before the one that holds it.
    let mut ordered: Vec<_> = definitions.values().copied().collect();
    ordered.sort_by_key(|text| text.as_ptr() as usize);
    source.extend(ordered);
    source.push_str(&checks);
    let file = scratch.join(format!(
        "{}.c",
        path.file_name().expect("a name").to_string_lossy()
    ));
    std::fs::write(&file, source).expect("the source is written");
    let output = common::compiler::run(
        Command::new("clang")
            .args(["-w", "-fsyntax-only", "-ferror-limit=0"])
            .arg(&file),
        None,
    );
    let file = file.file_name().expect("a name").to_string_lossy();
    let errors: String = String::from_utf8_lossy(&output.stderr)
        .lines()
        .filter_map(|line| line.split_once("error: "))
        .map(|(_, error)| {
            let wrong = error.split('\'').nth(1).unwrap_or(error);
            format!("{file}: {wrong}\n")
        })
        .collect();
    (errors, definitions.len())
}

#[test]
fn printed_structures_have_the_layout_of_the_target_on_this_host() {
    let scratch = common::scratch("cases");
    let case = common::root().join("tests/cases/structure_layouts.c");
    let (compiler, every_target) = common::compiler::cross();
    let mut wrong = String::new();
    for (name, flags) in [
        ("i386", &["--target=i386-linux-gnu"][..]),
        ("win32", &["--target=i686-pc-windows-gnu"]),
        ("arm32", &["--target=armv7-linux-gnueabihf", "-marm"]),
        (
            "mips32",
            &[
                "--target=mipsel-linux-gnu",
                "-march=mips32r2",
                "-mno-abicalls",
            ],
        ),
        (
            "riscv32",
            &[
                "--target=riscv32-unknown-elf",
                "-march=rv32gc",
                "-mabi=ilp32d",
            ],
        ),
        ("x86_64", &["--target=x86_64-linux-gnu"]),
        ("aarch64", &["--target=aarch64-linux-gnu"]),
    ] {
        for debug in [true, false] {
            let object = scratch.join(format!("{name}{}.o", if debug { ".debug" } else { "" }));
            let compiled = common::compiler::run(
                Command::new(&compiler)
                    .args(flags)
                    .args(["-O1", "-fno-pic", "-c"])
                    .args(debug.then_some("-g"))
                    .arg(&case)
                    .arg("-o")
                    .arg(&object),
                None,
            );
            if !compiled.status.success() {
                assert!(!every_target, "{name}: {compiled:?}");
                vlk_base::skip_test(format!("structure layouts for {name}: no compiler on PATH"));
                continue;
            }
            let (errors, printed) = wrong_layouts(&object, &scratch);
            wrong.push_str(&errors);
            if debug && printed == 0 {
                writeln!(wrong, "{name}: no structure is printed").expect("a String");
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

#[test]
fn printed_structures_of_the_32_bit_fixtures_have_the_layout_of_the_target() {
    let scratch = common::scratch("fixtures");
    let mut wrong = String::new();
    let mut printed = 0;
    for directory in [
        "i386", "arm32", "arm32be", "mips32", "mips32be", "riscv32", "metrics",
    ] {
        let mut paths: Vec<_> = std::fs::read_dir(common::fixtures_dir().join(directory))
            .expect("the fixtures")
            .map(|entry| entry.expect("an entry").path())
            .filter(|path| {
                let name = path.file_name().expect("a name").to_string_lossy();
                (directory != "metrics" || name.contains("i386") || name.contains("win32"))
                    && (name.ends_with(".elf") || name.ends_with(".dll"))
                    && (name.starts_with("struct") || name.starts_with("aggregate"))
            })
            .collect();
        paths.sort();
        for path in paths {
            let (errors, count) = wrong_layouts(&path, &scratch);
            wrong.push_str(&errors);
            printed += count;
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
    assert!(printed > 0);
}

/// What the code computes with and stores tells which members are floats.
#[test]
fn recovered_structures_declare_their_floats() {
    let source = "struct point { float x; int count; double weight; };
void set(struct point *p, float x, double weight) { p->x = x; p->weight = weight; p->count = 3; }
double scale(struct point *p) { p->weight *= p->x; p->count += 2; return p->weight; }
float first(struct point *p) { return p->x; }
void move(struct point *to, struct point *from) {
    to->weight = from->weight; to->x = from->x;
    from->weight *= 0.5; from->x += 1.0f;
}
double all(struct point *p, float x) {
    set(p, x, 2.5); move(p + 1, p); return scale(p) + first(p) + scale(p + 1);
}
";
    let driver = "
#include <stdio.h>
int main(void) {
    double memory[4] = {0};
    double result = all((void *)memory, 1.5f);
    printf(\"%g %g %g %d\\n\", result, memory[1], memory[3], ((int *)memory)[1]);
}
";
    let expected = common::compiler::run_c("float-members-source", &format!("{source}{driver}"));
    for (target, options) in [
        ("x86_64-linux-gnu", &[][..]),
        ("aarch64-linux-gnu", &[]),
        ("riscv64-linux-gnu", &["-march=rv64gc", "-mabi=lp64d"]),
        ("powerpc64le-linux-gnu", &[]),
        ("armv7-linux-gnueabihf", &[]),
    ] {
        let target_option = format!("--target={target}");
        let flags = [
            &[
                target_option.as_str(),
                "-O2",
                "-ffreestanding",
                "-fno-inline",
            ],
            options,
        ]
        .concat();
        let Some(mut binary) = common::compiler::object("float-members", &flags, source) else {
            continue;
        };
        let addresses: Vec<u64> = binary.image().functions.keys().copied().collect();
        let units = binary.decompile_many(&addresses, None).unwrap();
        let units: Vec<_> = units.into_iter().flatten().collect();
        let code = vlk::render::join(&units);
        for line in ["float f_0;", "double f_8;", "->f_8 = "] {
            assert!(code.contains(line), "{target}: no `{line}`: {code}");
        }
        assert!(!code.contains("union"), "{target}: {code}");
        assert!(!code.contains("*(uint"), "{target}: {code}");
        if !target.starts_with("arm") {
            let printed =
                common::compiler::run_c("float-members-printed", &format!("{code}{driver}"));
            assert_eq!(printed, expected, "{target}: {code}");
        }
    }
}
