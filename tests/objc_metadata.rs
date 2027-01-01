use crate::common;

use vlk::loader::NameSource;
use vlk::service::Binary;

#[test]
fn objc_methods_and_selectors() {
    for arch in ["arm64", "x86_64"] {
        for level in ["O0", "O2"] {
            let mut send_address = None;
            for suffix in ["", "_stripped"] {
                let fixture = format!("objc_{arch}_{level}{suffix}");
                let mut binary = Binary::open(&common::fixtures_dir().join(&fixture)).unwrap();
                for name in [
                    "-[Counter add:with:]",
                    "+[Counter answer]",
                    "-[Counter value]",
                    "-[Counter setValue:]",
                    "-[Counter twice:]",
                ] {
                    let method = binary
                        .image()
                        .functions
                        .values()
                        .find(|function| {
                            function.name.as_deref() == Some(name)
                                || function.aliases.iter().any(|alias| alias == name)
                        })
                        .unwrap_or_else(|| panic!("{fixture}: {name}"));
                    assert!(
                        method.sources.contains(&NameSource::Objc),
                        "{fixture}: {name}"
                    );
                }
                assert!(
                    binary
                        .image()
                        .objc_selectors
                        .values()
                        .any(|selector| selector == "add:with:")
                );
                if suffix.is_empty() {
                    send_address = Some(binary.find("send_value").unwrap().addr);
                }
                let address = send_address.unwrap();
                let code = binary.decompile(address, None).unwrap();
                assert!(code.contains("@selector(add:with:)"), "{fixture}: {code}");
                let mut symbols = vlk::render::callee_names(binary.program());
                let ranges = vlk::render::data_ranges(binary.image());
                let analysis = binary.analysis(address, None).unwrap();
                let annotated =
                    vlk::render::render(&analysis.ir, &analysis.references, &symbols, &ranges);
                symbols.objc_selectors.clear();
                let plain =
                    vlk::render::render(&analysis.ir, &analysis.references, &symbols, &ranges);
                assert_eq!(annotated.replace(" /* @selector(add:with:) */", ""), plain);
                let directory = common::scratch("objc-selectors");
                let source = directory.join("printed.c");
                std::fs::write(&source, &code).unwrap();
                let output = std::process::Command::new("clang")
                    .args([
                        "-x",
                        "c",
                        "-std=gnu11",
                        "-fsyntax-only",
                        "-Werror=implicit-function-declaration",
                    ])
                    .arg(&source)
                    .output()
                    .unwrap();
                assert!(
                    output.status.success(),
                    "{code}\n{}",
                    String::from_utf8_lossy(&output.stderr)
                );
            }
        }
    }
}

#[test]
fn malformed_objc_pointers_are_skipped() {
    use object::{Object, ObjectSection};
    let mut bytes = std::fs::read(common::fixtures_dir().join("objc_arm64_O0_stripped")).unwrap();
    let ranges: Vec<_> = {
        let file = object::File::parse(bytes.as_slice()).unwrap();
        file.sections()
            .filter(|section| {
                matches!(
                    section.name().unwrap(),
                    "__objc_classlist" | "__objc_catlist" | "__objc_selrefs"
                )
            })
            .map(|section| section.file_range().unwrap())
            .collect()
    };
    for (offset, size) in ranges {
        bytes[offset as usize..(offset + size) as usize].fill(0xff);
    }
    let directory = common::scratch("objc-malformed");
    let path = directory.join("malformed");
    std::fs::write(&path, bytes).unwrap();
    let binary = Binary::open(&path).unwrap();
    assert!(binary.image().objc_selectors.is_empty());
    assert!(
        !binary
            .image()
            .functions
            .values()
            .any(|function| function.sources.contains(&NameSource::Objc))
    );
}

#[test]
fn objc_names_leave_other_functions_discoverable() {
    let mut bytes = std::fs::read(common::fixtures_dir().join("objc_x86_64_O0_stripped")).unwrap();
    let mut offset = 32usize;
    let count = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
    for _ in 0..count {
        let command = u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap());
        let size = u32::from_le_bytes(bytes[offset + 4..offset + 8].try_into().unwrap()) as usize;
        if command == object::macho::LC_FUNCTION_STARTS.0 {
            bytes[offset..offset + 4]
                .copy_from_slice(&object::macho::LC_CODE_SIGNATURE.0.to_le_bytes());
            break;
        }
        offset += size;
    }
    let directory = common::scratch("objc-no-starts");
    let path = directory.join("no-starts");
    std::fs::write(&path, bytes).unwrap();
    let binary = Binary::open(&path).unwrap();
    assert!(
        binary
            .image()
            .functions
            .values()
            .any(|function| function.sources.contains(&NameSource::Objc))
    );
    assert!(binary.image().functions.values().any(
        |function| function.name.is_none() && function.sources.contains(&NameSource::Prologue)
    ));
}

#[test]
fn messages_through_stubs_show_their_receiver_and_selector() {
    for arch in ["arm64", "arm64e", "x86_64"] {
        let fixture = format!("objc_messages_{arch}");
        let mut binary = Binary::open(&common::fixtures_dir().join(&fixture)).unwrap();
        for (name, selectors) in [
            ("_sum", &["number", "number"][..]),
            ("_second_number", &["next", "number"]),
            ("_make", &["itemWithNumber:"]),
            ("_keep", &["next"]),
        ] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let sent: Vec<_> = code
                .split("@selector(")
                .skip(1)
                .filter_map(|rest| rest.split_once(')'))
                .map(|(selector, _)| selector)
                .collect();
            assert_eq!(sent, selectors, "{fixture}: {code}");
            for wrong in ["trap", "unknown", "\n    objc_msgSend("] {
                assert!(!code.contains(wrong), "{fixture}: {code}");
            }
        }
        let doubled = binary.find("_doubled").unwrap().addr;
        let code = binary.decompile(doubled, None).unwrap();
        for part in [
            "double (*)",
            "@selector(weight)",
            "@selector(setWeight:of:)",
            "a1",
        ] {
            assert!(code.contains(part), "{fixture}: {part}: {code}");
        }
        let calls = &binary.analysis(doubled, None).unwrap().ir.calls;
        let doubles: Vec<_> = calls.double_arguments.values().collect();
        assert_eq!(doubles, [&[2]], "{fixture}");
        let formatted = binary.find("_formatted").unwrap().addr;
        let code = binary.decompile(formatted, None).unwrap();
        let class = if arch == "x86_64" {
            "(_OBJC_CLASSLIST_REFERENCES___Item, "
        } else {
            "(&_OBJC_CLASS___Item, "
        };
        assert!(code.contains(class), "{fixture}: {code}");
        assert!(
            code.contains(r#"/* @selector(itemWithFormat:) */, "#),
            "{fixture}: {code}"
        );
        assert!(
            code.contains("formatted(long a0, void *a1)")
                && code.contains(r#"/* @"%ld: %@" */, a0, a1)"#),
            "{fixture}: {code}"
        );
        let listed = binary.find("_listed").unwrap().addr;
        let code = binary.decompile(listed, None).unwrap();
        for part in [
            class,
            "/* @selector(itemWithObjects:) */, (void *)a0, (void *)a1, (void *)a0, (void *)0)",
        ] {
            assert!(code.contains(part), "{fixture}: {part}: {code}");
        }
        assert!(!code.contains("unknown"), "{fixture}: {code}");
        let report = binary.find("_report").unwrap().addr;
        let code = binary.decompile(report, None).unwrap();
        assert!(
            code.contains(r#"/* @"number %ld of %d" */, "#),
            "{fixture}: {code}"
        );
        assert!(code.contains(", 9);"), "{fixture}: {code}");
    }
}

/// Defines the data that `code` declares: the selectors and the class that messages take, and
/// the constant strings, whose addresses the driver compares.
#[cfg(target_os = "macos")]
fn message_data(binary: &Binary, code: &str) -> String {
    let image = binary.image();
    let mut data = String::from("#include <objc/runtime.h>\n#include <stdint.h>\n");
    let mut set = String::new();
    let mut names = std::collections::BTreeSet::new();
    for line in code.lines().filter(|line| line.starts_with("extern ")) {
        let (declared, rest) = line["extern ".len()..].split_once(';').unwrap();
        let (_, name) = declared.rsplit_once(' ').unwrap();
        if !names.insert(name.to_owned()) || name == "_OBJC_CLASS___Item" {
            continue;
        }
        let address = rest.split_once("0x").and_then(|(_, address)| {
            let address = address.split(' ').next().unwrap();
            u64::from_str_radix(address, 16).ok()
        });
        let address = address.unwrap_or_else(|| panic!("{line}"));
        data.push_str(&format!("{declared};\n"));
        if let Some(selector) = image.objc_selectors.get(&address) {
            set.push_str(&format!(
                "*(SEL *)&{name} = sel_registerName(\"{selector}\");\n"
            ));
        } else if name.contains("REFERENCES") {
            set.push_str(&format!("*(Class *)&{name} = objc_getClass(\"Item\");\n"));
        }
        if let Some((_, text)) = image.constant_string(address) {
            let role = match text.as_str() {
                "%ld: %@" => "numbered",
                "%d of %.2f" => "labels",
                "number %ld of %d" => "reported",
                other => panic!("{other}"),
            };
            data.push_str(&format!("const void *{role} = &{name};\n"));
        }
    }
    format!("{data}__attribute__((constructor)) static void set(void) {{\n{set}}}\n")
}

#[cfg(target_os = "macos")]
#[test]
fn printed_messages_pass_and_return_what_the_originals_do() {
    use common::compiler;
    for arch in ["arm64", "x86_64"] {
        let fixture = format!("objc_messages_{arch}");
        let mut binary = Binary::open(&common::fixtures_dir().join(&fixture)).unwrap();
        let directory = common::scratch(&fixture);
        let mut code = String::new();
        let mut sources = Vec::new();
        for name in [
            "sum",
            "second_number",
            "make",
            "keep",
            "formatted",
            "listed",
            "doubled",
            "report",
            "labelled",
            "doubled_value",
            "scaled_twice",
            "center_sum",
            "right_edge",
            "range_length",
            "moved",
            "middle_sum",
            "span_length",
            "far_edge",
            "weight",
            "sizes",
        ] {
            let address = binary.find(&format!("_{name}")).unwrap().addr;
            let printed = binary.decompile(address, None).unwrap();
            let source = directory.join(format!("{name}.c"));
            std::fs::write(&source, &printed).unwrap();
            sources.push(source);
            code.push_str(&printed);
        }
        let data = directory.join("data.c");
        std::fs::write(&data, message_data(&binary, &code)).unwrap();
        for level in ["-O0", "-O2"] {
            let program = directory.join(level);
            let mut command = compiler::native();
            command
                .args(["-arch", arch, level, "-lobjc"])
                .arg("-Wl,-alias,_OBJC_CLASS_$_Item,__OBJC_CLASS___Item")
                .arg("-o")
                .args([&program, &data])
                .args(compiler::FLAGS)
                .args(&sources)
                .arg(common::root().join("tests/objc_messages_driver.m"));
            let built = compiler::run(&mut command, None);
            assert!(built.status.success(), "{fixture}: {built:?}\n{code}");
            let Ok(ran) = std::process::Command::new(&program).output() else {
                vlk_base::skip_test(format!("this system runs no {arch} programs"));
                break;
            };
            let failed = String::from_utf8_lossy(&ran.stdout);
            assert!(ran.status.success(), "{fixture} {level}: {failed}\n{code}");
        }
    }
}
