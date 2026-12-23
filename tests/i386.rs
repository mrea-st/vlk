use crate::common;

use vlk::target::Isa;

#[test]
fn elf32_rel_and_pe32_import_slots_have_four_byte_width() {
    for optimization in ["O0", "O2"] {
        for variant in ["debug", "stripped"] {
            let image = vlk::lift::load(&common::fixtures_dir().join(format!(
                "metrics/relocations.i386.{optimization}.{variant}.elf"
            )))
            .unwrap();
            for (name, expected) in [("selected", None), ("bias_pointer", Some(11))] {
                let address = *image
                    .data_symbols
                    .iter()
                    .find(|(_, symbol)| *symbol == name)
                    .unwrap()
                    .0;
                let pointer =
                    u32::from_le_bytes(image.read_vaddr(address, 4).unwrap().try_into().unwrap())
                        as u64;
                if let Some(expected) = expected {
                    let value = u32::from_le_bytes(
                        image.read_vaddr(pointer, 4).unwrap().try_into().unwrap(),
                    );
                    assert_eq!(value, expected);
                } else {
                    assert_eq!(image.functions[&pointer].name.as_deref(), Some("add_bias"));
                }
            }
            assert!(image.imports.values().any(|name| name == "abs"));
            let image = vlk::lift::load(&common::fixtures_dir().join(format!(
                "metrics/imports.win32.{optimization}.{variant}.dll"
            )))
            .unwrap();
            assert_eq!(image.imports.len(), 1);
            assert!(image.imports.values().any(|name| name == "abs"));
            let (&slot, _) = image.imports.iter().next().unwrap();
            assert_eq!(slot % 4, 0);
            assert!(image.read_vaddr(slot, 4).is_some());
        }
    }
}

#[test]
fn elf32_jump_slot_replaces_the_implicit_plt_address() {
    use object::{Object, ObjectSymbol};
    for opt in ["O0", "O2"] {
        let path = common::fixtures_dir().join(format!("metrics/relocations.i386.{opt}.debug.elf"));
        let bytes = std::fs::read(&path).unwrap();
        let object = object::File::parse(bytes.as_slice()).unwrap();
        let image = vlk::lift::load(&path).unwrap();
        let address = image
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some("add_bias"))
            .unwrap()
            .addr;
        let mut checked = 0;
        for (slot, relocation) in object.dynamic_relocations().unwrap() {
            if relocation.flags()
                != (object::RelocationFlags::Elf {
                    r_type: object::elf::R_386_JMP_SLOT,
                })
            {
                continue;
            }
            let object::RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let symbol = object
                .dynamic_symbols()
                .find(|symbol| symbol.index() == index)
                .unwrap();
            if symbol.name().unwrap() != "add_bias" {
                continue;
            }
            let pointer =
                u32::from_le_bytes(image.read_vaddr(slot, 4).unwrap().try_into().unwrap());
            assert_eq!(u64::from(pointer), address);
            checked += 1;
        }
        assert_eq!(checked, 1);
    }
}

#[test]
fn unknown_i386_call_arguments_are_marked() {
    let mut object = object::write::Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::I386,
        object::Endianness::Little,
    );
    let text = object.add_section(Vec::new(), b".text".to_vec(), object::SectionKind::Text);
    object.append_section_data(text, &[0xff, 0xd0, 0xc3], 1);
    object.add_symbol(object::write::Symbol {
        name: b"unknown_call".to_vec(),
        value: 0,
        size: 3,
        kind: object::SymbolKind::Text,
        scope: object::SymbolScope::Linkage,
        weak: false,
        section: object::write::SymbolSection::Section(text),
        flags: object::SymbolFlags::None,
    });
    let directory = common::root().join("target/tmp");
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join(format!("unknown-i386-{}.o", std::process::id()));
    std::fs::write(&path, object.write().unwrap()).unwrap();
    let mut binary = vlk::service::Binary::open(&path).unwrap();
    let address = binary.find("unknown_call").unwrap().addr;
    let code = binary
        .decompile(address, None, None)
        .expect("partial decompilation");
    assert!(code.contains("/* unknown call arguments */"), "{code}");
    std::fs::remove_file(path).unwrap();
}

#[test]
fn pe32_import_uses_windows_header_types() {
    let image = vlk::lift::load(&common::fixtures_dir().join("windows_types.pe32.dll")).unwrap();
    assert_eq!(image.isa, Isa::I386);
    assert_eq!(image.imports.len(), 2);
    let mut slots: Vec<_> = image.imports.keys().copied().collect();
    slots.sort_unstable();
    assert_eq!(slots[1] - slots[0], 4);
    let prototype = vlk::prototypes::for_image("GetFileType", &image).unwrap();
    assert_eq!(prototype.params.len(), 1);
    assert!(prototype.params[0].is_pointer());
    assert_eq!(prototype.ret.integer(), Some((32, false)));
    let error = vlk::prototypes::for_image("GetLastError", &image).unwrap();
    assert!(error.params.is_empty());
    assert_eq!(error.ret.integer(), Some((32, false)));
    assert!(vlk::prototypes::for_image("arithmetic.dll!GetFileType", &image).is_none());
    let allocation = vlk::prototypes::for_image("kernel32.dll!VirtualAlloc", &image).unwrap();
    assert_eq!(allocation.params[1].integer(), Some((32, false)));
    let mut binary =
        vlk::service::Binary::open(&common::fixtures_dir().join("windows_types.pe32.dll")).unwrap();
    let address = binary.find("windows_file").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("uint32_t (GetFileType)(void *);"), "{code}");
}

#[test]
fn unknown_call_arguments_remain_visible_and_compile() {
    use std::fs;
    use std::process::Command;

    let directory = common::root().join("target/i386-unknown-arguments");
    fs::create_dir_all(&directory).expect("fixture directory");
    let source = directory.join("call.c");
    let object = directory.join("call.elf");
    common::compiler::compile_file(
        Command::new("clang")
            .args([
                "--target=i386-linux-gnu",
                "-O0",
                "-fno-stack-protector",
                "-fno-builtin",
                "-fPIC",
                "-shared",
                "-nostdlib",
                "-fuse-ld=lld",
            ])
            .arg(&source)
            .arg("-o")
            .arg(&object),
        &source,
        "int uncertain(int (*callback)(void)) { return callback(); }\n",
    );
    let mut binary = vlk::service::Binary::open(&object).expect("call fixture");
    let address = binary.find("uncertain").expect("call function").addr;
    let code = binary
        .decompile(address, None, None)
        .expect("partial decompilation");
    assert!(code.contains("/* unknown call arguments */"), "{code}");
    let printed = directory.join("printed.c");
    fs::write(&printed, &code).expect("printed C");
    let output = Command::new("clang")
        .args(["-ffreestanding", "-fsyntax-only"])
        .arg(&printed)
        .output()
        .expect("C compiler");
    assert!(output.status.success(), "{code}\n{output:?}");
}

/// A caller that passes its arguments on to printf reads them where the
/// caller left them, at -O2 too, where vector moves copy them two words at
/// a time to the outgoing arguments, and the string among them takes the
/// format's type.
#[test]
fn arguments_passed_on_to_a_format_function_are_read_where_they_arrive() {
    let directory = common::scratch("i386-format-arguments");
    let mut outcomes = Vec::new();
    for level in ["-O0", "-O2"] {
        let Some(mut binary) = common::compiler::object(
            "arguments-passed-format",
            &["--target=i386-linux-gnu", level],
            "int printf(const char *, ...);\n\
             int show(int a, long long b, const char *s) { return printf(\"%d %lld %s\\n\", a, b, s); }\n",
        ) else {
            continue;
        };
        let address = binary.find("show").expect("show").addr;
        let code = binary.decompile(address, None, None).expect("decompiled");
        let signature = code
            .lines()
            .find(|line| line.contains("show("))
            .unwrap_or_else(|| panic!("{level}\n{code}"));
        assert!(signature.ends_with("const char *a3) {"), "{level}\n{code}");
        let call = code
            .lines()
            .find(|line| line.contains("printf("))
            .unwrap_or_else(|| panic!("{level}\n{code}"));
        assert!(
            call.contains(r#"printf("%d %lld %s\n", a0, "#),
            "{level}\n{code}"
        );
        assert!(call.ends_with(", a3);"), "{level}\n{code}");
        assert!(!code.contains("local_"), "{level}\n{code}");
        let program = directory.join(format!("shown{level}.c"));
        std::fs::write(
            &program,
            format!(
                "#include <stdio.h>\n#include <string.h>\nstatic char text[80];\n\
                 #define printf(...) snprintf(text, sizeof text, __VA_ARGS__)\n{code}\n\
                 #undef printf\nint main(void) {{\n    \
                 show(-7, 0x12345678, 0x9abcdef0, \"end\");\n    puts(text);\n    \
                 return strcmp(text, \"-7 -7296712173568108936 end\\n\");\n}}\n"
            ),
        )
        .expect("the program");
        outcomes.push((
            level.to_owned(),
            common::compiler::compile_and_run(&program).map_err(|error| format!("{error}\n{code}")),
        ));
    }
    common::only_known_gaps(
        &[(
            "-O0",
            "the wide argument is read from the target's stack, not as two parameters",
        )],
        &outcomes,
    );
}

/// A parameter copied from the stack into a variable keeps its declared structure, and one
/// without a declaration takes the structure found behind the variable.
#[test]
fn a_structure_behind_a_stack_parameter_is_read_by_its_members() {
    let directory = common::root().join("target/i386-structures");
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    let source = directory.join("list.c");
    for (name, options, expected) in [
        ("declared", &["-g"][..], "->tail = "),
        ("recovered", &[][..], "->f_8 = "),
    ] {
        let object = directory.join(format!("{name}.o"));
        common::compiler::compile_file(
            std::process::Command::new("clang")
                .args(["--target=i386-linux-gnu", "-O2", "-fno-pic", "-c"])
                .args(options)
                .arg(&source)
                .arg("-o")
                .arg(&object),
            &source,
            "struct list { int *head; int count; int *tail; };\n\
             void move(struct list *a, struct list *b) {\n\
               a->head = b->head; a->tail = b->tail; b->head = b->tail = 0; }\n",
        );
        let mut binary = vlk::service::Binary::open(&object).expect("list fixture");
        let address = binary.find("move").expect("move").addr;
        let code = binary.decompile(address, None, None).expect("decompiled");
        assert!(code.contains(expected), "{name}\n{code}");
        assert!(!code.contains("0xffffffff"), "{name}\n{code}");
        let signature = code.lines().find(|line| line.contains("move(struct "));
        assert!(signature.is_some(), "{name}\n{code}");
    }
}

/// A call through a table whose functions nothing declares passes the words
/// stored for it, right before the call.
#[test]
fn a_call_through_a_table_passes_the_words_stored_for_it() {
    for level in ["-O0", "-O2"] {
        let Some(mut binary) = common::compiler::object(
            "call-through-table",
            &["--target=i386-linux-gnu", level, "-fno-pic"],
            "extern int (*table[4])(int, int);\n\
             int apply(int i, int a) { return table[i](a, 7) + 1; }\n",
        ) else {
            continue;
        };
        let address = binary.find("apply").expect("apply").addr;
        let code = binary.decompile(address, None, None).expect("decompiled");
        assert!(code.contains(")(a1, 7)"), "{level}\n{code}");
        assert!(!code.contains("local_"), "{level}\n{code}");
    }
}
