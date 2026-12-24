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
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("uint32_t (GetFileType)(void *);"), "{code}");
}

#[test]
fn unknown_call_arguments_remain_visible_and_compile() {
    let register = common::compiler::assembled(
        "i386-unknown-register",
        "i386-linux-gnu",
        ".text\n.globl uncertain\n.type uncertain,@function\nuncertain:\n\
         call *%eax\nret\n.size uncertain, .-uncertain\n",
    );
    let parameter = common::compiler::object(
        "i386-unknown-parameter",
        &["--target=i386-linux-gnu", "-O0", "-fno-pic"],
        "int uncertain(int (*callback)(void)) { return callback(); }\n",
    );
    for mut binary in [Some(register), parameter].into_iter().flatten() {
        let address = binary.find("uncertain").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("/* unknown call arguments */"), "{code}");
        common::compiler::compiles("i386-unknown-arguments", &code);
    }
}

/// A caller that passes its arguments on to printf reads them where the
/// caller left them, at -O2 too, where vector moves copy them two words at
/// a time to the outgoing arguments, and the string among them takes the
/// format's type. The two words `%lld` reads are one parameter.
#[test]
fn arguments_passed_on_to_a_format_function_are_read_where_they_arrive() {
    let directory = common::scratch("i386-format-arguments");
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
        let code = binary.decompile(address, None).expect("decompiled");
        assert!(
            code.contains("int show(int a0, long long a1, const char *a2) {"),
            "{level}\n{code}"
        );
        assert!(
            code.contains(r#"return printf("%d %lld %s\n", a0, a1, a2);"#),
            "{level}\n{code}"
        );
        let program = directory.join(format!("shown{level}.c"));
        std::fs::write(
            &program,
            format!(
                "#include <stdio.h>\n#include <string.h>\nstatic char text[80];\n\
                 #define printf(...) snprintf(text, sizeof text, __VA_ARGS__)\n{code}\n\
                 #undef printf\nint main(void) {{\n    \
                 show(-7, -7296712173568108936, \"end\");\n    puts(text);\n    \
                 return strcmp(text, \"-7 -7296712173568108936 end\\n\");\n}}\n"
            ),
        )
        .expect("the program");
        common::compiler::compile_and_run(&program)
            .unwrap_or_else(|error| panic!("{level}: {error}\n{code}"));
    }
}

/// A parameter copied from the stack into a variable keeps its declared structure, and one
/// without a declaration takes the structure found behind the variable.
#[test]
fn a_structure_behind_a_stack_parameter_is_read_by_its_members() {
    let directory = common::scratch("i386-structures");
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
        let code = binary.decompile(address, None).expect("decompiled");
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
        let code = binary.decompile(address, None).expect("decompiled");
        assert!(code.contains(")(a1, 7)"), "{level}\n{code}");
        assert!(!code.contains("local_"), "{level}\n{code}");
    }
}

/// An argument that is only handed on by its address is one all the same.
#[test]
fn an_argument_only_its_address_is_taken_of_has_a_name() {
    for flags in [&["-O2"][..], &["-O2", "-g"], &["-O0"]] {
        let Some(mut binary) = common::compiler::object(
            "handed-argument",
            &[&["--target=i386-linux-gnu", "-fno-pic"], flags].concat(),
            "int sink(void *);\n\
             __attribute__((noinline)) int only(int x) { return sink(&x); }\n\
             int caller(int x) { return only(x + 1); }\n",
        ) else {
            continue;
        };
        let mut printed = |name| {
            let address = binary.find(name).expect("a function").addr;
            binary.decompile(address, None).expect("decompiled")
        };
        let code = printed("only");
        let name = if flags.contains(&"-g") { "x" } else { "a0" };
        assert!(
            code.contains(&format!("sink(&{name})")),
            "{flags:?}\n{code}"
        );
        assert!(
            !code.contains("vlk_entry_stack_pointer"),
            "{flags:?}\n{code}"
        );
        let code = printed("caller");
        assert!(!code.contains("only()"), "{flags:?}\n{code}");
    }
}

/// Code of `text`, whose functions are named in its labels.
fn assembled(text: &str) -> vlk::service::Binary {
    let mut assembly = String::from(".intel_syntax noprefix\n.text\n");
    for line in text.lines().map(str::trim) {
        if let Some(name) = line.strip_suffix(':') {
            assembly += &format!(".globl {name}\n.type {name}, @function\n");
        }
        assembly += &format!("{line}\n");
    }
    common::compiler::assembled("i386-tail-calls", "i386-linux-gnu", &assembly)
}

/// A call that a function ends in finds the arguments in the function's own: those stored
/// over them, and those before them, which stay.
#[test]
fn a_call_a_function_ends_in_passes_its_own_words_on() {
    let mut binary = assembled(
        "last:
         mov dword ptr [esp + 12], 7
         jmp out
         through:
         mov dword ptr [esp + 12], 7
         jmp dword ptr [table + 4]
         swapped:
         mov eax, dword ptr [esp + 4]
         mov edx, dword ptr [esp + 8]
         mov dword ptr [esp + 8], eax
         mov dword ptr [esp + 4], edx
         jmp out
         caller:
         push 3
         push 2
         push 1
         call through
         add esp, 12
         inc eax
         ret",
    );
    let mut printed = |name| common::printed(&mut binary, name);
    for (name, passed) in [
        ("last", "(a0, a1, 7)"),
        ("through", "(a0, a1, 7)"),
        ("caller", "through(1, 2, 3)"),
    ] {
        let code = printed(name);
        assert!(code.contains(passed), "{name}\n{code}");
        assert!(!code.contains("_arg_"), "{name}\n{code}");
    }
    // Whether the callee takes more is not known.
    for name in ["last", "through", "swapped"] {
        let code = printed(name);
        assert!(
            code.contains("/* unknown call arguments */"),
            "{name}\n{code}"
        );
        assert!(
            !code.contains("unresolved call signature"),
            "{name}\n{code}"
        );
    }
}

/// The declared type of a pointer tells what a call that a function ends in takes of the
/// function's own arguments.
#[test]
fn a_declared_pointer_a_function_ends_in_calling_takes_what_it_names() {
    let Some(mut binary) = common::compiler::object(
        "declared-tail-call",
        &["--target=i386-linux-gnu", "-O2", "-g", "-fno-pic"],
        "typedef int (*function)(int, int, int);\n\
         __attribute__((naked)) int apply(function f, int a, int b, int c) {\n\
             __asm__(\"movl 4(%esp), %eax\\n movl 8(%esp), %edx\\n movl %edx, 4(%esp)\\n\"\n\
                     \"movl 12(%esp), %edx\\n movl %edx, 8(%esp)\\n movl $4, 12(%esp)\\n\"\n\
                     \"jmp *%eax\");\n\
         }\n",
    ) else {
        return;
    };
    let code = common::printed(&mut binary, "apply");
    assert!(!code.contains("unknown call arguments"), "{code}");
    assert!(code.contains(", 4);"), "{code}");
}

/// A pop that only takes a word off the stack before the return reads no local, and what was
/// stored there for a call is its argument.
#[test]
fn a_word_popped_to_release_the_stack_was_an_argument() {
    let mut binary = assembled(
        "each:
         push ebx
         sub esp, 8
         mov ebx, dword ptr [esp + 16]
         mov dword ptr [esp + 4], ebx
         mov dword ptr [esp], 5
         call dword ptr [table + 4]
         pop edx
         pop ecx
         pop ebx
         ret",
    );
    let code = common::printed(&mut binary, "each");
    assert!(code.contains(")(5, a0)"), "{code}");
    assert!(!code.contains("unknown call arguments"), "{code}");
}

/// Of two locals the code picks between, neither is the word that holds the address of one.
#[test]
fn a_realigned_function_may_pick_one_of_two_locals() {
    let mut binary = assembled(
        "either:
         push ebp
         mov ebp, esp
         and esp, -16
         sub esp, 20
         fld qword ptr [ebp + 8]
         lea eax, [esp + 4]
         mov dword ptr [esp], eax
         fstp qword ptr [esp + 4]
         fild dword ptr [ebp + 16]
         fstp qword ptr [esp + 12]
         call out
         lea ecx, [esp + 4]
         mov edx, eax
         lea eax, [esp + 12]
         test edx, edx
         cmovne eax, ecx
         fld qword ptr [eax]
         leave
         ret",
    );
    let code = common::printed(&mut binary, "either");
    assert!(!code.contains("vlk_entry_stack_pointer"), "{code}");
}
