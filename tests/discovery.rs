//! Proven entries inside a symbol extent, including code beyond the new entry.

use crate::common;

use std::fs;
use std::path::Path;
use std::process::Command;

use object::{Object, ObjectSymbol};
use serde_json::Value;
use vlk::emulation::{self, Options};
use vlk::service::Binary;

const SOURCE: &str = include_str!("data/discovery.S");

#[test]
fn called_and_file_entries_preserve_the_enclosing_code() {
    for (arch, entry, estimated, shared) in [
        ("x86_64", "caller", false, false),
        ("i386", "caller", false, false),
        ("x86_64", "called", false, false),
        ("i386", "called", false, false),
        ("x86_64", "caller", true, false),
        ("i386", "caller", true, false),
        ("x86_64", "caller", true, true),
        ("i386", "caller", true, true),
    ] {
        let target = format!("--target={arch}-unknown-linux-gnu");
        let mut flags = vec![target.as_str(), "-xassembler-with-cpp"];
        flags.extend((entry == "called").then_some("-DENTRY_ONLY"));
        flags.extend(estimated.then_some("-DESTIMATED"));
        flags.extend(shared.then_some("-DSHARED_FALLTHROUGH"));
        let Some(object) = common::compiler::object_file("discovery", &flags, SOURCE) else {
            continue;
        };
        let path = common::compiler::link("discovery-linked", &["-e", entry], &[&object]);
        let bytes = fs::read(&path).unwrap();
        let file = object::File::parse(bytes.as_slice()).unwrap();
        let address = |name| {
            file.symbols()
                .find(|symbol| symbol.name().ok() == Some(name))
                .unwrap()
                .address()
        };
        let called = address("called");
        let enclosing = address("enclosing");
        let caller = address("caller");
        let mut binary = Binary::open(&path).unwrap();
        assert_eq!(binary.image().functions.len(), 3);
        assert!(binary.image().functions.contains_key(&called));
        assert!(!binary.image().functions.contains_key(&address("uncalled")));
        assert!(binary.image().functions[&enclosing].size.unwrap() > called - enclosing);
        let printed = binary.decompile(called, None).unwrap();
        assert!(printed.contains("7"), "{printed}");
        let outer = binary.decompile(enclosing, None).unwrap();
        let outer_addend = if shared { 7 } else { 11 };
        assert!(outer.contains(&outer_addend.to_string()), "{outer}");
        let caller_code = binary.decompile(caller, None).unwrap();
        if entry == "caller" {
            assert!(
                caller_code.contains(&format!("sub_{called:x}(")),
                "{caller_code}"
            );
        }
        let navigation = binary.navigation(None).unwrap();
        assert_eq!(
            navigation.graph(called, true, 1).contains(&caller),
            entry == "caller"
        );
        let mut inputs: Vec<u64> = (0..256).collect();
        inputs.extend([0x7fff_ffff, 0xffff_fff5, 0xffff_ffff]);
        for input in inputs {
            for (function, addend) in [(called, 7), (caller, 7), (enclosing, outer_addend)] {
                if function == caller && entry == "called" {
                    continue;
                }
                let report = emulation::run(
                    &binary,
                    &format!("0x{function:x}"),
                    &Options {
                        arguments: vec![vlk::addr::Word::Integer(input)],
                        ..Options::default()
                    },
                    None,
                )
                .unwrap();
                assert_eq!(
                    report.return_value,
                    format!("0x{:x}", (input as u32).wrapping_add(addend))
                );
            }
        }
        // Compile the printed functions on the host; their 32-bit result wraps.
        let source = format!(
            "#include <stdint.h>\n{printed}\n{outer}\nint main(void) {{ uint32_t edges[]={{0x7fffffff,0xfffffff5,0xffffffff}}; for(unsigned i=0;i<259;i++) {{ uint32_t value=i<256?i:edges[i-256]; if((uint32_t)sub_{called:x}(value) != value+7u || (uint32_t)enclosing(value) != value+{outer_addend}u) return 1; }} return 0; }}"
        );
        common::compiler::run_c("discovery-printed", &source);
        if entry == "caller" {
            let source = format!(
                "#include <stdint.h>\nuint64_t sub_{called:x}(int64_t value) {{ return (uint32_t)value+7u; }}\n{caller_code}\nint main(void) {{ uint32_t edges[]={{0x7fffffff,0xfffffff5,0xffffffff}}; for(unsigned i=0;i<259;i++) {{ uint32_t value=i<256?i:edges[i-256]; if((uint32_t)caller(value) != value+7u) return 1; }} return 0; }}"
            );
            common::compiler::run_c("discovery-caller", &source);
        }
    }
}

#[test]
fn runtime_startup_proves_an_interior_entry() {
    let runtime = common::compiler::assembled_file(
        "startup-runtime",
        "x86_64-unknown-linux-gnu",
        ".text\n.globl __libc_start_main\n.type __libc_start_main,@function\n__libc_start_main:\nret\n",
    );
    let library = common::compiler::link("startup-library", &["-shared"], &[&runtime]);
    for (absolute, clobber, direct, static_runtime) in [
        (false, false, false, false),
        (true, false, false, false),
        (false, true, false, false),
        (true, true, false, false),
        (false, false, true, false),
        (false, false, true, true),
        (true, false, true, true),
    ] {
        let mut flags = vec![
            "--target=x86_64-unknown-linux-gnu",
            "-xassembler-with-cpp",
            "-DSTARTUP",
            "-DENTRY_ONLY",
        ];
        flags.extend(absolute.then_some("-DABSOLUTE_STARTUP"));
        flags.extend(clobber.then_some("-DCLOBBER_ARGUMENT"));
        flags.extend(direct.then_some("-DDIRECT_STARTUP"));
        flags.extend(static_runtime.then_some("-DSTATIC_STARTUP"));
        let Some(object) = common::compiler::object_file("startup", &flags, SOURCE) else {
            return;
        };
        let objects = [&*object, if static_runtime { &*runtime } else { &*library }];
        let path = common::compiler::link("startup-linked", &["-e", "startup"], &objects);
        let bytes = fs::read(&path).unwrap();
        let file = object::File::parse(bytes.as_slice()).unwrap();
        let target = file
            .symbols()
            .find(|symbol| symbol.name().ok() == Some("called"))
            .unwrap()
            .address();
        let mut binary = Binary::open(&path).unwrap();
        assert_eq!(binary.image().functions.contains_key(&target), !clobber);
        if !clobber {
            assert_eq!(binary.find("main").unwrap().addr, target);
            let code = binary.decompile(target, None).unwrap();
            assert!(code.contains("7"), "{code}");
            let source = format!(
                "#include <stdint.h>\n#define main recovered_main\n{code}\n#undef main\nint main(void) {{ uint32_t edges[] = {{0, 1, 0x7fffffff, 0xffffffff}}; for (unsigned i = 0; i < 4; i++) if ((uint32_t)recovered_main((int)edges[i], 0) != edges[i] + 7u) return 1; return 0; }}\n"
            );
            common::compiler::run_c("startup-printed", &source);
            if !direct {
                let startup = binary.find("startup").unwrap().addr;
                let printed = binary.decompile(startup, None).unwrap();
                assert!(
                    printed.contains("int main(int, char **, char **);"),
                    "{printed}"
                );
                common::compiler::compiles("startup-call", &printed);
            }
            let path =
                common::compiler::link("startup-stripped", &["-s", "-e", "startup"], &objects);
            let mut binary = Binary::open(&path).unwrap();
            assert!(binary.image().stripped);
            assert_eq!(binary.find("main").unwrap().addr, target);
            if !absolute && !direct {
                let printed = binary.decompile(target, None).unwrap();
                assert!(printed.contains("main("), "{printed}");
                let source = format!(
                    "#include <stdint.h>\n#define main recovered_main\n{printed}\n#undef main\nint main(void) {{ int values[] = {{0, 1, -1, 2147483647}}; for (unsigned i = 0; i < 4; i++) if ((uint32_t)recovered_main(values[i], 0) != (uint32_t)values[i] + 7u) return 1; return 0; }}\n"
                );
                common::compiler::run_c("startup-main", &source);
            }
            let report = emulation::run(&binary, "main", &Options::default(), None).unwrap();
            assert_eq!(report.return_value, "0x7", "{report:?}");
        }
    }
}

#[test]
fn aarch64_runtime_startup_names_main() {
    let target = "aarch64-unknown-linux-gnu";
    let runtime = common::compiler::assembled_file(
        "aarch64-startup-runtime",
        target,
        ".text\n.globl __libc_start_main\n.type __libc_start_main,%function\n__libc_start_main: ret\n",
    );
    let library = common::compiler::link("aarch64-startup-library", &["-shared"], &[&runtime]);
    let assembly = ".text\n.globl _start\n_start:\n mov x29, #0\n mov x30, #0\n mov x5, x0\n ldr x1, [sp]\n add x2, sp, #8\n mov x6, sp\n adrp x0, called\n add x0, x0, :lo12:called\n mov x3, #0\n mov x4, #0\n bl __libc_start_main\n brk #0\n.globl called\n.type called,%function\ncalled:\n mov w0, #7\n ret\n";
    let object = common::compiler::assembled_file("aarch64-startup", target, assembly);
    let link = |flags: &[&str], object: &Path, runtime: &Path| {
        let mut all = vec!["--no-relax", "-e", "_start"];
        all.extend(flags);
        common::compiler::link("aarch64-startup-linked", &all, &[object, runtime])
    };
    let called = |path: &Path| {
        let bytes = fs::read(path).unwrap();
        let file = object::File::parse(bytes.as_slice()).unwrap();
        file.symbols()
            .find(|symbol| symbol.name().ok() == Some("called"))
            .unwrap()
            .address()
    };
    let address = called(&link(&[], &object, &library));
    let path = link(&["-s"], &object, &library);
    let binary = Binary::open(&path).unwrap();
    assert_eq!(binary.find("main").unwrap().addr, address);
    let output = Command::new(env!("CARGO_BIN_EXE_vlk"))
        .args(["--cache", "off", "--emulate"])
        .arg(&*path)
        .args(["main", "--json"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["returnValue"], "0x7");
    let static_address = called(&link(&[], &object, &runtime));
    let static_path = link(&["-s"], &object, &runtime);
    let static_binary = Binary::open(&static_path).unwrap();
    assert!(static_binary.image().stripped);
    assert_eq!(static_binary.find("main").unwrap().addr, static_address);
    let report = emulation::run(&static_binary, "main", &Options::default(), None).unwrap();
    assert_eq!(report.return_value, "0x7");
    let got_assembly = assembly
        .replace("adrp x0, called", "adrp x0, :got:called")
        .replace("add x0, x0, :lo12:called", "ldr x0, [x0, :got_lo12:called]");
    let got_object = common::compiler::assembled_file("aarch64-startup-got", target, &got_assembly);
    let got_path = link(&["-s"], &got_object, &library);
    let got_binary = Binary::open(&got_path).unwrap();
    assert_eq!(
        got_binary.find("main").unwrap().name.as_deref(),
        Some("main")
    );
    let report = emulation::run(&got_binary, "main", &Options::default(), None).unwrap();
    assert_eq!(report.return_value, "0x7");
}

#[test]
fn runtime_startup_names_main_on_every_architecture() {
    for (target, passes, body) in [
        (
            "riscv64-unknown-linux-gnu",
            " la a0, called\n call __libc_start_main\n ebreak\n",
            " li a0, 7\n ret\n",
        ),
        (
            "armv7-unknown-linux-gnueabihf",
            " ldr r0, =called\n bl __libc_start_main\n udf #0\n .ltorg\n",
            " mov r0, #7\n bx lr\n",
        ),
        (
            "mipsel-unknown-linux-gnu",
            " lui $a0, %hi(called)\n addiu $a0, $a0, %lo(called)\n jal __libc_start_main\n break\n",
            " li $v0, 7\n jr $ra\n",
        ),
        // The runtime takes the address of a structure, whose second word is `main`.
        (
            "powerpc-unknown-linux-gnu",
            " lis 8, addresses@ha\n addi 8, 8, addresses@l\n b __libc_start_main\naddresses:\n .long 0, called, 0, 0\n",
            " li 3, 7\n blr\n",
        ),
        (
            "powerpc64le-unknown-linux-gnu",
            " addis 2, 12, .TOC.-_start@ha\n addi 2, 2, .TOC.-_start@l\n addis 8, 2, addresses@toc@ha\n addi 8, 8, addresses@toc@l\n bl __libc_start_main\n nop\n .align 3\naddresses:\n .quad 0, called, 0, 0\n",
            " li 3, 7\n blr\n",
        ),
    ] {
        let assembly = |name: &str, body: &str| {
            format!(
                ".text\n.globl {name}\n.type {name},%function\n{name}:\n{body}.size {name}, .-{name}\n"
            )
        };
        let runtime = common::compiler::assembled_file(
            "every-startup-runtime",
            target,
            &assembly("__libc_start_main", body),
        );
        let library = common::compiler::link("every-startup-library", &["-shared"], &[&runtime]);
        let object = common::compiler::assembled_file(
            "every-startup",
            target,
            &format!("{}{}", assembly("_start", passes), assembly("called", body)),
        );
        let path = common::compiler::link(
            "every-startup-linked",
            &["-s", "-e", "_start"],
            &[&object, &library],
        );
        let binary = Binary::open(&path).unwrap();
        let main = binary
            .find("main")
            .unwrap_or_else(|error| panic!("{target}: {error}"));
        assert_ne!(Some(main.addr), binary.image().entry, "{target}");
        let report = emulation::run(&binary, "main", &Options::default(), None).unwrap();
        assert_eq!(report.return_value, "0x7", "{target}");
    }
}

#[test]
fn i386_runtime_startup_names_main() {
    let target = "i386-unknown-linux-gnu";
    let runtime = common::compiler::assembled_file(
        "i386-startup-runtime",
        target,
        ".text\n.globl __libc_start_main\n.type __libc_start_main,@function\n__libc_start_main: ret\n",
    );
    let library = common::compiler::link("i386-startup-library", &["-shared"], &[&runtime]);
    for (clobber, static_runtime) in [(false, false), (true, false), (false, true), (true, true)] {
        let assembly = if static_runtime {
            let extra = if clobber { "pop %eax\n" } else { "" };
            format!(
                ".text\n.globl _start\n_start:\n xor %ebp, %ebp\n pop %esi\n mov %esp, %ecx\n and $-16, %esp\n push %eax\n push %esp\n push %edx\n push $0\n push $0\n push %ecx\n push %esi\n push $called\n {extra} call __libc_start_main\n hlt\n.globl called\n.type called,@function\ncalled:\n mov $7, %eax\n ret\n"
            )
        } else {
            let extra = if clobber { "pop %eax\n" } else { "" };
            format!(
                ".text\n.globl _start\n_start:\n push $called\n {extra} call __libc_start_main@PLT\n hlt\n.globl called\n.type called,@function\ncalled:\n mov $7, %eax\n ret\n"
            )
        };
        let object = common::compiler::assembled_file("i386-startup", target, &assembly);
        let path = common::compiler::link(
            "i386-startup-linked",
            &["-s", "-e", "_start"],
            &[&object, if static_runtime { &runtime } else { &library }],
        );
        let binary = Binary::open(&path).unwrap();
        let found = binary.image().functions.values().any(|function| {
            function.name.as_deref() == Some("main")
                || function.aliases.iter().any(|name| name == "main")
        });
        assert_eq!(found, !clobber);
        if !clobber {
            let report = emulation::run(&binary, "main", &Options::default(), None).unwrap();
            assert_eq!(report.return_value, "0x7");
        }
    }
}

#[test]
fn stripped_freestanding_entry_uses_cli_fallback_and_keeps_name_lookup_strict() {
    let object = common::compiler::assembled_file(
        "entry",
        "x86_64-linux-gnu",
        ".text\n.globl _start\n_start: mov $7, %eax\nret\n",
    );
    let path = common::compiler::link("entry-linked", &["-s", "-e", "_start"], &[&object]);
    let output = Command::new(env!("CARGO_BIN_EXE_vlk"))
        .args(["--cache", "off", "-D"])
        .arg(&*path)
        .arg("main")
        .output()
        .expect("entry decompilation");
    assert!(output.status.success(), "{output:?}");
    let code = String::from_utf8(output.stdout).expect("entry text");
    assert!(
        code.contains("main was not identified; showing the entry function"),
        "{code}"
    );
    assert!(code.contains("return 7;"), "{code}");
    let binary = Binary::open(&path).expect("entry binary");
    let message = binary.find("main").unwrap_err().to_string();
    assert!(message.contains("binary is stripped"), "{message}");
    assert!(
        message.contains("use --functions to list addresses"),
        "{message}"
    );
    assert!(
        binary.find("main").is_err(),
        "the entry must not be renamed main"
    );

    let script = format!(
        "(() => {{ try {{ vlk.open({path:?}).getFunction('main'); }} catch (error) {{ return error.message; }} }})()",
        path = path.display().to_string()
    );
    let outcome = vlk::script::Engine::new().unwrap().run(&script, None);
    assert!(outcome.error.is_none(), "{:?}", outcome.error);
    assert!(
        outcome.output.contains("binary is stripped"),
        "{}",
        outcome.output
    );
    assert!(
        outcome.output.contains("use --functions to list addresses"),
        "{}",
        outcome.output
    );
}
