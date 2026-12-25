use crate::common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use serde_json::json;
use vlk::emulation;
use vlk::ir::{Expr, StmtKind};
use vlk::service::Binary;
use vlk::symbolic;

fn fixtures() -> &'static Path {
    static DIRECTORY: OnceLock<PathBuf> = OnceLock::new();
    DIRECTORY.get_or_init(|| common::built("make_raw_linux_fixtures.sh", &[]))
}

fn symbol(path: &Path, name: &str) -> u64 {
    use object::{Object, ObjectSymbol};
    let data = std::fs::read(path).expect("the fixture reads");
    let file = object::File::parse(&*data).expect("the fixture is an object file");
    file.symbols()
        .find(|symbol| symbol.name() == Ok(name))
        .unwrap_or_else(|| panic!("no symbol {name}"))
        .address()
}

/// `code` with the variable it names for `address` at that address.
fn placed(code: &str, address: u64) -> String {
    let note = format!("/* address: {address:#x} */\n");
    let name = format!("g_{address:x}");
    let define = format!("#define {name} (*(__typeof__({name}) *){address:#x}ul)\n");
    code.replacen(&note, &format!("{note}{define}"), 1)
}

/// A program that prints the system calls `io_entry` makes and what it returns:
/// the call numbered `read` gives 3, and the other 7 and then the error `EFAULT`.
fn recorded_system_calls(code: &str, read: u64) -> String {
    format!(
        "#include <errno.h>
#include <stdio.h>
#include <unistd.h>
static int failing;
static long recorded(long number, long first, long second, long third) {{
    printf(\"%ld %ld %ld %ld\\n\", number, first, second, third);
    if (number == {read})
        return 3;
    if (!failing)
        return 7;
    errno = EFAULT;
    return -1;
}}
#define syscall(number, first, second, third) \\
    recorded(number, (long)(first), (long)(second), (long)(third))
{code}
int main(void) {{
    for (; failing < 2; failing++)
        printf(\"returned %d\\n\", (int)io_entry());
    return 0;
}}
"
    )
}

#[test]
fn linux_syscalls_capture_short_reads_writes_exit_and_unknown_numbers() {
    for (arch, read, write) in [("x86_64", 0, 1), ("i386", 3, 4), ("aarch64", 63, 64)] {
        let mut binary = Binary::open(&fixtures().join(format!("{arch}.elf"))).expect("ELF opens");
        for input in ["", "a", "abcd", "abcdef"] {
            let options =
                serde_json::from_value(json!({"stdin": {"text": input}})).expect("I/O options");
            let report =
                emulation::run(&binary, "io_entry", &options, None).expect("emulation starts");
            assert_eq!(report.reason, "return", "{arch}: {:?}", report.error);
            assert_eq!(report.stdout, &input[..input.len().min(4)]);
        }
        for name in ["terminate", "terminate_group"] {
            let report =
                emulation::run(&binary, name, &Default::default(), None).expect("emulation starts");
            assert_eq!(report.reason, "exit", "{arch}: {:?}", report.error);
        }
        let report = emulation::run(&binary, "unknown", &Default::default(), None)
            .expect("emulation starts");
        assert!(
            report
                .error
                .as_deref()
                .is_some_and(|error| error.contains("unsupported Linux syscall 9999")),
            "{arch}: {report:?}"
        );
        let address = binary.find("io_entry").expect("entry exists").addr;
        let code = binary.decompile(address, None).expect("entry renders");
        assert!(!code.contains("unsupported"), "{arch}: {code}");
        common::compiler::compiles(arch, &code);
        let buffer = symbol(&fixtures().join(format!("{arch}.elf")), "buffer");
        let calls = format!("{read} 0 {buffer} 4\n{write} 1 {buffer} 3\n");
        assert_eq!(
            common::compiler::run_c(arch, &recorded_system_calls(&placed(&code, buffer), read)),
            format!("{calls}returned 7\n{calls}returned -14\n"),
            "{arch}: {code}"
        );
        let options = serde_json::from_value(json!({"stdin": 4, "returns": {"eq": 4}}))
            .expect("symbolic I/O options");
        let report =
            symbolic::explore(&binary, "io_entry", &options, None).expect("symbolic I/O starts");
        assert!(
            report.found,
            "{arch}: {} {:?}",
            report.reason, report.diagnostics
        );
        let inputs = report.inputs.expect("symbolic input exists");
        assert_eq!(inputs.stdout, inputs.stdin, "{arch}");
        if arch == "i386" {
            let options = serde_json::from_value(json!({"stdin": 4, "returns": {"eq": 4}}))
                .expect("nested syscall options");
            let report = symbolic::explore(&binary, "nested", &options, None)
                .expect("nested syscall exploration");
            assert!(report.found, "{} {:?}", report.reason, report.diagnostics);
        }
        for name in ["terminate", "terminate_group", "unknown"] {
            let mut state = symbolic::State::new(&binary, name, &Default::default())
                .expect("symbolic state starts");
            match state.step(&binary, &[]) {
                Ok(symbolic::Step::Stopped(reason)) if name != "unknown" => {
                    assert_eq!(reason, symbolic::Stop::Exit)
                }
                Ok(symbolic::Step::Stopped(reason)) if name == "unknown" => {
                    assert!(
                        reason
                            .to_string()
                            .contains("unsupported Linux syscall 9999"),
                        "{reason}"
                    );
                }
                Err(error) if name == "unknown" => {
                    assert!(error.to_string().contains("unsupported Linux syscall 9999"))
                }
                _ => panic!("unexpected syscall outcome for {arch} {name}"),
            }
        }
    }
}

#[test]
fn raw_assembly_discovers_call_only_helper_and_explores_stdin() {
    let path = fixtures().join("raw.elf");
    let mut binary = Binary::open(&path).expect("assembly ELF opens");
    let frame = binary
        .find("frame_dummy")
        .expect("frame symbol exists")
        .clone();
    let helper = binary
        .image()
        .functions
        .values()
        .find(|function| {
            function.addr > frame.addr && function.addr < frame.addr + frame.size.unwrap()
        })
        .expect("call-only helper is discovered")
        .addr;
    let helper_code = binary.decompile(helper, None).expect("helper renders");
    assert!(!helper_code.contains("unsupported"), "{helper_code}");
    assert!(
        helper_code.contains("a0") && helper_code.contains("a3"),
        "{helper_code}"
    );
    let framed = binary
        .image()
        .functions
        .values()
        .find(|function| function.addr > helper && function.addr < frame.addr + frame.size.unwrap())
        .expect("framed call target is discovered")
        .addr;
    let params = &binary
        .analysis(framed, None)
        .expect("framed helper analyzes")
        .ir
        .declaration
        .params;
    assert_eq!(
        params.len(),
        1,
        "saved registers are not arguments: {params:?}"
    );
    assert_eq!(params[0].index, 0, "the helper reads rax");
    let main = binary.find("main").expect("main exists").addr;
    let code = binary.decompile(main, None).expect("main renders");
    let input = symbol(&path, "input");
    let analysis = binary.analysis(main, None).expect("main analyzes");
    let system_calls: Vec<_> = analysis
        .ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) if call.convention.is_system_call() => call.args.as_deref(),
            _ => None,
        })
        .collect();
    assert_eq!(
        system_calls,
        [&[0, 0, input, 128].map(Expr::number)[..]],
        "{code}"
    );
    assert!(code.contains("__builtin_memset"), "{code}");
    assert!(!code.contains("unsupported"), "{code}");
    let options =
        serde_json::from_value(json!({"stdin": {"text": "swordfish"}, "stepLimit": 200000}))
            .expect("I/O options");
    let report = emulation::run(&binary, "main", &options, None).expect("emulation starts");
    assert_eq!(report.stdout, "success\n", "{report:?}");
    let success = binary.find("success").expect("success exists").addr;
    let failure = binary.find("failure").expect("failure exists").addr;
    let setup = json!({"stdin": 9, "find": [format!("0x{success:x}")], "avoid": [format!("0x{failure:x}")], "stepLimit": 200000, "pathLimit": 4096});
    let options = serde_json::from_value(setup).expect("symbolic options");
    let report = symbolic::explore(&binary, "main", &options, None).expect("exploration starts");
    assert!(report.found, "{} {:?}", report.reason, report.diagnostics);
    let inputs = report.inputs.expect("found input");
    assert_eq!(inputs.stdin, b"swordfish");
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        use std::io::Write;
        use std::process::Stdio;
        let mut child = Command::new(&path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("native process starts");
        child
            .stdin
            .take()
            .expect("native stdin")
            .write_all(&inputs.stdin)
            .expect("input replays");
        let output = child.wait_with_output().expect("native process exits");
        assert!(output.status.success());
        assert_eq!(output.stdout, b"success\n");
    }
}

#[test]
fn raw_system_calls_read_write_and_end_the_program() {
    for arch in ["x86_64", "i386", "aarch64"] {
        let binary = Binary::open(&fixtures().join(format!("{arch}.elf"))).expect("the fixture");
        for (start, reason, text) in [
            ("io_entry", "return", "abcd"),
            ("terminate", "exit", ""),
            ("terminate_group", "exit", ""),
        ] {
            let options =
                serde_json::from_value(json!({"stdin": {"text": "abcd"}})).expect("the input");
            let report = emulation::run(&binary, start, &options, None).expect("emulation starts");
            assert_eq!(report.stdout, text, "{arch} {start}: {report:?}");
            assert_eq!(report.reason, reason, "{arch} {start}: {report:?}");
        }
    }
}

#[test]
#[cfg_attr(
    not(any(target_arch = "x86_64", target_os = "macos")),
    ignore = "requires native or translated x86-64 execution"
)]
fn printed_string_instructions_match_assembly_memory_flags_and_counts() {
    use std::fmt::Write as _;
    let mut binary = Binary::open(&fixtures().join("strings.elf")).expect("string fixture opens");
    let mut source = String::from("#include <stdint.h>\n#include <string.h>\n#include <stdio.h>\n");
    let mut checks = String::new();
    let functions: Vec<_> = binary
        .image()
        .functions
        .values()
        .filter_map(|function| {
            function
                .name
                .as_deref()
                .map(|name| (function.addr, name.to_owned()))
        })
        .collect();
    for (address, name) in functions {
        let code = binary
            .decompile(address, None)
            .expect("string operation renders");
        assert!(!code.contains("unsupported"), "{code}");
        let ir = &binary.analysis(address, None).expect("string analysis").ir;
        let first = ir.declaration.params[0].ty.to_string();
        let second = ir.declaration.params[1].ty.to_string();
        let renamed = code.replace(&format!("{name}("), &format!("{name}_c("));
        source.push_str(&renamed);
        writeln!(source, "extern uint64_t {name}(void *, void *, uint64_t);")
            .expect("native declaration");
        writeln!(checks, r#"
        for (unsigned seed = 0; seed < 16; seed++) {{
            for (unsigned count = 0; count <= 3; count++) {{
                unsigned char a[128], b[128], c[128], d[128];
                for (unsigned i = 0; i < 128; i++) {{
                    a[i] = c[i] = (unsigned char)(seed * 17 + i);
                    b[i] = d[i] = (unsigned char)(seed % 2 ? seed * 17 + i : i * 3);
                }}
                uint64_t expected = {name}(a + 64, b + 64, count);
                uint64_t actual = {name}_c(({first})(uintptr_t)(c + 64), ({second})(uintptr_t)(d + 64), count);
                if (actual != expected || memcmp(a, c, 128) || memcmp(b, d, 128)) {{
                    fprintf(stderr, "{name} seed=%u count=%u expected=%llu actual=%llu\n", seed, count, (unsigned long long)expected, (unsigned long long)actual);
                    return 1;
                }}
            }}
        }}
        "#).expect("native comparison");
    }
    writeln!(source, "int main(void) {{ {checks} return 0; }}").expect("comparison main");
    let path = fixtures().join("strings-rendered.c");
    std::fs::write(&path, source).expect("comparison source writes");
    let program = fixtures().join("strings-rendered");
    let mut compiler = Command::new("clang");
    if cfg!(target_os = "macos") {
        compiler.args(["-arch", "x86_64"]);
    }
    let output = compiler
        .args(["-std=c17", "-O1", "-Werror=implicit-function-declaration"])
        .arg(&path)
        .arg(fixtures().join("strings.S"))
        .arg("-o")
        .arg(&program)
        .output()
        .expect("comparison compiler starts");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = Command::new(&program)
        .output()
        .expect("native comparison starts");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
