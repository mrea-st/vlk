//! What the tests of several modules build functions with, and how they run printed code.

use std::io::Write;
use std::process::{Command, Stdio};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Expr, FunctionIr, RegRef, Stmt};

pub(crate) fn assign(index: RegisterIndex, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(index, 64), value)
}

/// A function of `blocks`, each 0x10 past the one before it.
pub(crate) fn function(isa: Isa, blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(isa, Vec::new());
    ir.code.blocks = (0u64..)
        .step_by(0x10)
        .zip(blocks)
        .map(|(start, stmts)| Block { start, stmts })
        .collect();
    ir
}

/// Compiles `source`, printed code between what a test adds, without a warning and runs it:
/// its `main` returns zero when all holds.
pub(crate) fn compile_and_run(name: &str, source: &str) {
    let executable = std::env::temp_dir().join(format!("vlk-{name}-{}", std::process::id()));
    let mut compiler = Command::new("clang")
        .args([
            "-std=c11",
            "-O2",
            "-fwrapv",
            "-fno-strict-aliasing",
            "-Werror",
        ])
        // A test may define what the printed code declares, and hold its structures in others.
        .args([
            "-Wno-deprecated-non-prototype",
            "-Wno-gnu-variable-sized-type-not-at-end",
        ])
        .args(["-x", "c", "-", "-o"])
        .arg(&executable)
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("a C compiler");
    let mut input = compiler.stdin.take().expect("piped");
    input.write_all(source.as_bytes()).expect("read whole");
    drop(input);
    let output = compiler.wait_with_output().expect("a C compiler");
    assert!(
        output.status.success(),
        "{}\n{source}",
        String::from_utf8_lossy(&output.stderr)
    );
    let status = Command::new(&executable).status().expect("a program");
    std::fs::remove_file(executable).expect("written above");
    assert!(status.success(), "{source}");
}
