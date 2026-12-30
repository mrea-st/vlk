//! Short ARM and Thumb functions, each beside what the manual says it
//! computes: run by the interpreter as they are lifted, and as printed C.

use crate::common;

use rustc_hash::FxHashSet;
use std::fmt::Write as _;
use vlk_arch::arch::RegisterIndex;

use vlk::eval;
use vlk::ir::{MachineInstruction, StmtKind};
use vlk::service::Binary;

pub struct Case {
    /// The instructions before the return, for both states. `THUMB` is 1 or 0.
    pub code: &'static str,
    pub arity: usize,
    pub expected: fn(&[u32]) -> u32,
    /// The result is a float, where any NaN stands for another.
    pub float: bool,
}

impl Case {
    pub const fn new(code: &'static str, arity: usize, expected: fn(&[u32]) -> u32) -> Self {
        Self {
            code,
            arity,
            expected,
            float: false,
        }
    }

    pub const fn float(code: &'static str, arity: usize, expected: fn(&[u32]) -> u32) -> Self {
        Self {
            float: true,
            ..Self::new(code, arity, expected)
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ByteOrder {
    Little,
    Big,
}

pub const CONVENTION: eval::Convention<'static> = eval::Convention {
    arguments: &[0, 1, 2, 3],
    clobbered: vlk::types::Registers::of(&[0, 1, 2, 3, 12, 14]),
};

/// What the argument registers a function does not take hold.
const OTHER: u32 = 0x1234_5678;

/// The functions `case_0` and on, and those of `helpers`, linked for one state
/// and byte order.
pub fn linked<'a>(
    name: &str,
    thumb: bool,
    order: ByteOrder,
    codes: impl IntoIterator<Item = &'a str>,
    helpers: &[(&str, &str)],
) -> Binary {
    let state = if thumb { "thumb" } else { "arm" };
    let mut assembly = format!(
        ".syntax unified\n.arch armv8-a\n.fpu neon-fp-armv8\n.{state}\n.set THUMB, {}\n.text\n",
        u32::from(thumb)
    );
    let cases = codes
        .into_iter()
        .enumerate()
        .map(|(index, code)| (format!("case_{index}"), code));
    let helpers = helpers
        .iter()
        .map(|(name, code)| ((*name).to_owned(), *code));
    for (function, code) in cases.chain(helpers) {
        if thumb {
            assembly.push_str(".thumb_func\n");
        }
        writeln!(
            assembly,
            ".global {function}\n.type {function}, %function\n{function}:\n{code}\nbx lr\n.size {function}, .-{function}"
        )
        .expect("a string grows");
    }
    // Big-endian code has its instructions little-endian, as Armv7 runs it.
    let (target, flags): (_, &[&str]) = if order == ByteOrder::Big {
        (
            "armebv7a-linux-gnueabihf",
            &["-m", "armelfb_linux_eabi", "--be8", "-e", "case_0"],
        )
    } else {
        (
            "armv7a-linux-gnueabihf",
            &["-m", "armelf_linux_eabi", "-e", "case_0"],
        )
    };
    let object = common::compiler::assembled_file(name, target, &assembly);
    let image = common::compiler::link(&format!("{name}-linked"), flags, &[&object]);
    Binary::open(&image).expect("the linked cases open")
}

/// What a read of the status register gives: every bit set, so that the flags the code
/// decides are seen to come from it and the others to count for nothing.
fn status(instruction: MachineInstruction, _: &[u64]) -> Result<Vec<u64>, &'static str> {
    match instruction {
        MachineInstruction::ArmSpecial { write: false, .. } => Ok(vec![0xffff_ffff]),
        _ => Err("another machine instruction"),
    }
}

/// Requires the interpreter to give what each case expects for each of its
/// `inputs`.
pub fn interpret(
    binary: &mut Binary,
    label: &str,
    cases: &[Case],
    inputs: impl Fn(usize) -> Vec<Vec<u32>>,
) {
    for (index, case) in cases.iter().enumerate() {
        let function = binary
            .find(&format!("case_{index}"))
            .expect("the case")
            .clone();
        let analysis = binary.analysis(function.addr, None);
        let mut ir = analysis.expect("the case is analyzed").ir.clone();
        *ir.code.blocks = vlk::analysis::lifts::lift(
            binary.program(),
            function.addr,
            function.size.expect("the size of the case"),
            &FxHashSet::default(),
        )
        .expect("the case lifts");
        assert!(
            !ir.code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(
                    &stmt.kind,
                    StmtKind::Unsupported { .. } | StmtKind::BrifFlags { .. }
                )),
            "{label} {}: {}",
            case.code,
            ir.render()
        );
        for arguments in inputs(case.arity) {
            let expected = (case.expected)(&arguments);
            let registers: Vec<(RegisterIndex, u64)> =
                (0..).zip(arguments.iter().map(|x| (*x).into())).collect();
            let setup = eval::Setup {
                convention: CONVENTION,
                registers: &registers,
                ..Default::default()
            };
            let result = eval::run_with_machine(&ir, &setup, &status);
            let nan = |bits: u32| f32::from_bits(bits).is_nan();
            assert!(
                matches!(result, eval::Outcome::Return { value, .. } if value as u32 == expected
                    || (case.float && nan(expected) && nan(value as u32))),
                "{label} {} for {arguments:#x?}: {result:?}, expected {expected:#x}\n{}",
                case.code,
                ir.render()
            );
        }
    }
}

/// Requires the same of the printed C, compiled and run with the C
/// functions of `prelude` it calls, and gives what was printed for each case.
pub fn run_printed(
    binary: &mut Binary,
    label: &str,
    prelude: &str,
    cases: &[Case],
    inputs: impl Fn(usize) -> Vec<Vec<u32>>,
) -> Vec<String> {
    let program = common::Program::default();
    let mut printed = Vec::new();
    let mut checks = String::new();
    for (index, case) in cases.iter().enumerate() {
        let name = format!("case_{index}");
        let address = binary.find(&name).expect("the case").addr;
        let code = program
            .decompile(binary, address, None)
            .expect("the case prints");
        assert!(!code.contains("unsupported"), "{label}: {code}");
        assert!(!code.contains("vlk_entry_stack_pointer"), "{label}: {code}");
        printed.push(code);
        let analysis = binary.analysis(address, None);
        let parameters = &analysis
            .expect("the case is analyzed")
            .ir
            .declaration
            .params;
        let arguments: Vec<String> = parameters
            .iter()
            .map(|parameter| match parameter.ty.precision() {
                // Its bits come in the register.
                Some(_) => format!("float_of(c[{}])", parameter.index),
                None => format!("c[{}]", parameter.index),
            })
            .collect();
        let mut table = String::new();
        for mut row in inputs(case.arity) {
            let expected = (case.expected)(&row);
            row.resize(4, OTHER);
            row.push(expected);
            let row: Vec<String> = row.iter().map(|x| format!("{x:#x}u")).collect();
            writeln!(table, "{{ {} }},", row.join(", ")).expect("a string grows");
        }
        writeln!(
            checks,
            "{{\n    static const uint32_t cases[][5] = {{\n{table}    }};\n    for (size_t i = 0; i < sizeof cases / sizeof *cases; i++) {{\n        const uint32_t *c = cases[i];\n        if (!same(bits({name}({})), c[4], {})) {{ printf(\"{name} %#x %#x %#x %#x\\n\", c[0], c[1], c[2], c[3]); return 1; }}\n    }}\n}}",
            arguments.join(", "),
            u32::from(case.float)
        )
        .expect("a string grows");
    }
    let program = format!(
        "#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n{}\n\
         static int nan_bits(uint32_t x) {{ return (x & 0x7fffffff) > 0x7f800000; }}\n\
         static float float_of(uint32_t x) {{ union {{ uint32_t bits; float value; }} u = {{ x }}; return u.value; }}\n\
         static uint32_t float_bits(float x) {{ union {{ float value; uint32_t bits; }} u = {{ x }}; return u.bits; }}\n\
         static uint32_t word_bits(uint64_t x) {{ return (uint32_t)x; }}\n\
         #define bits(x) _Generic((x), float: float_bits, default: word_bits)(x)\n\
         static int same(uint32_t result, uint32_t expected, int is_float) {{\n    \
         return result == expected || (is_float && nan_bits(result) && nan_bits(expected));\n}}\n\
         int main(void) {{\n{checks}return 0;\n}}\n",
        program.joined(&format!("{prelude}{}", printed.concat()))
    );
    common::compiler::run_c_with(label, &["-ffp-contract=off"], &program);
    printed
}
