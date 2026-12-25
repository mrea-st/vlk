use rustc_hash::FxHashSet;

use super::decode::Xlen;
use super::{decode, text};
use crate::lift::testing;
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{Call, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

const RET: u32 = 0x0000_8067;
const NOP: u32 = 0x0000_0013;

fn jal(rd: u32, offset: i32) -> u32 {
    let offset = offset as u32;
    (offset >> 20 & 1) << 31
        | (offset >> 1 & 0x3ff) << 21
        | (offset >> 11 & 1) << 20
        | (offset >> 12 & 0xff) << 12
        | rd << 7
        | 0x6f
}

fn beqz(rs1: u32, offset: i32) -> u32 {
    let offset = offset as u32;
    (offset >> 12 & 1) << 31
        | (offset >> 5 & 0x3f) << 25
        | rs1 << 15
        | (offset >> 1 & 0xf) << 8
        | (offset >> 11 & 1) << 7
        | 0x63
}

fn addi(rd: u32, rs1: u32, immediate: i32) -> u32 {
    (immediate as u32 & 0xfff) << 20 | rs1 << 15 | rd << 7 | 0x13
}

fn code(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

fn function_starts(bytes: &[u8], base: u64, xlen: Xlen) -> Vec<u64> {
    crate::lift::scan::starts::function_starts(
        &super::units(bytes, base, xlen),
        base,
        bytes.len() as u64,
        &FxHashSet::default(),
    )
}

fn lifted(bytes: Vec<u8>) -> FunctionIr {
    testing::lifted(Isa::RiscV64, bytes)
}

#[test]
fn instructions_decode_to_their_usual_text() {
    for (bytes, expected) in [
        (&[0x33, 0x85, 0xa5, 0x00][..], "add a0, a1, a0"),
        (&[0x82, 0x80], "ret"),
        (&[0x13, 0x15, 0x05, 0x60], "clz a0, a0"),
        (&[0x33, 0x65, 0xb5, 0x20], "sh3add a0, a0, a1"),
        (&[0x13, 0x55, 0x85, 0x6b], "rev8 a0, a0"),
        (&[0x01, 0x00], "nop"),
        (&[0x41, 0x11], "addi sp, sp, -0x10"),
        (&[0x06, 0xe4], "sd ra, 0x8(sp)"),
        (&[0x13, 0x05, 0xb0, 0x07], "li a0, 0x7b"),
        (&[0x3b, 0x05, 0xb5, 0x00], "addw a0, a0, a1"),
        (&[0x53, 0x75, 0xb5, 0x02], "fadd.d fa0, fa0, fa1"),
        (&[0x73, 0x00, 0x00, 0x00], "ecall"),
        (&[0x2f, 0xa5, 0xc5, 0x00], "amoadd.w a0, a2, (a1)"),
    ] {
        let instruction = decode::decode(bytes, Xlen::Rv64).unwrap();
        assert_eq!(usize::from(instruction.length), bytes.len());
        assert_eq!(text::text(&instruction, 0x1000), expected);
    }
    assert_eq!(
        text::text(
            &decode::decode(&jal(0, -8).to_le_bytes(), Xlen::Rv64).unwrap(),
            0x1000
        ),
        "j 0xff8"
    );
    assert_eq!(
        text::text(
            &decode::decode(&beqz(10, 12).to_le_bytes(), Xlen::Rv64).unwrap(),
            0x1000
        ),
        "beqz a0, 0x100c"
    );
}

#[test]
fn words_no_extension_defines_do_not_decode() {
    for bytes in [
        &[0x00, 0x00][..],
        // A rounding mode that is reserved.
        &[0x53, 0x55, 0xb5, 0x02],
        // A longer encoding.
        &[0x1f, 0x00, 0x00, 0x00, 0x00, 0x00],
        // Half of a 32-bit instruction.
        &[0x33, 0x85],
        &[0x33],
        &[],
    ] {
        assert_eq!(decode::decode(bytes, Xlen::Rv64), None, "{bytes:x?}");
    }
}

#[test]
fn a_sweep_starts_functions_past_their_ends_and_not_inside_them() {
    for (name, words, expected) in [
        (
            // 0x00 f: beqz a0, +12; ret; nop; [0x0c] addi; ret
            // 0x14 g: addi; ret
            "past a return its own branch does not reach",
            vec![
                beqz(10, 12),
                RET,
                NOP,
                addi(10, 10, 1),
                RET,
                addi(10, 10, 2),
                RET,
            ],
            &[0x1014][..],
        ),
        (
            // 0x00 f: j h
            // 0x04 g: addi; ret
            // 0x0c h: addi; ret, reached only by the jump in f
            // 0x14 k: jal ra, m; ret
            // 0x1c m: beqz a0, +8; j +8 (to 0x28, in m); [0x24] ret; [0x28] ret
            "where another function jumps",
            vec![
                jal(0, 0x0c),
                addi(10, 10, 1),
                RET,
                addi(10, 10, 2),
                RET,
                jal(1, 0x08),
                RET,
                beqz(10, 8),
                jal(0, 8),
                RET,
                RET,
            ],
            &[0x1004, 0x100c, 0x1014, 0x101c],
        ),
        (
            // f: jal ra, +16 (a call that does not return); g: addi sp, sp,
            // -16; addi sp, sp, 16; ret; h: ret
            "a frame opened after a call",
            vec![jal(1, 16), addi(2, 2, -16), addi(2, 2, 16), RET, RET],
            &[0x1004, 0x1010],
        ),
        (
            // After a call that returns, the frame is closed, not opened.
            "a frame closed after a call",
            vec![jal(1, 16), addi(2, 2, 16), RET, NOP, RET],
            &[0x1010],
        ),
        (
            // add a5, a5, a4; jr a5; the cases follow.
            "the cases of a jump table",
            vec![0x00e7_87b3, 0x0007_8067, addi(10, 0, 1), RET],
            &[],
        ),
        (
            // ret; ebreak; csrw cycle, zero; two of c.ebreak; two of
            // c.unimp; addi; ret
            "past the traps that fill the space after a return",
            vec![
                RET,
                0x0010_0073,
                0xc000_1073,
                0x9002_9002,
                0,
                addi(10, 10, 1),
                RET,
            ],
            &[0x1014],
        ),
        (
            // jal ra, g; ret; g: ebreak
            "a called function that only traps",
            vec![jal(1, 8), RET, 0x0010_0073],
            &[0x1008],
        ),
        (
            // ld a5, 0(a0); jr a5 is a tail call.
            "past a jump through a loaded address",
            vec![0x0005_3783, 0x0007_8067, addi(10, 0, 1), RET],
            &[0x1008],
        ),
    ] {
        assert_eq!(
            function_starts(&code(&words), 0x1000, Xlen::Rv64),
            expected,
            "{name}"
        );
    }
}

#[test]
fn a_far_jump_goes_to_a_block_of_the_function() {
    // auipc t1, 0; jr 12(t1); li a0, 9; [0x0c] addi a0, a0, 1; ret
    let ir = lifted(code(&[
        0x0000_0317,
        0x00c3_0067,
        addi(10, 0, 9),
        addi(10, 10, 1),
        RET,
    ]));
    assert!(
        ir.code.blocks.iter().any(|block| block.start == 0x100c),
        "{}",
        ir.render()
    );
    assert!(matches!(
        ir.code.blocks[0].stmts.last(),
        Some(Stmt {
            kind: StmtKind::Br { target: 0x100c, .. },
            ..
        })
    ));
    assert!(matches!(
        eval::run(&ir, &testing::setup(&[(0, 5)])),
        eval::Outcome::Return { value: 6, .. }
    ));
}

#[test]
fn a_far_call_names_its_target() {
    // auipc ra, 0; jalr ra, 16(ra); ret
    let ir = lifted(code(&[0x0000_0097, 0x0100_80e7, RET]));
    assert!(
        ir.code.blocks[0].stmts.iter().any(|stmt| matches!(
            &stmt.kind,
            StmtKind::Call(Call {
                target: Some(0x1010),
                ..
            })
        )),
        "{}",
        ir.render()
    );
}

#[test]
fn the_global_pointer_is_read_from_the_startup_code() {
    // auipc gp, 0x2; addi gp, gp, -0x800; ret
    let mut image = Image::from_code(Isa::RiscV64, 0x1000, code(&[0x0000_2197, 0x8001_8193, RET]));
    assert_eq!(super::global_pointer_at_entry(&image), None);
    image.entry = Some(0x1000);
    assert_eq!(super::global_pointer_at_entry(&image), Some(0x2800));
    // addi a0, gp, 16 reads the address it names.
    image.global_pointer = Some(0x2800);
    let mut later = Image::from_code(Isa::RiscV64, 0x1000, code(&[0x0101_8513, RET]));
    later.global_pointer = Some(0x2800);
    let mut ir = FunctionIr::single_block(Isa::RiscV64, Vec::new());
    ir.code.blocks = crate::analysis::lifts::lift(
        &vlk_program::program::Program::new(later),
        0x1000,
        8,
        &FxHashSet::default(),
    )
    .unwrap();
    assert!(ir.render().contains("#0x2810"), "{}", ir.render());
}

#[test]
fn an_address_in_the_upper_half_is_a_negative_word() {
    // srai a0, gp, 4
    let mut image = Image::from_code(Isa::RiscV32, 0x1000, code(&[0x4041_d513, RET]));
    image.global_pointer = Some(0x8000_1800);
    let ir = testing::lifted_image(image);
    let outcome = eval::run(&ir, &testing::setup(&[]));
    assert!(
        matches!(
            outcome,
            eval::Outcome::Return {
                value: 0xf800_0180,
                ..
            }
        ),
        "{outcome:?}\n{}",
        ir.render()
    );
}

#[test]
fn control_register_accesses_are_machine_statements() {
    use vlk_ir::ir::MachineInstruction;
    // frcsr a0; fsrm a0, a1; csrci fflags, 1; ret
    let ir = lifted(code(&[0x0030_2573, 0x0025_9573, 0x0010_f073, RET]));
    let machine: Vec<_> = ir.code.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Machine {
                instruction,
                inputs,
                outputs,
                ..
            } => Some((*instruction, inputs.len(), outputs.len())),
            _ => None,
        })
        .collect();
    assert_eq!(
        machine,
        [
            (
                MachineInstruction::RiscvCsr {
                    register: 3,
                    change: 2
                },
                0,
                1
            ),
            (
                MachineInstruction::RiscvCsr {
                    register: 2,
                    change: 1
                },
                1,
                1
            ),
            (
                MachineInstruction::RiscvCsr {
                    register: 1,
                    change: 3
                },
                1,
                0
            ),
        ],
        "{}",
        ir.render()
    );
    assert!(
        !ir.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. }))
    );
    let printed = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    for expected in ["csrr %0, 0x3", "csrrw %0, 0x2, %1", "csrc 0x1, %0"] {
        assert!(printed.contains(expected), "{printed}");
    }
}

#[test]
fn only_a_write_to_a_read_only_status_register_traps() {
    for (word, traps) in [
        // csrw cycle, zero; csrs cycle, a0; csrci cycle, 1
        (0xc000_1073, true),
        (0xc005_2073, true),
        (0xc000_f073, true),
        // csrr a0, cycle; csrw fflags, a0
        (0xc000_2573, false),
        (0x0015_1073, false),
    ] {
        let ir = lifted(code(&[word, RET]));
        let ends = matches!(
            ir.code.blocks[0].stmts.last().map(|stmt| &stmt.kind),
            Some(StmtKind::Trap(_))
        );
        assert_eq!(ends, traps, "{word:#x}: {}", ir.render());
    }
}

#[test]
fn a_static_rounding_mode_rounds_the_operation() {
    use vlk_ir::ir::{Expr, Operation, RoundedOperation, Rounding};
    use vlk_types::types::Precision;
    fn applied(expr: &Expr, operations: &mut Vec<Operation>) {
        if let Expr::Apply { op, .. } = expr {
            operations.push(*op);
        }
        for child in vlk_ir::ir::visit::children(expr) {
            applied(child, operations);
        }
    }
    // fadd.d fa0, fa0, fa1, rtz; fcvt.s.w fa0, a0, rup; fadd.d fa0, fa0, fa1, rmm;
    // fadd.d fa0, fa0, fa1; fcvt.d.w fa0, a0, rtz; ret
    let ir = lifted(code(&[
        0x02b5_1553,
        0xd005_3553,
        0x02b5_4553,
        0x02b5_7553,
        0xd205_1553,
        RET,
    ]));
    let mut operations = Vec::new();
    for stmt in &ir.code.blocks[0].stmts {
        assert!(!matches!(stmt.kind, StmtKind::Unsupported { .. }));
        for operand in stmt.operands() {
            applied(operand, &mut operations);
        }
    }
    let add = RoundedOperation::Add(Precision::Double);
    let rounded = |operation, rounding| Operation::Rounded {
        operation,
        rounding,
    };
    assert_eq!(
        operations,
        [
            rounded(add, Rounding::TowardZero),
            rounded(
                RoundedOperation::FromInteger {
                    signed: true,
                    bits: 32,
                    to: Precision::Single
                },
                Rounding::Up
            ),
            rounded(add, Rounding::NearestAway),
            Operation::FloatAdd(Precision::Double),
            Operation::IntToFloat {
                signed: true,
                bits: 32,
                to: Precision::Double
            },
        ],
        "{}",
        ir.render()
    );
    let printed = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
    for expected in [
        "#include <fenv.h>",
        "fesetround(FE_TOWARDZERO);",
        "volatile int32_t x = a;",
        "__asm__ (\"fadd.d %0, %1, %2, rmm\" : \"=f\"(result) : \"f\"(a), \"f\"(b));",
    ] {
        assert!(printed.contains(expected), "{printed}");
    }
}

#[test]
fn rv32_decodes_its_own_compressed_forms_and_no_rv64_ones() {
    for (bytes, rv32, rv64) in [
        (&[0x01, 0x28][..], "jal 0x1010", "sext.w a6, a6"),
        (&[0xc8, 0x61], "flw fa0, 0x4(a1)", "ld a0, 0x80(a1)"),
        (&[0xc8, 0xe1], "fsw fa0, 0x4(a1)", "sd a0, 0x80(a1)"),
        (&[0x22, 0x65], "flw fa0, 0x8(sp)", "ld a0, 0x8(sp)"),
        (&[0x2a, 0xe4], "fsw fa0, 0x8(sp)", "sd a0, 0x8(sp)"),
    ] {
        let text_of = |xlen| text::text(&decode::decode(bytes, xlen).unwrap(), 0x1000);
        assert_eq!(text_of(Xlen::Rv32), rv32, "{bytes:x?}");
        assert_eq!(text_of(Xlen::Rv64), rv64, "{bytes:x?}");
    }
    for bytes in [
        // ld, lwu, addw, slli by 32, fcvt.l.d and fmv.x.d.
        &[0x03, 0xb5, 0x05, 0x00][..],
        &[0x03, 0xe5, 0x05, 0x00],
        &[0x2d, 0x9d],
        &[0x02, 0x15],
        &[0x53, 0x75, 0x25, 0xc2],
        &[0x53, 0x05, 0x05, 0xe2],
    ] {
        assert!(decode::decode(bytes, Xlen::Rv64).is_some(), "{bytes:x?}");
        assert_eq!(decode::decode(bytes, Xlen::Rv32), None, "{bytes:x?}");
    }
}

#[test]
fn a_link_to_the_next_instruction_only_sets_the_link_register() {
    // jal ra, +4; mv a0, ra; ret
    let ir = lifted(code(&[jal(1, 4), addi(10, 1, 0), RET]));
    let outcome = eval::run(&ir, &testing::setup(&[]));
    assert!(
        matches!(&outcome, eval::Outcome::Return { value: 0x1004, calls, .. } if calls.is_empty()),
        "{outcome:?}\n{}",
        ir.render()
    );
}

#[test]
fn code_goes_on_past_bits_that_do_not_decode() {
    // A word of the space for custom instructions, and a reserved half word.
    for unknown in [&[0x0b, 0x00, 0x00, 0x00][..], &[0x00, 0x9c]] {
        let mut bytes = code(&[addi(10, 10, 1)]);
        bytes.extend_from_slice(unknown);
        bytes.extend(code(&[addi(10, 0, 6), RET]));
        assert_eq!(function_starts(&bytes, 0x1000, Xlen::Rv64), [0u64; 0]);
        let ir = lifted(bytes);
        let stmts: Vec<&Stmt> = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .collect();
        assert!(
            stmts.iter().any(
                |stmt| matches!(&stmt.kind, StmtKind::Unsupported { text, .. } if text.starts_with("undecodable"))
            ) && matches!(stmts.last(), Some(Stmt { kind: StmtKind::Ret { .. }, .. })),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn every_word_that_decodes_can_be_lifted() {
    for isa in [Isa::RiscV32, Isa::RiscV64] {
        let program = Program::new(Image::from_code(isa, 0x1000, Vec::new()));
        let lift = |word: u32| {
            if let Some(instruction) = decode::decode(&word.to_le_bytes(), Xlen::of(isa)) {
                text::text(&instruction, 0x1000);
                let step = super::Step {
                    instruction,
                    far: None,
                };
                super::Lifter::new(&program).instruction(&step, 0x1000);
            }
        };
        for word in 0..=u32::from(u16::MAX) {
            lift(word);
        }
        // The upper seven bits, function and opcode, with an rs2 that some
        // instructions use to tell them apart.
        for operation in 0..1 << 17 {
            for rs2 in 0..32 {
                lift(
                    (operation >> 10) << 25
                        | rs2 << 20
                        | 11 << 15
                        | (operation >> 7 & 7) << 12
                        | 10 << 7
                        | operation & 0x7f,
                );
            }
        }
    }
}

#[test]
fn a_branch_to_itself_in_an_object_leaves_only_where_the_linker_fills_it() {
    for (filled, target, leaves) in [
        (false, None, false),
        (true, None, true),
        // A function whose jump to its own start has a relocation.
        (true, Some(0), false),
    ] {
        let mut image = Image::from_code(Isa::RiscV64, 0, jal(0, 0).to_le_bytes().to_vec());
        image.relocatable = true;
        if filled {
            image.relocated.fields.insert(0);
        }
        image.relocations.extend(target.map(|target| (0, target)));
        let program = Program::new(image);
        let blocks =
            crate::analysis::lifts::lift(&program, 0, 4, &FxHashSet::default()).expect("a lift");
        let last = blocks[0].stmts.last().map(|stmt| &stmt.kind);
        if leaves {
            assert!(matches!(last, Some(StmtKind::Ret { .. })), "{last:?}");
        } else {
            assert_eq!(last, Some(&StmtKind::Br { target: 0 }));
        }
    }
}
