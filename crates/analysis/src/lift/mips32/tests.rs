use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use super::{Half, decode, text};
use crate::lift::testing;
use vlk_arch::arch::mips32::{FP, GP, SP};
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::{Arguments, Further, Program};
use vlk_types::types::{CallKind, Convention};

const NOP: u32 = 0;
/// jr $ra
const RETURN: u32 = 0x03e0_0008;

fn code(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

fn function_starts(
    bytes: &[u8],
    base: u64,
    variant: decode::Variant,
    tabled: &FxHashSet<u64>,
) -> Vec<u64> {
    crate::lift::scan::starts::function_starts(
        &super::units(bytes, base, variant, &FxHashSet::default()),
        base,
        bytes.len() as u64,
        tabled,
    )
}

fn lifted(bytes: Vec<u8>) -> FunctionIr {
    testing::lifted(Isa::Mips32, bytes)
}

#[test]
fn instructions_decode_to_their_usual_text() {
    for (word, expected) in [
        (0x0085_1021u32, "addu $v0, $a0, $a1"),
        (0x27bd_ffe8, "addiu $sp, $sp, -0x18"),
        (0xafbf_0014, "sw $ra, 0x14($sp)"),
        (0x8f99_8018, "lw $t9, -0x7fe8($gp)"),
        (0x0320_f809, "jalr $t9"),
        (0x03e0_0008, "jr $ra"),
        (0x0000_0000, "nop"),
        (0x00a0_2025, "move $a0, $a1"),
        (0x1000_0003, "b 0x1010"),
        (0x0411_ffff, "bal 0x1000"),
        (0x1440_0002, "bnez $v0, 0x100c"),
        (0x0081_0018, "mult $a0, $at"),
        (0x7c82_0900, "ext $v0, $a0, 0x4, 0x2"),
        (0x3c02_0012, "lui $v0, 0x12"),
        (0x0000_000c, "syscall"),
        (0xcc84_0020, "pref 0x4, 0x20($a0)"),
        (0x049f_0000, "synci 0x0($a0)"),
        (0x7c02_103b, "rdhwr $v0, $2"),
    ] {
        let instruction = decode::decode_word(word, false).unwrap();
        assert_eq!(text::text(&instruction, 0x1000), expected, "{word:#x}");
    }
    assert_eq!(decode::decode_word(0x0000_0005, false), None);
    assert_eq!(decode::decode(&[0, 0], decode::Variant::default()), None);
}

#[test]
fn the_halves_of_an_unaligned_word_are_one_access_unless_something_comes_between() {
    for (name, words, whole) in [
        // lwr $v0, 0($a0); lwl $v0, 3($a0); jr $ra; nop
        (
            "lwr and lwl",
            &[0x9882_0000, 0x8882_0003, RETURN, NOP][..],
            true,
        ),
        // A half without its other half reads the aligned word and keeps
        // part of the register.
        ("lwr alone", &[0x9882_0000, RETURN, NOP], false),
        // lwl $v0, 3($a0); lw $t1, 0($sp); lwr $v0, 0($a0); jr $ra; nop
        (
            "a load from elsewhere between",
            &[0x8882_0003, 0x8fa9_0000, 0x9882_0000, RETURN, NOP],
            true,
        ),
        // sw $t1, 0($a1) could change the word.
        (
            "a store between",
            &[0x8882_0003, 0xaca9_0000, 0x9882_0000, RETURN, NOP],
            false,
        ),
        // addiu $a0, $a0, 4
        (
            "a change of the address between",
            &[0x8882_0003, 0x2484_0004, 0x9882_0000, RETURN, NOP],
            false,
        ),
        // addu $t1, $v0, $v0
        (
            "a use of the half-loaded value between",
            &[0x8882_0003, 0x0042_4821, 0x9882_0000, RETURN, NOP],
            false,
        ),
        // swl $v0, 3($a0); sw $t1, 8($a0); swr $v0, 0($a0)
        (
            "a store to other bytes from the same base",
            &[0xa882_0003, 0xac89_0008, 0xb882_0000, RETURN, NOP],
            true,
        ),
        // sw $t1, 2($a0)
        (
            "an overlapping store",
            &[0xa882_0003, 0xac89_0002, 0xb882_0000, RETURN, NOP],
            false,
        ),
        // lw $t1, 0($sp), which may read one half
        (
            "a load between the store halves",
            &[0xa882_0003, 0x8fa9_0000, 0xb882_0000, RETURN, NOP],
            false,
        ),
        // beqz $a1, <lwr>; nop; lwl; nop; lwr
        (
            "a branch to the second half",
            &[0x10a0_0003, NOP, 0x8882_0003, NOP, 0x9882_0000, RETURN, NOP],
            false,
        ),
        // beqz $a1, <lwr>; nop; lwl; lwr
        (
            "a branch to the second half next to the first",
            &[0x10a0_0002, NOP, 0x8882_0003, 0x9882_0000, RETURN, NOP],
            false,
        ),
    ] {
        let ir = lifted(code(words));
        let exprs = expressions(&ir.code.blocks);
        assert!(
            !ir.code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. })),
            "{name}\n{}",
            ir.render()
        );
        let aligned = exprs.iter().any(|expr| **expr == Expr::number(0xffff_fffc));
        assert_eq!(!aligned, whole, "{name}\n{}", ir.render());
    }
    // The word at 0x101 of the bytes 0x11, 0x22, ... at 0x100; between the halves of the
    // second and the third, sw $a1, 0($a1).
    for words in [
        &[0x9882_0000, 0x8882_0003, RETURN, NOP][..],
        &[0x8882_0003, 0xaca5_0000, 0x9882_0000, RETURN, NOP],
        &[
            &[0x8882_0003][..],
            &[0xaca5_0000; 20],
            &[0x9882_0000, RETURN, NOP],
        ]
        .concat(),
    ] {
        let ir = lifted(code(words));
        let registers = [(2, 0x101), (3, 0x200)];
        let unaligned = eval::Setup {
            memory: &[(0x100, 0x8877_6655_4433_2211), (0x200, 0)],
            ..testing::setup(&registers)
        };
        assert!(
            matches!(eval::run(&ir, &unaligned), eval::Outcome::Return { value, .. } if value & 0xffff_ffff == 0x5544_3322),
            "{}",
            ir.render()
        );
        use vlk_ir::ir::visit::{statement_reads_register, statement_writes_register};
        let result = vlk_arch::arch::RETURN;
        let mut first = ir.code.blocks[0].stmts.iter().filter(|stmt| {
            statement_reads_register(stmt, result) || statement_writes_register(stmt, result)
        });
        assert!(
            !statement_reads_register(first.next().expect("a write"), result),
            "{}",
            ir.render()
        );
    }
}

/// t9, which holds the address of the function it calls.
const T9: RegisterIndex = 15;

/// The constant the last assignment to `register` in `ir` writes.
fn constant_assigned(ir: &FunctionIr, register: RegisterIndex) -> Option<u64> {
    let last = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.index == register => Some(value),
            _ => None,
        })
        .next_back();
    match last {
        Some(Expr::Const(value, _)) => Some(*value),
        _ => None,
    }
}

#[test]
fn a_global_pointer_set_from_constants_is_known_where_it_is_read() {
    for (name, words, register, value) in [
        (
            // lui $gp, 0x5a; addiu $gp, $gp, 0x4c90; addiu $sp, $sp, -32;
            // sw $gp, 16($sp); lw $gp, 16($sp); addiu $v0, $gp, 4; jr $ra; nop
            "read back from the frame",
            &[
                0x3c1c_005a,
                0x279c_4c90,
                0x27bd_ffe0,
                0xafbc_0010,
                0x8fbc_0010,
                0x2782_0004,
                RETURN,
                NOP,
            ][..],
            0,
            0x5a_4c94,
        ),
        (
            // lui $gp, 0x1a; addiu $gp, $gp, 0x2a60; addu $gp, $gp, $t9;
            // addiu $v0, $gp, 4; jr $ra; nop
            "the sum of a constant and t9",
            &[
                0x3c1c_001a,
                0x279c_2a60,
                0x0399_e021,
                0x2782_0004,
                RETURN,
                NOP,
            ],
            0,
            0x1a_3a64,
        ),
        (
            // lui $v0, 2; addiu $v0, $v0, 0x10; addu $gp, $v0, $t9; jr $ra; nop
            "the sum of t9 and another register",
            &[0x3c02_0002, 0x2442_0010, 0x0059_e021, RETURN, NOP],
            GP,
            0x2_1010,
        ),
    ] {
        let ir = lifted(code(words));
        assert_eq!(
            constant_assigned(&ir, register),
            Some(value),
            "{name}\n{}",
            ir.render()
        );
        let (registers, _) = eval::state_after(&ir, &testing::setup(&[(T9, 0x1000)])).unwrap();
        assert_eq!(
            registers.get(&register).map(|value| value & 0xffff_ffff),
            Some(value),
            "{name}"
        );
    }
}

#[test]
fn a_jump_through_t9_is_a_jump_as_through_any_register() {
    // lw through a0, then jr: what it reads may be a function or the case of
    // a switch, which the analysis of the whole function tells apart.
    for words in [
        // lw $t9, 12($a0); jr $t9; nop
        [0x8c99_000c, 0x0320_0008, NOP],
        // lw $v0, 12($a0); jr $v0; nop
        [0x8c82_000c, 0x0040_0008, NOP],
    ] {
        let ir = lifted(code(&words));
        assert!(
            matches!(
                ir.code.blocks[0].stmts.last(),
                Some(Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                })
            ),
            "{}",
            ir.render()
        );
    }
    // lui $t9, 0x40; addiu $t9, $t9, 0x46a4; jr $t9; nop
    let ir = lifted(code(&[0x3c19_0040, 0x2739_46a4, 0x0320_0008, NOP]));
    assert!(
        matches!(
            ir.code.blocks[0].stmts.last(),
            Some(Stmt {
                kind: StmtKind::Br {
                    target: 0x40_46a4,
                    ..
                },
                ..
            })
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_sweep_starts_functions_past_their_ends_and_not_inside_them() {
    let plain = decode::Variant::default();
    let rows = [
        (
            // f: bal h; nop; jr $ra; nop; g: addiu; jr $ra; nop; h: jr $ra; nop
            "past the delay slot of a return",
            &[
                0x0411_0006,
                NOP,
                RETURN,
                NOP,
                0x2484_0001,
                RETURN,
                NOP,
                RETURN,
                NOP,
            ][..],
            plain,
            &[][..],
            &[0x1010, 0x101c][..],
        ),
        (
            // beqz $a0, +12; nop; jr $ra; nop; addiu; jr $ra; nop
            "a block a branch of the same function goes to",
            &[0x1080_0003, NOP, RETURN, NOP, 0x2484_0001, RETURN, NOP],
            plain,
            &[],
            &[],
        ),
        (
            // bnez $a1, +8; divu $zero, $a0, $a1; break 7; mflo $v0; jr $ra; nop
            "the break a division guards itself with, and what follows it",
            &[
                0x14a0_0002,
                0x0085_001b,
                0x0007_000d,
                0x0000_1012,
                RETURN,
                NOP,
            ],
            plain,
            &[],
            &[],
        ),
        (
            // f: bal h; nop; move $v0, $a0; jr $ra; nop; b to the move; nop;
            // h: jr $ra; nop
            "code past a return that jumps back into the function",
            &[
                0x0411_0006,
                NOP,
                0x0080_1025,
                RETURN,
                NOP,
                0x1000_fffc,
                NOP,
                RETURN,
                NOP,
            ],
            plain,
            &[],
            &[0x101c],
        ),
        (
            // jr $ra; nop; g: move $v0, $a0; b g; nop
            "a jump back to the code past a return",
            &[RETURN, NOP, 0x0080_1025, 0x1000_fffe, NOP],
            plain,
            &[],
            &[0x1008],
        ),
        (
            // b <test>; nop; body: lbu $v1, 0($v0); nop; test: bne $a2, $a0,
            // <body>; nop; jr $ra; nop
            "code the function before it jumps into",
            &[
                0x1000_0003,
                NOP,
                0x9043_0000,
                NOP,
                0x14c4_fffd,
                NOP,
                RETURN,
                NOP,
            ],
            plain,
            &[],
            &[],
        ),
        (
            // The same past a return, without the jump into it.
            "code past a return no jump goes into",
            &[RETURN, NOP, 0x9043_0000, NOP, 0x14c4_fffd, NOP, RETURN, NOP],
            plain,
            &[],
            &[0x1008],
        ),
        (
            // f: bal h; nop; jr $ra; nop; g: move $v0, $a0; jr $ra; nop;
            // h: jr $ra; nop, with g in a table of read-only data.
            "code that read-only data points at is a case",
            &[
                0x0411_0006,
                NOP,
                RETURN,
                NOP,
                0x0080_1025,
                RETURN,
                NOP,
                RETURN,
                NOP,
            ],
            plain,
            &[0x1010],
            &[0x101c],
        ),
        (
            // The same with g opening a frame: addiu $sp, $sp, -24
            "code that read-only data points at and that opens a frame",
            &[
                0x0411_0006,
                NOP,
                RETURN,
                NOP,
                0x27bd_ffe8,
                RETURN,
                NOP,
                RETURN,
                NOP,
            ],
            plain,
            &[0x1010],
            &[0x1010, 0x101c],
        ),
        (
            // jr $ra; nop; break; break; addiu; jr $ra; nop
            "past the traps that fill the space after a return",
            &[
                RETURN,
                NOP,
                0x0000_000d,
                0x0000_000d,
                0x2484_0001,
                RETURN,
                NOP,
            ],
            plain,
            &[],
            &[0x1010],
        ),
        (
            // bal g; nop; jr $ra; nop; g: break
            "a called function that only traps",
            &[0x0411_0003, NOP, RETURN, NOP, 0x0000_000d],
            plain,
            &[],
            &[0x1010],
        ),
        (
            // jr $v0; nop; break; the case: addiu; jr $ra; nop
            "a case past the trap after the jump of its switch",
            &[0x0040_0008, NOP, 0x0000_000d, 0x2484_0001, RETURN, NOP],
            plain,
            &[0x100c],
            &[],
        ),
        (
            // The same with padding before g.
            "code that read-only data points at past padding",
            &[
                0x0411_0007,
                NOP,
                RETURN,
                NOP,
                NOP,
                0x0080_1025,
                RETURN,
                NOP,
                RETURN,
                NOP,
            ],
            plain,
            &[0x1014],
            &[0x1014, 0x1020],
        ),
        (
            // jal h; nop; g: lui $gp, 0x5a; addiu $gp, $gp, 0x4c90; jr $ra; nop;
            // nop; nop; h: jr $ra; nop
            "code that sets gp after a call",
            &[
                0x0c00_0408,
                NOP,
                0x3c1c_005a,
                0x279c_4c90,
                RETURN,
                NOP,
                NOP,
                NOP,
                RETURN,
                NOP,
            ],
            plain,
            &[],
            &[0x1008, 0x1020],
        ),
        (
            // bal <next>; nop; lui $gp, ...; addiu $gp, ...: the code reads where
            // it runs, and goes on.
            "a call to the instruction past its slot",
            &[0x0411_0001, NOP, 0x3c1c_005a, 0x279c_4c90, RETURN, NOP],
            plain,
            &[],
            &[],
        ),
        (
            // bltzal $zero, +8; nop; move $v0, $ra; addiu $v0, $v0, 4; jr $ra; nop
            "the target of a call that never happens",
            &[0x0410_0002, NOP, 0x03e0_1025, 0x2442_0004, RETURN, NOP],
            plain,
            &[],
            &[],
        ),
        (
            // b <next>; nop; lui $gp, ...; addiu $gp, ...
            "code that sets gp after a branch to it",
            &[0x1000_0001, NOP, 0x3c1c_005a, 0x279c_4c90, RETURN, NOP],
            plain,
            &[],
            &[0x1008],
        ),
        (
            // bgez $zero, <next>; nop; lui $gp, ...; addiu $gp, ...
            "code that sets gp after the other unconditional branch to it",
            &[0x0401_0001, NOP, 0x3c1c_005a, 0x279c_4c90, RETURN, NOP],
            plain,
            &[],
            &[0x1008],
        ),
        (
            // b <next>; nop; move $v0, $a0; nop
            "code that does not set gp after a branch to it",
            &[0x1000_0001, NOP, 0x0080_1025, NOP, RETURN, NOP],
            plain,
            &[],
            &[],
        ),
        (
            // b <next>; nop; addiu $sp, $sp, -56; lui $gp, ...; addiu $gp, ...
            "code that sets gp after opening a frame",
            &[
                0x1000_0001,
                NOP,
                0x27bd_ffc8,
                0x3c1c_005a,
                0x279c_4c90,
                RETURN,
                NOP,
            ],
            plain,
            &[],
            &[0x1008],
        ),
        (
            // li $v0, 1; jrc $ra; then a function that opens a frame.
            "a release 6 compact return",
            &[
                0x2402_0001,
                COMPACT_RETURN,
                0x27bd_fff0,
                0x27bd_0010,
                COMPACT_RETURN,
            ],
            R6,
            &[],
            &[0x1008],
        ),
    ];
    for (name, words, variant, tabled, expected) in rows {
        let tabled = tabled.iter().copied().collect();
        let starts = function_starts(&code(words), 0x1000, variant, &tabled);
        assert_eq!(starts, expected, "{name}");
    }
}

#[test]
fn an_argument_the_callee_does_not_read_keeps_its_place() {
    // jal 0x1010; nop; jr $ra; nop; 0x1010: jr $ra; nop
    let words = [0x0c00_0404, NOP, RETURN, NOP, RETURN, NOP];
    let taken = |floats: usize| {
        let convention = Convention::O32;
        let read = [2, 5].into_iter().collect();
        let mut arguments = Arguments::leading(convention, 4, 0)
            .with_floats(&convention.float_arguments()[..floats]);
        arguments.read = Some(read);
        arguments.choose_places(convention, read);
        arguments
    };
    let arguments = |floats: usize| {
        let mut program =
            vlk_program::program::Program::new(Image::from_code(Isa::Mips32, 0x1000, code(&words)));
        program
            .image_mut()
            .functions
            .insert(0x1010, testing::function(0x1010));
        // The callee reads a0 and a3 of its four registers.
        let blocks = crate::analysis::lifts::lift_shared(&program, 0x1000, 0x10, &|_| {
            vlk_program::program::Summary {
                arguments: Some(taken(floats).into()),
                ..Default::default()
            }
        })
        .unwrap();
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match &stmt.kind {
                StmtKind::Call(call)
                    if let Call {
                        target: Some(0x1010),
                        args: Some(args),
                        ..
                    } = &**call =>
                {
                    Some(args.clone())
                }
                _ => None,
            })
            .unwrap()
    };
    let plain = arguments(0);
    assert_eq!(plain.len(), 4, "{plain:?}");
    // The caller hands on a3 as its own, so a1 and a2 are its own too.
    assert!(matches!(plain[1], vlk_ir::ir::Expr::Reg { index: 3, .. }));
    assert!(matches!(plain[2], vlk_ir::ir::Expr::Reg { index: 4, .. }));
    // Where float arguments take the place of general registers, the
    // call passes only what is read.
    assert_eq!(
        arguments(1)
            .iter()
            .filter(|arg| matches!(arg, vlk_ir::ir::Expr::Reg { index: 2..=5, .. }))
            .count(),
        2
    );
}

/// The kind and argument count of the call to 0x1040, a function that
/// takes a format as its first of four arguments, in the first `size`
/// bytes of `words` at 0x1000.
fn format_call(words: &[u32], size: u64) -> Option<(CallKind, usize)> {
    let mut program =
        vlk_program::program::Program::new(Image::from_code(Isa::Mips32, 0x1000, code(words)));
    program
        .image_mut()
        .functions
        .insert(0x1040, testing::function(0x1040));
    let blocks = crate::analysis::lifts::lift_shared(&program, 0x1000, size, &|_| {
        vlk_program::program::Summary {
            arguments: Some(
                Arguments {
                    further: Some(Further {
                        integers: true,
                        floats: false,
                    }),
                    ..Arguments::leading(Convention::O32, 1, 0)
                }
                .into(),
            ),
            ..Default::default()
        }
    })
    .unwrap();
    blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Call(call)
                if let Call {
                    kind,
                    target: Some(0x1040),
                    args: Some(args),
                    ..
                } = &**call =>
            {
                Some((*kind, args.len()))
            }
            _ => None,
        })
}

#[test]
fn a_format_set_across_a_block_start_counts_the_arguments() {
    // beqz $a1, <add>; lui $a0, 0; nop; lui $a0, 0; add: addiu $a0, $a0, 0x1030;
    // jal 0x1040; nop; jr $ra; nop; ...; 0x1030: "none"; 0x1040: jr $ra; nop
    let mut words = [0u32; 18];
    words[0] = 0x10a0_0003;
    words[1] = 0x3c04_0000;
    words[3] = 0x3c04_0000;
    words[4] = 0x2484_1030;
    words[5] = 0x0c00_0410;
    words[7] = RETURN;
    words[12] = u32::from_le_bytes(*b"none");
    words[16] = RETURN;
    assert_eq!(format_call(&words, 0x24), Some((CallKind::Invoke, 1)));
    // The branch's slot leaves another address in a0: what the caller sets,
    // and a1, which its own code reads.
    words[1] = 0x3c04_0001;
    assert_eq!(format_call(&words, 0x24), Some((CallKind::Invoke, 2)));
    // li $a3, 1 in the slot of the call: every register up to it.
    words[6] = 0x2407_0001;
    assert_eq!(format_call(&words, 0x24), Some((CallKind::Invoke, 4)));
}

#[test]
fn a_call_whose_address_is_set_across_a_block_start_names_its_callee() {
    // beqz $a0, <add>; lui $t9, 0; nop; lui $t9, 0; add: addiu $t9, $t9, 0x1028;
    // jalr $t9; nop; jr $ra; nop
    let words = [
        0x1080_0003,
        0x3c19_0000,
        NOP,
        0x3c19_0000,
        0x2739_1028,
        0x0320_f809,
        NOP,
        RETURN,
        NOP,
    ];
    let lift = |words: &[u32], noreturn: bool| {
        let bytes = code(words);
        let size = bytes.len() as u64;
        let mut program =
            vlk_program::program::Program::new(Image::from_code(Isa::Mips32, 0x1000, bytes));
        program
            .image_mut()
            .functions
            .insert(0x1028, testing::function(0x1028));
        let blocks = crate::analysis::lifts::lift_shared(&program, 0x1000, size, &|_| {
            vlk_program::program::Summary {
                noreturn,
                ..Default::default()
            }
        })
        .unwrap();
        blocks
            .iter()
            .flat_map(|block| block.stmts.iter().cloned())
            .collect::<Vec<Stmt>>()
    };
    let direct = |stmts: &[Stmt]| {
        stmts.iter().any(|stmt| {
            matches!(
                stmt.call(),
                Some(Call {
                    target: Some(0x1028),
                    ..
                })
            )
        })
    };
    let returning = lift(&words, false);
    assert!(direct(&returning), "{returning:?}");
    assert!(
        returning
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Ret { .. }))
    );
    let ending = lift(&words, true);
    assert!(direct(&ending), "{ending:?}");
    let call = ending
        .iter()
        .position(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
        .expect("call");
    assert!(matches!(
        ending.get(call + 1),
        Some(Stmt {
            kind: StmtKind::Trap(_),
            ..
        })
    ));
    // The branch's slot gives t9 another value: lui $t9, 1
    let mut other = words;
    other[1] = 0x3c19_0001;
    assert!(!direct(&lift(&other, false)));
    // Or leaves it as it was: nop
    other[1] = NOP;
    assert!(!direct(&lift(&other, false)));
}

/// The frame slot at sp + `offset`.
fn slot(offset: u64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(offset))
}

fn set(register: RegisterIndex, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(register, 64), value)
}

/// sp moved down by 0x40 (`Sub`) or back up (`Add`).
fn frame(op: BinOp) -> Stmt {
    set(SP, Expr::bin(op, Expr::reg(SP, 64), Expr::number(0x40)))
}

fn store(offset: u64, value: Expr, width: u8) -> Stmt {
    Stmt::store(slot(offset), value, width)
}

/// The word in the slot at sp + 0x20.
fn kept() -> Expr {
    Expr::load(slot(0x20), 4)
}

/// Every expression in `blocks`, subexpressions included.
fn expressions(blocks: &[Block]) -> Vec<&Expr> {
    let mut pending: Vec<&Expr> = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(|stmt| match &stmt.kind {
            StmtKind::Assign { value, .. } => vec![value],
            StmtKind::Store { addr, value, .. } => vec![addr, value],
            StmtKind::Brif { lhs, rhs, .. } => vec![lhs, rhs],
            StmtKind::BrIndirect { target, .. } => vec![target],
            _ => Vec::new(),
        })
        .collect();
    let mut all = Vec::new();
    while let Some(expr) = pending.pop() {
        pending.extend(vlk_ir::ir::visit::children(expr));
        all.push(expr);
    }
    all
}

#[test]
fn a_system_call_gives_its_error_flag_and_second_value() {
    // addiu $v0, $zero, 4004; syscall; jr $ra; nop
    let ir = lifted(code(&[0x2402_0fa4, 0x0000_000c, RETURN, NOP]));
    let outputs: Vec<RegisterIndex> = ir.code.blocks[0]
        .stmts
        .iter()
        .flat_map(Stmt::call_outputs)
        .map(|output| output.register)
        .collect();
    // v0, v1 and a3.
    assert_eq!(outputs, [0, 1, 5]);
}

/// The kernel reads the arguments past the fourth of an o32 call at 16($sp) and on.
#[test]
fn a_system_call_reads_its_further_arguments_on_the_stack() {
    // addiu $v0, $zero, 4210 (mmap2); syscall; jr $ra; nop
    let ir = lifted(code(&[0x2402_1072, 0x0000_000c, RETURN, NOP]));
    let args = ir.code.blocks[0]
        .stmts
        .iter()
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) => call.args.clone(),
            _ => None,
        })
        .expect("arguments");
    let word = |offset: u64| {
        Expr::load(
            Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(offset)),
            4,
        )
    };
    let registers = [0, 2, 3, 4, 5].map(|register| Expr::reg(register, 32));
    assert_eq!(args[..5], registers);
    assert_eq!(args[5..], [word(16), word(20)]);
}

#[test]
fn float_instructions_decode_to_their_usual_text() {
    for (word, expected) in [
        (0x4602_0100u32, "add.s $f4, $f0, $f2"),
        (0x4622_0103, "div.d $f4, $f0, $f2"),
        (0x4620_0104, "sqrt.d $f4, $f0"),
        (0x4600_0106, "mov.s $f4, $f0"),
        (0x4600_0121, "cvt.d.s $f4, $f0"),
        (0x4620_0120, "cvt.s.d $f4, $f0"),
        (0x4620_010d, "trunc.w.d $f4, $f0"),
        (0x4600_0124, "cvt.w.s $f4, $f0"),
        (0x4622_0036, "c.ole.d $f0, $f2"),
        (0x4602_0035, "c.ult.s $f0, $f2"),
        (0x4500_0002, "bc1f 0x100c"),
        (0x0081_1001, "movt $v0, $a0, $fcc0"),
        (0x00a0_1001, "movf $v0, $a1, $fcc0"),
        (0x4484_0000, "mtc1 $a0, $f0"),
        (0x4402_2000, "mfc1 $v0, $f4"),
        (0x4c42_0121, "madd.d $f4, $f2, $f0, $f2"),
        (0x4c00_1138, "nmsub.s $f4, $f0, $f2, $f0"),
    ] {
        let instruction = decode::decode_word(word, false).unwrap();
        assert_eq!(text::text(&instruction, 0x1000), expected, "{word:#x}");
    }
    assert_eq!(decode::decode_word(0x4600_0120, false), None);
    // mtc0 $zero, $12
    assert_eq!(decode::decode_word(0x4080_6000, false), None);
}

#[test]
fn a_conversion_rounds_as_the_control_register_was_just_told_to() {
    // cfc1 $v0, $31; ori $at, $v0, 3; xori $at, $at, 2; ctc1 $at, $31;
    // cvt.w.d $f0, $f0; ctc1 $v0, $31; mfc1 $v0, $f0; jr $ra; nop
    let words = [
        0x4442_f800,
        0x3441_0003,
        0x3821_0002,
        0x44c1_f800,
        0x4620_0024,
        0x44c2_f800,
        0x4402_0000,
        RETURN,
        NOP,
    ];
    // The control register reads as zero, and takes writes.
    let control = |_, inputs: &[u64]| Ok(if inputs.is_empty() { vec![0] } else { vec![] });
    let converted = |words: &[u32], value: f64| {
        let ir = lifted(code(words));
        let registers = [(vlk_arch::arch::mips32::F0, value.to_bits())];
        match eval::run_with_machine(&ir, &testing::setup(&registers), &control) {
            eval::Outcome::Return { value, .. } => Some(value as u32 as i32),
            eval::Outcome::Unknown(_) => None,
            other => panic!("{other:?}\n{}", ir.render()),
        }
    };
    let mut up = words;
    // xori $at, $at, 1 leaves 10: up.
    up[2] = 0x3821_0001;
    let mut unwritten = words;
    unwritten[3] = NOP;
    unwritten[5] = NOP;
    // The low two bits written are 01: toward zero. Unwritten, the
    // register keeps its nearest rounding.
    for (name, words, expected) in [
        ("toward zero", words, [2, 3, -2]),
        ("up", up, [3, 4, -2]),
        ("nearest", unwritten, [2, 4, -2]),
    ] {
        for (value, expected) in [2.5, 3.5, -2.5].into_iter().zip(expected) {
            assert_eq!(converted(&words, value), Some(expected), "{name} {value}");
        }
    }
    // Written from a register whose bits the code does not know, or to
    // another control register, the rounding is unknown.
    for (name, ctc1) in [("from a0", 0x44c4_f800), ("to register 28", 0x44c1_e000)] {
        let mut words = words;
        words[3] = ctc1;
        assert_eq!(converted(&words, 2.5), None, "{name}");
    }
}

#[test]
fn a_jump_to_a_function_that_takes_a_format_counts_its_arguments() {
    // lui $a0, 0; addiu $a0, $a0, 0x1030; j 0x1040; nop; ...;
    // 0x1030: "none"; 0x1040: jr $ra; nop
    let mut words = [0u32; 18];
    words[0] = 0x3c04_0000;
    words[1] = 0x2484_1030;
    words[2] = 0x0800_0410;
    words[12] = u32::from_le_bytes(*b"none");
    words[16] = RETURN;
    assert_eq!(format_call(&words, 0x10), Some((CallKind::Tail, 1)));
    // "%d%s": two more.
    words[12] = u32::from_le_bytes(*b"%d%s");
    assert_eq!(format_call(&words, 0x10), Some((CallKind::Tail, 3)));
    // An address that is not a string: what the caller sets.
    words[1] = 0x2484_2000;
    assert_eq!(format_call(&words, 0x10), Some((CallKind::Tail, 1)));
    // li $a3, 1 in the slot of the jump: every register up to it.
    words[3] = 0x2407_0001;
    assert_eq!(format_call(&words, 0x10), Some((CallKind::Tail, 4)));
}

fn lifted_r6(isa: Isa, words: &[u32]) -> FunctionIr {
    let mut image = Image::from_code(isa, 0x1000, code(words));
    image.mips.r6 = true;
    image.mips.wide_floats = true;
    testing::lifted_image(image)
}

const R6: decode::Variant = decode::Variant {
    big: false,
    wide: false,
    r6: true,
};
const R6_WIDE: decode::Variant = decode::Variant {
    big: false,
    wide: true,
    r6: true,
};
/// jrc $ra
const COMPACT_RETURN: u32 = 0xd81f_0000;

#[test]
fn release6_instructions_decode_to_their_usual_text() {
    for (word, wide, expected) in [
        (0x0085_10c5u32, false, "lsa $v0, $a0, $a1, 4"),
        (0x0085_1015, true, "dlsa $v0, $a0, $a1, 1"),
        (0x0080_1050, false, "clz $v0, $a0"),
        (0x0080_1053, true, "dclo $v0, $a0"),
        (0x0085_1098, false, "mul $v0, $a0, $a1"),
        (0x0085_10d8, false, "muh $v0, $a0, $a1"),
        (0x0085_1099, false, "mulu $v0, $a0, $a1"),
        (0x0085_10d9, false, "muhu $v0, $a0, $a1"),
        (0x0085_109a, false, "div $v0, $a0, $a1"),
        (0x0085_10da, false, "mod $v0, $a0, $a1"),
        (0x0085_109b, false, "divu $v0, $a0, $a1"),
        (0x0085_10db, false, "modu $v0, $a0, $a1"),
        (0x0085_10dc, true, "dmuh $v0, $a0, $a1"),
        (0x0085_10df, true, "dmodu $v0, $a0, $a1"),
        (0x0085_1035, false, "seleqz $v0, $a0, $a1"),
        (0x0085_1037, false, "selnez $v0, $a0, $a1"),
        (0x3c82_1234, false, "aui $v0, $a0, 0x1234"),
        (0x7482_1234, true, "daui $v0, $a0, 0x1234"),
        (0x0446_1234, true, "dahi $v0, 0x1234"),
        (0x045e_1234, true, "dati $v0, 0x1234"),
        (0x7c05_1020, false, "bitswap $v0, $a1"),
        (0x7c05_1024, true, "dbitswap $v0, $a1"),
        (0x7c85_1260, false, "align $v0, $a0, $a1, 1"),
        (0x7c85_12e4, true, "dalign $v0, $a0, $a1, 3"),
        (0x7c82_0436, false, "ll $v0, 0x8($a0)"),
        (0x7c82_fc26, false, "sc $v0, -0x8($a0)"),
        (0x7c82_0837, true, "lld $v0, 0x10($a0)"),
        (0xec40_0004, false, "addiupc $v0, 0x10"),
        (0xec48_0004, false, "lwpc $v0, 0x10"),
        (0xec50_0004, true, "lwupc $v0, 0x10"),
        (0xec58_0002, true, "ldpc $v0, 0x10"),
        (0xec5e_1234, false, "auipc $v0, 0x1234"),
        (0xec5f_1234, false, "aluipc $v0, 0x1234"),
        (0xc800_0003, false, "bc 0x1010"),
        (0xebff_ffff, false, "balc 0x1000"),
        (0x2085_0001, false, "beqc $a0, $a1, 0x1008"),
        (0x6085_0001, false, "bnec $a0, $a1, 0x1008"),
        (0x5c85_0001, false, "bltc $a0, $a1, 0x1008"),
        (0x5885_0001, false, "bgec $a0, $a1, 0x1008"),
        (0x1c85_0001, false, "bltuc $a0, $a1, 0x1008"),
        (0x1885_0001, false, "bgeuc $a0, $a1, 0x1008"),
        (0x20a4_0001, false, "bovc $a1, $a0, 0x1008"),
        (0x60a4_0001, false, "bnvc $a1, $a0, 0x1008"),
        (0xd880_0001, false, "beqzc $a0, 0x1008"),
        (0xf880_0001, false, "bnezc $a0, 0x1008"),
        (0x5804_0001, false, "blezc $a0, 0x1008"),
        (0x5884_0001, false, "bgezc $a0, 0x1008"),
        (0x5c04_0001, false, "bgtzc $a0, 0x1008"),
        (0x5c84_0001, false, "bltzc $a0, 0x1008"),
        (0x2004_0001, false, "beqzalc $a0, 0x1008"),
        (0x6004_0001, false, "bnezalc $a0, 0x1008"),
        (0x1804_0001, false, "blezalc $a0, 0x1008"),
        (0x1884_0001, false, "bgezalc $a0, 0x1008"),
        (0x1c04_0001, false, "bgtzalc $a0, 0x1008"),
        (0x1c84_0001, false, "bltzalc $a0, 0x1008"),
        (0xd804_0008, false, "jic $a0, 0x8"),
        (0xf804_fff8, false, "jialc $a0, -0x8"),
        (COMPACT_RETURN, false, "jrc $ra"),
        (0xf819_0000, false, "jalrc $t9"),
        (0x4522_0001, false, "bc1eqz $f2, 0x1008"),
        (0x45a2_0001, false, "bc1nez $f2, 0x1008"),
        (0x4684_1004, false, "cmp.lt.s $f0, $f2, $f4"),
        (0x46a4_1012, false, "cmp.une.d $f0, $f2, $f4"),
        (0x4604_1010, false, "sel.s $f0, $f2, $f4"),
        (0x4624_1014, false, "seleqz.d $f0, $f2, $f4"),
        (0x4624_1017, false, "selnez.d $f0, $f2, $f4"),
        (0x4604_1018, false, "maddf.s $f0, $f2, $f4"),
        (0x4624_1019, false, "msubf.d $f0, $f2, $f4"),
        (0x4604_101c, false, "min.s $f0, $f2, $f4"),
        (0x4604_101d, false, "mina.s $f0, $f2, $f4"),
        (0x4604_101e, false, "max.s $f0, $f2, $f4"),
        (0x4624_101f, false, "maxa.d $f0, $f2, $f4"),
        (0x4620_101a, false, "rint.d $f0, $f2"),
        (0x4600_101b, false, "class.s $f0, $f2"),
        (0x4620_0809, false, "trunc.l.d $f0, $f1"),
        (0x0410_0000, false, "bltzal $zero, 0x1004"),
        (0x0411_ffff, false, "bal 0x1000"),
        (0x03e0_0009, false, "jr $ra"),
    ] {
        let variant = if wide { R6_WIDE } else { R6 };
        let instruction = decode::decode(&word.to_le_bytes(), variant)
            .unwrap_or_else(|| panic!("{word:#x} does not decode"));
        assert_eq!(text::text(&instruction, 0x1000), expected, "{word:#x}");
    }
}

#[test]
fn release6_gives_new_instructions_the_encodings_of_removed_ones() {
    // addi $a1, $a0, 1 is bovc; beql is gone, as are mult, mfhi, the
    // multiply-add group, lwl, ll at its old place and c.lt.s.
    let removed = [
        0x1085_0001u32,
        0x5085_0001,
        0x0085_0018,
        0x0000_1010,
        0x7085_1002,
        0x8880_0000,
        0xc082_0000,
        0x4602_003c,
        0x4500_0002,
        0x4c42_0121,
    ];
    assert!(matches!(
        decode::decode(&0x20a4_0001u32.to_le_bytes(), R6)
            .unwrap()
            .op,
        decode::Op::CompactBranch { .. }
    ));
    assert!(matches!(
        decode::decode_word(0x20a4_0001, false).unwrap().op,
        decode::Op::Immediate(decode::Alu::Add)
    ));
    for word in &removed[1..] {
        assert_eq!(decode::decode(&word.to_le_bytes(), R6), None, "{word:#x}");
        assert!(decode::decode_word(*word, false).is_some(), "{word:#x}");
    }
    // The doubleword forms are MIPS64's alone.
    for word in [0x0085_10dcu32, 0x7482_1234, 0xec58_0002, 0x0085_1015] {
        assert_eq!(decode::decode(&word.to_le_bytes(), R6), None, "{word:#x}");
    }
    // beq stays as it was.
    assert_eq!(
        decode::decode(&removed[0].to_le_bytes(), R6),
        decode::decode_word(removed[0], false)
    );
}

#[test]
fn compact_calls_link_to_the_next_instruction() {
    // bgezalc $a0, +8; addiu $v0, $s0, 1; jrc $ra; ...: a call when a0 is
    // not negative, then s0 + 1 on return either way.
    let conditional = [0x1884_0002, 0x2602_0001, COMPACT_RETURN, NOP, NOP];
    // balc +8; addiu $v0, $s0, 1; jrc $ra; jrc $ra
    let always = [0xe800_0002, 0x2602_0001, COMPACT_RETURN, COMPACT_RETURN];
    for (name, words, a0, called) in [
        ("bgezalc taken", &conditional[..], 0, true),
        ("bgezalc not taken", &conditional[..], 0xffff_ffff, false),
        ("balc", &always[..], 0, true),
    ] {
        let ir = lifted_r6(Isa::Mips32, words);
        let registers = [(16, 5), (2, a0), (vlk_arch::arch::mips32::RA, 0x2000)];
        let outcome = eval::run(&ir, &testing::setup(&registers));
        let eval::Outcome::Return { value, calls, .. } = &outcome else {
            panic!("{name}: {outcome:?}\n{}", ir.render());
        };
        assert_eq!(*value & 0xffff_ffff, 6, "{name}");
        let targets: Vec<_> = calls.iter().map(|call| call.target).collect();
        let expected = if called { vec![Some(0x100c)] } else { vec![] };
        assert_eq!(targets, expected, "{name}");
    }
}

#[test]
fn release6_float_registers_each_hold_a_double_on_mips32() {
    // mov.d $f3, $f1; mfhc1 $v0, $f3; jrc $ra
    let ir = lifted_r6(Isa::Mips32, &[0x4620_08c6, 0x4462_1800, COMPACT_RETURN]);
    let f1 = vlk_arch::arch::mips32::F1;
    let outcome = eval::run(&ir, &testing::setup(&[(f1, 0x1234_5678_9abc_def0)]));
    assert!(
        matches!(outcome, eval::Outcome::Return { value, .. } if value & 0xffff_ffff == 0x1234_5678),
        "{outcome:?}\n{}",
        ir.render()
    );
}

#[test]
fn the_frame_pointer_written_from_itself_wraps_at_32_bits() {
    // addiu $fp, $fp, 1; beq $fp, $zero, +3; nop;
    // jr $ra; addiu $v0, $zero, 1; jr $ra; addiu $v0, $zero, 2
    let ir = lifted(code(&[
        0x27de_0001,
        0x13c0_0003,
        NOP,
        RETURN,
        0x2402_0001,
        RETURN,
        0x2402_0002,
    ]));
    let registers = [(FP, 0xffff_ffff)];
    assert!(
        matches!(eval::run(&ir, &testing::setup(&registers)), eval::Outcome::Return { value, .. } if value & 0xffff_ffff == 2),
        "{}",
        ir.render()
    );
}

/// Without a frame the frame pointer is one more saved register, and may
/// hold a negative number.
#[test]
fn the_frame_pointer_holds_a_signed_number_as_any_register_does() {
    for (name, words, expected) in [
        ("slti $v0, $fp, 5", &[0x2bc2_0005][..], 1u32),
        ("slt $v0, $zero, $fp", &[0x001e_102a], 0),
        ("sra $v0, $fp, 1", &[0x001e_1043], -3i32 as u32),
        (
            "addiu $a1, $zero, 2; div $zero, $fp, $a1; mflo $v0",
            &[0x2405_0002, 0x03c5_001a, 0x0000_1012],
            -3i32 as u32,
        ),
        // The branch skips the second write of $v0.
        (
            "addiu $v0, $zero, 1; bltz $fp, +2; nop; addiu $v0, $zero, 2",
            &[0x2402_0001, 0x07c0_0002, NOP, 0x2402_0002],
            1,
        ),
    ] {
        let ir = lifted(code(&[words, &[RETURN, NOP]].concat()));
        let registers = [(FP, u64::from(-6i32 as u32))];
        assert!(
            matches!(eval::run(&ir, &testing::setup(&registers)),
                eval::Outcome::Return { value, .. } if value as u32 == expected),
            "{name}: {}",
            ir.render()
        );
    }
}

/// The stores a function makes through a copy of the stack pointer, as
/// `move` and `addiu` make one, are at the stack addresses themselves.
#[test]
fn a_copy_of_the_stack_pointer_addresses_the_stack_as_it_does() {
    // move $v0, $sp; sw $a0, 16($v0); addiu $v1, $sp, 8; sw $a1, 4($v1);
    // addu $a2, $v1, $zero; sw $a2, 0($a2); jr $ra; nop
    let ir = lifted(code(&[
        0x03a0_1025,
        0xac44_0010,
        0x27a3_0008,
        0xac65_0004,
        0x0060_3021,
        0xacc6_0000,
        RETURN,
        NOP,
    ]));
    let addresses: Vec<&Expr> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Store { addr, .. } => Some(addr),
            _ => None,
        })
        .collect();
    let at = |register: RegisterIndex, offset: u64| {
        Expr::bin(BinOp::Add, Expr::reg(register, 64), Expr::number(offset))
    };
    // The IR numbers the registers from $v0.
    let (v0, v1, a2) = (0, 1, 4);
    assert_eq!(
        addresses,
        [&at(v0, 16), &at(v1, 4), &at(a2, 0)],
        "{}",
        ir.render()
    );
}

/// The frame pointer is kept whole where it is an offset of the stack pointer, and its
/// register holds the low word.
#[test]
fn a_move_if_zero_tests_the_word_the_frame_pointer_holds() {
    // addiu $fp, $sp, 16; movz $v0, $a1, $fp; jr $ra; nop
    let ir = lifted(code(&[0x27be_0010, 0x00be_100a, RETURN, NOP]));
    let ir = ir.render();
    assert!(ir.contains("(select.32 eq fp, "), "{ir}");
}

/// A copy of the frame pointer stays a 32-bit value: the frame pointer may
/// hold any value once a function uses it as an ordinary register.
#[test]
fn a_copy_of_the_frame_pointer_wraps_at_32_bits() {
    // move $v0, $fp; addiu $v0, $v0, 1; jr $ra; nop
    let ir = lifted(code(&[0x03c0_1025, 0x2442_0001, RETURN, NOP]));
    let registers = [(FP, 0xffff_ffff)];
    assert!(
        matches!(
            eval::run(&ir, &testing::setup(&registers)),
            eval::Outcome::Return { value: 0, .. }
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_global_pointer_kept_in_the_frame_goes_only_where_nothing_else_names_the_slot() {
    use crate::passes::global_pointer::drop_global_pointer_saves;
    const TABLE: u64 = 0x1_0110;
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 8]);
    image.global_pointer = Some(TABLE);
    let value = |value| Stmt::ret(value);
    let passed = |offset| Stmt::store(Expr::reg(4, 64), slot(offset), 4);
    for (name, stored, last, gone) in [
        ("another slot passed on", TABLE, passed(0x24), true),
        ("the slot passed on", TABLE, passed(0x20), false),
        ("its last byte passed on", TABLE, passed(0x23), false),
        ("the slot read", TABLE, value(kept()), false),
        ("another value", 0x1_0114, passed(0x24), false),
        ("a moved stack pointer", TABLE, frame(BinOp::Sub), false),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::Mips32,
            vec![store(0x20, Expr::number(stored), 4), last],
        );
        drop_global_pointer_saves(&mut ir, &image);
        assert_eq!(
            ir.code.blocks[0].stmts.len(),
            if gone { 1 } else { 2 },
            "{name}"
        );
        assert_eq!(
            ir.frame.saved_slots,
            if gone { vec![0x20] } else { vec![] },
            "{name}"
        );
    }
}

#[test]
fn a_link_to_the_instruction_it_returns_to_only_sets_the_link_register() {
    const MOVE: u32 = 0x03e0_1025; // move $v0, $ra
    for (name, ir, link) in [
        (
            "bal",
            lifted(code(&[0x0411_0001, NOP, MOVE, RETURN, NOP])),
            0x1008,
        ),
        (
            "jal",
            lifted(code(&[0x0c00_0402, NOP, MOVE, RETURN, NOP])),
            0x1008,
        ),
        (
            "balc",
            lifted_r6(Isa::Mips32, &[0xe800_0000, MOVE, COMPACT_RETURN]),
            0x1004,
        ),
    ] {
        let outcome = eval::run(&ir, &testing::setup(&[]));
        let eval::Outcome::Return { value, calls, .. } = &outcome else {
            panic!("{name}: {outcome:?}\n{}", ir.render());
        };
        assert_eq!(*value & 0xffff_ffff, link, "{name}");
        assert!(calls.is_empty(), "{name}: {calls:?}");
    }
}

/// What `code` returns, none where it traps, given what $v0, $a0 and $a1 hold.
fn returned(words: &[u32], [v0, a0, a1]: [u64; 3]) -> Option<u64> {
    let ir = lifted(code(words));
    let register = |number| vlk_arch::arch::mips32::slot(number).expect("a register");
    let registers = [(register(2), v0), (register(4), a0), (register(5), a1)];
    match eval::run(&ir, &testing::setup(&registers)) {
        eval::Outcome::Return { value, .. } => Some(value & 0xffff_ffff),
        eval::Outcome::Trap { .. } => None,
        other => panic!("{other:?}\n{}", ir.render()),
    }
}

#[test]
fn a_branch_to_a_delay_slot_runs_it_and_the_code_after_it() {
    // bnez $a1, 3f; nop; the branch to 6f; 3: addiu $v0, $v0, 5; jr $ra;
    // addiu $v0, $v0, 100; 6: jr $ra; nop
    for (name, branch, taken) in [
        ("b", 0x1000_0003, [true, true]),
        ("beqz", 0x1080_0003, [true, false]),
        ("beqzl", 0x5080_0003, [true, false]),
    ] {
        let words = [
            0x14a0_0002,
            NOP,
            branch,
            0x2442_0005,
            RETURN,
            0x2442_0064,
            RETURN,
            NOP,
        ];
        for (a0, taken) in [0, 1].into_iter().zip(taken) {
            let expected = match (taken, name) {
                (true, _) => 6,
                (false, "beqzl") => 101,
                (false, _) => 106,
            };
            assert_eq!(returned(&words, [1, a0, 0]), Some(expected), "{name} {a0}");
            assert_eq!(returned(&words, [1, a0, 1]), Some(106), "into {name}");
        }
    }
}

#[test]
fn a_trap_in_the_slot_of_a_likely_branch_goes_on_to_its_target() {
    // beqzl $a0, 4f; teq $a1, $zero; jr $ra; li $v0, 1; 4: jr $ra; li $v0, 2
    let words = [
        0x5080_0003,
        0x00a0_0034,
        RETURN,
        0x2402_0001,
        RETURN,
        0x2402_0002,
    ];
    for (a0, a1, expected) in [(0, 1, Some(2)), (0, 0, None), (1, 0, Some(1))] {
        assert_eq!(returned(&words, [0, a0, a1]), expected, "{a0} {a1}");
    }
}

#[test]
fn a_conditional_link_calls_only_when_its_condition_holds() {
    const COUNT: u32 = 0x2610_0001; // addiu $s0, $s0, 1
    const RESULT: u32 = 0x2602_0000; // addiu $v0, $s0, 0
    for (name, branch, slot, a0, called, counted) in [
        ("bltzal taken", 0x0490_0003, COUNT, 0xffff_ffff, 1, 6),
        ("bltzal not taken", 0x0490_0003, COUNT, 0, 0, 6),
        ("bgezal taken", 0x0491_0003, COUNT, 0, 1, 6),
        ("bgezal not taken", 0x0491_0003, COUNT, 0xffff_ffff, 0, 6),
        // The slot of a likely branch runs only when the branch is taken.
        ("bltzall taken", 0x0492_0003, COUNT, 0xffff_ffff, 1, 6),
        ("bltzall not taken", 0x0492_0003, COUNT, 0, 0, 5),
        ("bgezall taken", 0x0493_0003, COUNT, 0, 1, 6),
        ("bgezall not taken", 0x0493_0003, COUNT, 0xffff_ffff, 0, 5),
        // li $a0, 0 in the slot, past the test.
        (
            "the slot writes what is tested",
            0x0490_0003,
            0x2404_0000,
            0xffff_ffff,
            1,
            5,
        ),
    ] {
        let ir = lifted(code(&[branch, slot, RESULT, RETURN, NOP]));
        let outcome = eval::run(&ir, &testing::setup(&[(16, 5), (2, a0)]));
        let eval::Outcome::Return { value, calls, .. } = &outcome else {
            panic!("{name}: {outcome:?}\n{}", ir.render());
        };
        assert_eq!(*value & 0xffff_ffff, counted, "{name}\n{}", ir.render());
        let targets: Vec<_> = calls.iter().map(|call| call.target).collect();
        assert_eq!(
            targets,
            vec![Some(0x1010); called],
            "{name}\n{}",
            ir.render()
        );
    }
    // The link is written whether or not the branch is taken:
    // bltzal $a0; nop; move $v0, $ra; jr $ra; nop
    let ir = lifted(code(&[0x0490_0003, NOP, 0x03e0_1025, RETURN, NOP]));
    assert!(matches!(
        eval::run(&ir, &testing::setup(&[(2, 0)])),
        eval::Outcome::Return { value: 0x1008, .. }
    ));
}

#[test]
fn a_conditional_trap_ends_the_run_when_its_test_holds() {
    for (name, trap, traps) in [
        // a0 = 4, 5, 6, -1 against a1 = 5 or the immediate 5.
        ("tge", 0x0085_0030, [false, true, true, false]),
        ("tgeu", 0x0085_0031, [false, true, true, true]),
        ("tlt", 0x0085_0032, [true, false, false, true]),
        ("tltu", 0x0085_0033, [true, false, false, false]),
        ("teq", 0x0085_0034, [false, true, false, false]),
        ("tne", 0x0085_0036, [true, false, true, true]),
        ("tgei", 0x0488_0005, [false, true, true, false]),
        ("tgeiu", 0x0489_0005, [false, true, true, true]),
        ("tlti", 0x048a_0005, [true, false, false, true]),
        ("tltiu", 0x048b_0005, [true, false, false, false]),
        ("teqi", 0x048c_0005, [false, true, false, false]),
        ("tnei", 0x048e_0005, [true, false, true, true]),
        ("teq of a register with itself", 0x0084_0034, [true; 4]),
    ] {
        // the trap; li $v0, 1; jr $ra; nop
        let words = [trap, 0x2402_0001, RETURN, NOP];
        let ir = lifted(code(&words));
        for (a0, traps) in [4, 5, 6, 0xffff_ffff].into_iter().zip(traps) {
            let outcome = eval::run(&ir, &testing::setup(&[(2, a0), (3, 5)]));
            assert!(
                match outcome {
                    eval::Outcome::Trap { .. } => traps,
                    eval::Outcome::Return { value, .. } => !traps && value & 0xffff_ffff == 1,
                    eval::Outcome::Unknown(_) => false,
                },
                "{name} {a0:#x} {outcome:?}\n{}",
                ir.render()
            );
        }
        let starts = function_starts(
            &code(&words),
            0x1000,
            decode::Variant::default(),
            &FxHashSet::default(),
        );
        assert_eq!(starts.contains(&0x1004), traps == [true; 4], "{name}");
    }
}

#[test]
fn a_trap_on_a_zero_divisor_beside_its_division_is_the_division() {
    // divu $zero, $a0, $a1; teq $a1, $zero, 7; mflo $v0; jr $ra; nop
    const DIVIDE: u32 = 0x0085_001b;
    const GUARD: u32 = 0x00a0_01f4;
    for (words, traps) in [
        ([DIVIDE, GUARD, 0x0000_1012, RETURN, NOP], 0),
        ([GUARD, DIVIDE, 0x0000_1012, RETURN, NOP], 1),
        // teq $a0, $zero, 7 tests what is divided.
        ([DIVIDE, 0x0080_01f4, 0x0000_1012, RETURN, NOP], 1),
    ] {
        let ir = lifted(code(&words));
        let found = ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Trap(_)))
            .count();
        assert_eq!(found, traps, "{}", ir.render());
    }
}

#[test]
fn code_goes_on_past_a_word_that_does_not_decode() {
    // addiu $v0, $v0, 1; a word of no base instruction; li $v0, 6; jr $ra; nop
    let words = [0x2442_0001, 0x7800_0006, 0x2402_0006, RETURN, NOP];
    let ir = lifted(code(&words));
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
    let starts = function_starts(
        &code(&words),
        0x1000,
        decode::Variant::default(),
        &FxHashSet::default(),
    );
    assert_eq!(starts, [0u64; 0]);
}

#[test]
fn a_double_fills_one_register_where_registers_are_wide() {
    // add.d $f1, $f3, $f5; mfc1 $v0, $f1; jr $ra; nop
    let words = [0x4625_1840, 0x4402_0800, RETURN, NOP];
    let mut image = Image::from_code(Isa::Mips32, 0x1000, code(&words));
    image.mips.wide_floats = true;
    let ir = testing::lifted_image(image);
    let registers = [
        (vlk_arch::arch::mips32::F1 + 1, 1.5f64.to_bits()),
        (vlk_arch::arch::mips32::F1 + 2, 0.1f64.to_bits()),
    ];
    let eval::Outcome::Return { value, .. } = eval::run(&ir, &testing::setup(&registers)) else {
        panic!("{}", ir.render());
    };
    assert_eq!(
        value,
        (1.5f64 + 0.1).to_bits() & 0xffff_ffff,
        "{}",
        ir.render()
    );
}

#[test]
fn code_goes_on_past_a_transfer_with_another_in_its_delay_slot() {
    // b +2; b +1; nop; li $v0, 6; jr $ra; nop
    let ir = lifted(code(&[
        0x1000_0002,
        0x1000_0001,
        NOP,
        0x2402_0006,
        RETURN,
        NOP,
    ]));
    let stmts: Vec<&Stmt> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .collect();
    assert!(
        matches!(
            stmts.first(),
            Some(Stmt {
                kind: StmtKind::Unsupported { .. },
                ..
            })
        ) && matches!(
            stmts.last(),
            Some(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_break_in_a_delay_slot_is_shown() {
    let ir = lifted(code(&[RETURN, 0x0000_000d]));
    assert!(
        matches!(
            ir.code.blocks[0].stmts.as_slice(),
            [
                Stmt {
                    kind: StmtKind::Unsupported { text, .. },
                    ..
                },
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                }
            ] if text.starts_with("break")
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_load_reads_the_table_only_through_the_global_pointer() {
    // sw $gp, 16($sp); lw $a0, 0x20($gp); lw $a0, 0x20($a1); lw $t0, 16($sp);
    // lw $a0, 0x20($t0); jr $ra; nop; lw $a0, 0x20($t0)
    let words = [
        0xafbc_0010,
        0x8f84_0020,
        0x8ca4_0020,
        0x8fa8_0010,
        0x8d04_0020,
        RETURN,
        NOP,
        0x8d04_0020,
    ];
    let mut image = Image::from_code(Isa::Mips32, 0x1000, code(&words));
    image.global_pointer = Some(0x8000);
    image.imports.insert(0x8020, "puts".to_owned());
    assert_eq!(
        super::function_loads(&image),
        [(0x1004, 0x8020), (0x1010, 0x8020)]
    );
}

#[test]
fn a_load_of_the_page_of_some_data_reaches_no_function_that_starts_there() {
    // lw $at, 0x20($gp); lw $a0, 4($at); lw $t9, 0x20($gp); jr $ra; nop
    let words = [0x8f81_0020, 0x8c24_0004, 0x8f99_0020, RETURN, NOP];
    let mut bytes = code(&words);
    bytes.resize(0x20, 0);
    bytes.extend(0x1_0000u32.to_le_bytes());
    let mut image = Image::from_code(Isa::Mips32, 0x1_0000, bytes);
    image.global_pointer = Some(0x1_0000);
    image
        .functions
        .insert(0x1_0000, testing::function(0x1_0000));
    assert_eq!(super::function_loads(&image), [(0x1_0008, 0x1_0000)]);
}

#[test]
fn a_load_reads_the_table_through_the_sum_of_a_constant_and_the_entry_address() {
    // lui $v0, 0; addiu $v0, $v0, 0; addu $s0, $v0, $t9; lw $t9, 0x20($s0); jalr $t9;
    // nop; lw $t9, 0x20($s0); lw $a0, 0x20($v0); jr $ra; nop; lw $a0, 0x20($s0)
    let words = [
        0x3c02_0000,
        0x2442_0000,
        0x0059_8021,
        0x8e19_0020,
        0x0320_f809,
        NOP,
        0x8e19_0020,
        0x8c44_0020,
        RETURN,
        NOP,
        0x8e04_0020,
    ];
    let mut image = Image::from_code(Isa::Mips32, 0x1000, code(&words));
    image.global_pointer = Some(0x8000);
    image.imports.insert(0x8020, "puts".to_owned());
    assert_eq!(
        super::function_loads(&image),
        [(0x100c, 0x8020), (0x1018, 0x8020)]
    );
}

#[test]
fn every_word_that_decodes_can_be_lifted() {
    for (isa, r6) in [
        (Isa::Mips32, false),
        (Isa::Mips64, false),
        (Isa::Mips32, true),
        (Isa::Mips64, true),
    ] {
        let mut image = Image::from_code(isa, 0x1000, Vec::new());
        image.mips.r6 = r6;
        let variant = decode::Variant::of(&image);
        let program = Program::new(image);
        let lift = |word: u32| {
            let decode = |word: u32| decode::decode(&word.to_le_bytes(), variant);
            let Some(instruction) = decode(word) else {
                return;
            };
            text::text(&instruction, 0x1000);
            for half in [Half::Alone, Half::Completed, Half::Joined] {
                let step = super::Step {
                    instruction,
                    slot: decode(NOP),
                    then: None,
                    half,
                    shared_pairs: 0,
                };
                super::Lifter::new(&program, 0x1000).step(&step, 0x1000);
            }
        };
        for primary in 0..64 {
            for registers in 0..1 << 10 {
                lift(primary << 26 | registers << 16 | 0x1810);
            }
        }
        // The primary opcodes that a function and a shift amount extend.
        for primary in [0, 17, 19, 28, 31] {
            for rs in 0..32 {
                for function in 0..1 << 11 {
                    lift(primary << 26 | rs << 21 | 2 << 16 | 3 << 11 | function);
                }
            }
        }
    }
}
