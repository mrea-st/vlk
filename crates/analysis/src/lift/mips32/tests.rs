use rustc_hash::FxHashSet;

use super::{decode, function_starts, text};
use vlk_arch::arch::mips32::{FP, GP, SP};
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, RegRef, Stmt};
use vlk_loader::loader::Image;
use vlk_types::types::CallKind;

const NOP: u32 = 0;
/// jr $ra
const RETURN: u32 = 0x03e0_0008;

fn code(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

fn lifted(bytes: Vec<u8>) -> FunctionIr {
    let size = bytes.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::Mips32, 0x1000, bytes));
    let mut ir = FunctionIr::single_block(Isa::Mips32, Vec::new());
    ir.blocks = crate::lift::lift(&program, 0x1000, size, &FxHashSet::default()).unwrap();
    ir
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
        let exprs = expressions(&ir.blocks);
        assert!(
            !ir.blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(stmt, Stmt::Unsupported { .. })),
            "{name}\n{}",
            ir.render()
        );
        let aligned = exprs.iter().any(|expr| **expr == Expr::Const(0xffff_fffc));
        assert_eq!(!aligned, whole, "{name}\n{}", ir.render());
    }
    // The word at 0x101 of the bytes 0x11, 0x22, ... at 0x100.
    let ir = lifted(code(&[0x9882_0000, 0x8882_0003, RETURN, NOP]));
    let registers = [(2, 0x101)];
    let unaligned = eval::Setup {
        memory: &[(0x100, 0x8877_6655_4433_2211)],
        ..setup(&registers)
    };
    assert!(
        matches!(eval::run(&ir, &unaligned), eval::Outcome::Return { value, .. } if value & 0xffff_ffff == 0x5544_3322),
        "{}",
        ir.render()
    );
}

/// t9, which holds the address of the function it calls.
const T9: u16 = 15;

fn setup<'a>(registers: &'a [(u16, u64)]) -> eval::Setup<'a> {
    eval::Setup {
        seed: 0,
        convention: eval::Convention {
            arguments: &[],
            clobbered: &[],
        },
        registers,
        memory: &[],
        step_limit: 100,
    }
}

/// The constant the last assignment to `register` in `ir` writes.
fn constant_assigned(ir: &FunctionIr, register: u16) -> Option<u64> {
    let last = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match stmt {
            Stmt::Assign { dest, value, .. } if dest.index == register => Some(value),
            _ => None,
        })
        .next_back();
    match last {
        Some(Expr::Const(value)) => Some(*value),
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
        let (registers, _) = eval::state_after(&ir, &setup(&[(T9, 0x1000)])).unwrap();
        assert_eq!(
            registers.get(&register).map(|value| value & 0xffff_ffff),
            Some(value),
            "{name}"
        );
    }
}

#[test]
fn a_jump_through_t9_is_a_call_that_does_not_return() {
    let tail_call = |ir: &FunctionIr| {
        ir.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match stmt {
                Stmt::Call {
                    kind: CallKind::Tail,
                    target,
                    ..
                } => Some(*target),
                _ => None,
            })
    };
    // lw $t9, 12($a0); jr $t9; nop
    let ir = lifted(code(&[0x8c99_000c, 0x0320_0008, NOP]));
    assert_eq!(tail_call(&ir), Some(None), "{}", ir.render());
    // So is one to an address the code sets:
    // lui $t9, 0x40; addiu $t9, $t9, 0x46a4; jr $t9; nop
    let ir = lifted(code(&[0x3c19_0040, 0x2739_46a4, 0x0320_0008, NOP]));
    assert_eq!(tail_call(&ir), Some(Some(0x40_46a4)), "{}", ir.render());
    // Through another register it may follow the table of a switch:
    // lw $v0, 12($a0); jr $v0; nop
    let ir = lifted(code(&[0x8c82_000c, 0x0040_0008, NOP]));
    assert_eq!(tail_call(&ir), None, "{}", ir.render());
    assert!(
        ir.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(stmt, Stmt::BrIndirect { .. })),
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
        let starts = function_starts(
            &code(words),
            0x1000,
            variant,
            &tabled,
            &FxHashSet::default(),
        );
        assert_eq!(starts, expected, "{name}");
    }
}

#[test]
fn an_argument_the_callee_does_not_read_keeps_its_place() {
    // jal 0x1010; nop; jr $ra; nop; 0x1010: jr $ra; nop
    let words = [0x0c00_0404, NOP, RETURN, NOP, RETURN, NOP];
    let arguments = |floats: usize| {
        let mut program =
            vlk_program::program::Program::new(Image::from_code(Isa::Mips32, 0x1000, code(&words)));
        program.image.functions.insert(
            0x1010,
            vlk_loader::loader::Function {
                addr: 0x1010,
                size: None,
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            },
        );
        // The callee reads a0 and a3 of its four registers.
        let blocks =
            crate::lift::lift_shared(&program, 0x1000, 0x10, &|_| vlk_loader::loader::Summary {
                arity: Some(4),
                floats: Some(floats),
                inputs: Some([2u16, 5].into_iter().collect()),
                ..Default::default()
            })
            .unwrap();
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match stmt {
                Stmt::Call {
                    target: Some(0x1010),
                    args: Some(args),
                    ..
                } => Some(args.clone()),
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
    program.image.functions.insert(
        0x1040,
        vlk_loader::loader::Function {
            addr: 0x1040,
            size: None,
            size_estimated: false,
            name: None,
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        },
    );
    let blocks =
        crate::lift::lift_shared(&program, 0x1000, size, &|_| vlk_loader::loader::Summary {
            arity: Some(4),
            further_from: 1,
            ..Default::default()
        })
        .unwrap();
    blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .find_map(|stmt| match stmt {
            Stmt::Call {
                kind,
                target: Some(0x1040),
                args: Some(args),
                ..
            } => Some((*kind, args.len())),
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
    // The branch's slot leaves another address in a0: every register.
    words[1] = 0x3c04_0001;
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
        program.image.functions.insert(
            0x1028,
            vlk_loader::loader::Function {
                addr: 0x1028,
                size: None,
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            },
        );
        let blocks =
            crate::lift::lift_shared(&program, 0x1000, size, &|_| vlk_loader::loader::Summary {
                noreturn,
                ..Default::default()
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
                stmt,
                Stmt::Call {
                    target: Some(0x1028),
                    ..
                }
            )
        })
    };
    let returning = lift(&words, false);
    assert!(direct(&returning), "{returning:?}");
    assert!(
        returning
            .iter()
            .any(|stmt| matches!(stmt, Stmt::Ret { .. }))
    );
    let ending = lift(&words, true);
    assert!(direct(&ending), "{ending:?}");
    let call = ending
        .iter()
        .position(|stmt| matches!(stmt, Stmt::Call { .. }))
        .expect("call");
    assert!(matches!(ending.get(call + 1), Some(Stmt::Trap { .. })));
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
    Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(offset))
}

fn set(register: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef {
            index: register,
            width: 64,
        },
        value,
        at: None,
    }
}

/// sp moved down by 0x40 (`Sub`) or back up (`Add`).
fn frame(op: BinOp) -> Stmt {
    set(SP, Expr::bin(op, Expr::reg(SP, 64), Expr::Const(0x40)))
}

fn store(offset: u64, value: Expr, width: u8) -> Stmt {
    Stmt::Store {
        addr: slot(offset),
        value,
        width,
        at: None,
    }
}

/// The word in the slot at sp + 0x20, where the table address is kept.
fn kept() -> Expr {
    Expr::Load {
        addr: Box::new(slot(0x20)),
        width: 4,
        signed: false,
    }
}

/// if (a0 == 0) goto `target`
fn when_zero(target: u64) -> Stmt {
    Stmt::Brif {
        cond: Cond::Eq,
        lhs: Expr::reg(2, 32),
        rhs: Expr::Const(0),
        target,
        at: None,
    }
}

/// A jump through the table at `table`, indexed by a1.
fn jump(table: Expr) -> Stmt {
    Stmt::BrIndirect {
        target: Expr::bin(BinOp::Add, table, Expr::reg(3, 32)),
        at: None,
    }
}

/// Every expression in `blocks`, subexpressions included.
fn expressions(blocks: &[Block]) -> Vec<&Expr> {
    let mut pending: Vec<&Expr> = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(|stmt| match stmt {
            Stmt::Assign { value, .. } => vec![value],
            Stmt::Store { addr, value, .. } => vec![addr, value],
            Stmt::Brif { lhs, rhs, .. } => vec![lhs, rhs],
            Stmt::BrIndirect { target, .. } => vec![target],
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
fn a_table_address_kept_in_a_frame_slot_is_folded_only_where_every_path_stores_it() {
    let ret = Stmt::Ret {
        value: Expr::reg(0, 32),
        at: None,
    };
    // open; v0 = `table`; [sp + 0x20] = v0; if (a0 == 0) goto third;
    // second: `second`; third: v1 = [sp + 0x20]; jump through [v1 + a1]
    let kept_on_entry = |table: u64, second: Stmt| {
        vec![
            vec![
                frame(BinOp::Sub),
                set(0, Expr::Const(table)),
                store(0x20, Expr::reg(0, 32), 4),
                when_zero(0x1020),
            ],
            vec![second],
            vec![
                set(1, kept()),
                Stmt::BrIndirect {
                    target: Expr::Load {
                        addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(1, 32), Expr::reg(3, 32))),
                        width: 4,
                        signed: false,
                    },
                    at: None,
                },
            ],
        ]
    };
    // open; v0 = 0x2000; if (a0 == 0) goto third; second: v0 = `other`;
    // third: v0 += 0x10; [sp + 0x20] = v0; jump through [sp + 0x20]
    let set_across_a_block_start = |other: u64| {
        vec![
            vec![
                frame(BinOp::Sub),
                set(0, Expr::Const(0x2000)),
                when_zero(0x1020),
            ],
            vec![set(0, Expr::Const(other))],
            vec![
                set(
                    0,
                    Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Add, Expr::reg(0, 32), Expr::Const(0x10)),
                        Expr::Const(0xffff_ffff),
                    ),
                ),
                store(0x20, Expr::reg(0, 32), 4),
                jump(kept()),
            ],
        ]
    };
    // open; `first`; stores: [sp + 0x20] = 0x2000, falling into
    // jumps: jump through [sp + 0x20]; loose: goto jumps, which no path
    // shown reaches.
    let another_jump = |first: Stmt| {
        vec![
            vec![frame(BinOp::Sub), first],
            vec![store(0x20, Expr::Const(0x2000), 4)],
            vec![jump(kept())],
            vec![Stmt::Br {
                target: Some(0x1020),
                at: None,
            }],
        ]
    };
    let to_the_store = Stmt::Br {
        target: Some(0x1010),
        at: None,
    };
    let through_a1 = Stmt::BrIndirect {
        target: Expr::reg(3, 32),
        at: None,
    };
    // open; [sp + 0x20] = 0x2000; jump through [sp + 0x20];
    // case: close; last: `last`
    let closed_before = |last: Vec<Stmt>| {
        vec![
            vec![
                frame(BinOp::Sub),
                store(0x20, Expr::Const(0x2000), 4),
                jump(kept()),
            ],
            vec![frame(BinOp::Add)],
            last,
        ]
    };
    let rows = [
        (
            "stored on entry",
            kept_on_entry(0x2000, set(1, Expr::Const(1))),
            vec![],
            Some(0x2000),
        ),
        (
            "an address of code",
            kept_on_entry(0x1008, set(1, Expr::Const(1))),
            vec![],
            None,
        ),
        (
            "an address of data the program may write",
            kept_on_entry(0x5000, set(1, Expr::Const(1))),
            vec![],
            None,
        ),
        (
            "another word stored on one path",
            kept_on_entry(0x2000, store(0x20, Expr::reg(4, 32), 4)),
            vec![],
            None,
        ),
        (
            "a byte stored over the word on one path",
            kept_on_entry(0x2000, store(0x22, Expr::reg(4, 32), 1)),
            vec![],
            None,
        ),
        (
            "sp moved on one path",
            kept_on_entry(
                0x2000,
                set(SP, Expr::bin(BinOp::Sub, Expr::reg(SP, 64), Expr::Const(8))),
            ),
            vec![],
            None,
        ),
        (
            "the frame pointer set on one path",
            kept_on_entry(0x2000, set(FP, Expr::reg(SP, 64))),
            vec![],
            None,
        ),
        (
            "the same address set on both paths before the store",
            set_across_a_block_start(0x2000),
            vec![],
            Some(0x2010),
        ),
        (
            "another address set on one path before the store",
            set_across_a_block_start(0x2040),
            vec![],
            None,
        ),
        (
            "a block no path reaches is a case of the jump that reads the slot",
            another_jump(to_the_store),
            vec![],
            Some(0x2000),
        ),
        (
            "another jump through a register may reach it without the store",
            another_jump(through_a1.clone()),
            vec![],
            None,
        ),
        (
            "the other jump's table goes to the store alone",
            another_jump(through_a1),
            vec![(0x1000, vec![0x1010])],
            Some(0x2000),
        ),
        (
            "the frame closed before a block that only returns",
            closed_before(vec![ret.clone()]),
            vec![],
            Some(0x2000),
        ),
        (
            "the frame closed before a block that does more than return",
            closed_before(vec![set(0, Expr::Const(1)), ret]),
            vec![],
            None,
        ),
        (
            "the store on one path only",
            vec![
                vec![frame(BinOp::Sub), when_zero(0x1020)],
                vec![store(0x20, Expr::Const(0x2000), 4)],
                vec![jump(kept())],
            ],
            vec![],
            None,
        ),
    ];
    let rodata = vlk_loader::loader::Section {
        name: ".rodata".to_owned(),
        vaddr: 0x2000,
        size: 0x100,
        file_offset: None,
        file_size: 0,
        executable: false,
        loaded: true,
        read_only: true,
    };
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 0x40]);
    image.sections.push(rodata);
    for (name, bodies, tables, folded) in rows {
        let mut blocks: Vec<Block> = bodies
            .into_iter()
            .enumerate()
            .map(|(index, stmts)| Block {
                start: 0x1000 + 0x10 * index as u64,
                stmts,
            })
            .collect();
        let count = |blocks: &[Block], value: u64| {
            expressions(blocks)
                .into_iter()
                .filter(|expr| **expr == Expr::Const(value))
                .count()
        };
        let before = folded.map(|value| count(&blocks, value));
        super::fold_table_slots(&image, &mut blocks, &FxHashSet::default(), &tables);
        let reads = expressions(&blocks).into_iter().any(|expr| *expr == kept());
        assert_eq!(reads, folded.is_none(), "{name}: {blocks:?}");
        if let (Some(value), Some(before)) = (folded, before) {
            assert_eq!(count(&blocks, value), before + 1, "{name}: {blocks:?}");
        }
    }
}

#[test]
fn a_system_call_gives_its_error_flag_and_second_value() {
    // addiu $v0, $zero, 4004; syscall; jr $ra; nop
    let ir = lifted(code(&[0x2402_0fa4, 0x0000_000c, RETURN, NOP]));
    let outputs: Vec<u16> = ir.blocks[0]
        .stmts
        .iter()
        .flat_map(Stmt::call_outputs)
        .map(|output| output.register)
        .collect();
    // v0, v1 and a3.
    assert_eq!(outputs, [0, 1, 5]);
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
    assert_eq!(
        decode::decode_word(0x4080_6000, false).unwrap().op,
        decode::Op::Other
    );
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
        match eval::run_with_machine(&ir, &setup(&registers), &control) {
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
    // An address that is not a string: every register.
    words[1] = 0x2484_2000;
    assert_eq!(format_call(&words, 0x10), Some((CallKind::Tail, 4)));
}

fn lifted_r6(isa: Isa, words: &[u32]) -> FunctionIr {
    let bytes = code(words);
    let size = bytes.len() as u64;
    let mut image = Image::from_code(isa, 0x1000, bytes);
    image.mips_r6 = true;
    let program = vlk_program::program::Program::new(image);
    let mut ir = FunctionIr::single_block(isa, Vec::new());
    ir.blocks = crate::lift::lift(&program, 0x1000, size, &FxHashSet::default()).unwrap();
    ir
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
        let outcome = eval::run(&ir, &setup(&registers));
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
    let outcome = eval::run(&ir, &setup(&[(f1, 0x1234_5678_9abc_def0)]));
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
        matches!(eval::run(&ir, &setup(&registers)), eval::Outcome::Return { value, .. } if value & 0xffff_ffff == 2),
        "{}",
        ir.render()
    );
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
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match stmt {
            Stmt::Store { addr, .. } => Some(addr),
            _ => None,
        })
        .collect();
    let at = |register: u16, offset: u64| {
        Expr::bin(BinOp::Add, Expr::reg(register, 64), Expr::Const(offset))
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

/// A copy of the frame pointer stays a 32-bit value: the frame pointer may
/// hold any value once a function uses it as an ordinary register.
#[test]
fn a_copy_of_the_frame_pointer_wraps_at_32_bits() {
    // move $v0, $fp; addiu $v0, $v0, 1; jr $ra; nop
    let ir = lifted(code(&[0x03c0_1025, 0x2442_0001, RETURN, NOP]));
    let registers = [(FP, 0xffff_ffff)];
    assert!(
        matches!(
            eval::run(&ir, &setup(&registers)),
            eval::Outcome::Return { value: 0, .. }
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn a_global_pointer_kept_in_the_frame_goes_only_where_nothing_else_names_the_slot() {
    use super::drop_global_pointer_saves;
    const TABLE: u64 = 0x1_0110;
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 8]);
    image.global_pointer = Some(TABLE);
    let value = |value| Stmt::Ret { value, at: None };
    let passed = |offset| Stmt::Store {
        addr: Expr::reg(4, 64),
        value: slot(offset),
        width: 4,
        at: None,
    };
    for (name, stored, last, gone) in [
        ("another slot passed on", TABLE, passed(0x24), true),
        ("the slot passed on", TABLE, passed(0x20), false),
        ("its last byte passed on", TABLE, passed(0x23), false),
        ("the slot read", TABLE, value(kept()), false),
        ("another value", 0x1_0114, passed(0x24), false),
        ("a moved stack pointer", TABLE, frame(BinOp::Sub), false),
    ] {
        let mut ir =
            FunctionIr::single_block(Isa::Mips32, vec![store(0x20, Expr::Const(stored), 4), last]);
        drop_global_pointer_saves(&mut ir, &image);
        assert_eq!(ir.blocks[0].stmts.len(), if gone { 1 } else { 2 }, "{name}");
        assert_eq!(
            ir.saved_slots,
            if gone { vec![0x20] } else { vec![] },
            "{name}"
        );
    }
}
