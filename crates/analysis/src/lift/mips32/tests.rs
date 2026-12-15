use rustc_hash::FxHashSet;

use super::{HELD, decode, function_starts, text};
use vlk_base::target::Isa;
use vlk_ir::ir::{FunctionIr, Stmt};
use vlk_loader::loader::Image;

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
fn a_delay_slot_runs_before_the_branch_that_read_its_operands() {
    // beq $a0, $a1, +8; addiu $a0, $a0, 1; jr $ra; nop; jr $ra; nop
    let ir = lifted(code(&[0x1085_0002, 0x2484_0001, RETURN, NOP, RETURN, NOP]));
    let first = &ir.blocks[0].stmts;
    // The operand the slot writes is set aside, then written, then
    // compared as it was.
    assert!(
        matches!(&first[0], Stmt::Assign { dest, .. } if dest.index == HELD[0]),
        "{}",
        ir.render()
    );
    assert!(matches!(&first[1], Stmt::Assign { dest, .. } if dest.index == 2));
    assert!(matches!(
        first.last(),
        Some(Stmt::Brif { target: 0x100c, .. })
    ));
}

#[test]
fn a_branch_that_may_skip_its_slot_splits_in_two() {
    // beql $a0, $a1, +8; addiu $a0, $a0, 5; jr $ra; nop; jr $ra; nop
    let ir = lifted(code(&[0x5085_0002, 0x2484_0005, RETURN, NOP, RETURN, NOP]));
    // Not taken, the branch leaves for the instruction past the slot.
    assert!(matches!(
        ir.blocks[0].stmts.last(),
        Some(Stmt::Brif { target: 0x1008, .. })
    ));
    // Taken, the slot runs and then the branch's target follows.
    let slot = ir
        .blocks
        .iter()
        .find(|block| block.start == 0x1004)
        .unwrap();
    assert!(matches!(
        slot.stmts.last(),
        Some(Stmt::Br {
            target: Some(0x100c),
            ..
        })
    ));
}

#[test]
fn the_two_halves_of_an_unaligned_word_are_one_access() {
    // lwr $v0, 0($a0); lwl $v0, 3($a0); jr $ra; nop
    let ir = lifted(code(&[0x9882_0000, 0x8882_0003, RETURN, NOP]));
    assert!(
        !ir.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, Stmt::Unsupported { .. })),
        "{}",
        ir.render()
    );
    assert!(ir.render().contains("load32"), "{}", ir.render());
    // A half without its other half reads the aligned word and keeps
    // part of the register.
    let ir = lifted(code(&[0x9882_0000, RETURN, NOP]));
    assert!(
        !ir.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(stmt, Stmt::Unsupported { .. }))
    );
    assert!(ir.render().contains("#0xfffffffc"), "{}", ir.render());
}

#[test]
fn halves_a_few_instructions_apart_are_one_access() {
    let whole = |words: &[u32]| !lifted(code(words)).render().contains("#0xfffffffc");
    // lwl $v0, 3($a0); lw $t1, 0($sp); lwr $v0, 0($a0); jr $ra; nop
    assert!(whole(&[0x8882_0003, 0x8fa9_0000, 0x9882_0000, RETURN, NOP]));
    // A store between could change the word: sw $t1, 0($a1)
    assert!(!whole(&[
        0x8882_0003,
        0xaca9_0000,
        0x9882_0000,
        RETURN,
        NOP
    ]));
    // So could a change of the address: addiu $a0, $a0, 4
    assert!(!whole(&[
        0x8882_0003,
        0x2484_0004,
        0x9882_0000,
        RETURN,
        NOP
    ]));
    // Or a use of the half-loaded value: addu $t1, $v0, $v0
    assert!(!whole(&[
        0x8882_0003,
        0x0042_4821,
        0x9882_0000,
        RETURN,
        NOP
    ]));
    // swl $v0, 3($a0); sw $t1, 8($a0); swr $v0, 0($a0): the store
    // between is at other bytes from the same base.
    assert!(whole(&[0xa882_0003, 0xac89_0008, 0xb882_0000, RETURN, NOP]));
    // sw $t1, 2($a0) overlaps, and a load between would see one half.
    assert!(!whole(&[
        0xa882_0003,
        0xac89_0002,
        0xb882_0000,
        RETURN,
        NOP
    ]));
    assert!(!whole(&[
        0xa882_0003,
        0x8fa9_0000,
        0xb882_0000,
        RETURN,
        NOP
    ]));
    // A branch to the second half keeps the two apart:
    // beqz $a1, <lwr>; nop; lwl; nop; lwr
    assert!(!whole(&[
        0x10a0_0003,
        NOP,
        0x8882_0003,
        NOP,
        0x9882_0000,
        RETURN,
        NOP
    ]));
    // So does one when the halves are next to each other:
    // beqz $a1, <lwr>; nop; lwl; lwr
    assert!(!whole(&[
        0x10a0_0002,
        NOP,
        0x8882_0003,
        0x9882_0000,
        RETURN,
        NOP
    ]));
}

#[test]
fn gp_set_from_a_constant_stays_known_when_read_back_from_the_frame() {
    // lui $gp, 0x5a; addiu $gp, $gp, 0x4c90; addiu $sp, $sp, -32;
    // sw $gp, 16($sp); lw $gp, 16($sp); addiu $v0, $gp, 4; jr $ra; nop
    let ir = lifted(code(&[
        0x3c1c_005a,
        0x279c_4c90,
        0x27bd_ffe0,
        0xafbc_0010,
        0x8fbc_0010,
        0x2782_0004,
        RETURN,
        NOP,
    ]));
    assert!(ir.render().contains("v0 = #0x5a4c94"), "{}", ir.render());
}

#[test]
fn gp_set_from_a_constant_and_t9_is_their_sum() {
    // lui $gp, 0x1a; addiu $gp, $gp, 0x2a60; addu $gp, $gp, $t9;
    // addiu $v0, $gp, 4; jr $ra; nop
    let ir = lifted(code(&[
        0x3c1c_001a,
        0x279c_2a60,
        0x0399_e021,
        0x2782_0004,
        RETURN,
        NOP,
    ]));
    assert!(ir.render().contains("v0 = #0x1a3a64"), "{}", ir.render());
}

#[test]
fn a_jump_through_t9_is_a_call_that_does_not_return() {
    // lw $t9, 12($a0); jr $t9; nop
    let ir = lifted(code(&[0x8c99_000c, 0x0320_0008, NOP]));
    let stmts = &ir.blocks[0].stmts;
    assert!(
        matches!(
            stmts[stmts.len() - 2],
            Stmt::Call {
                kind: vlk_types::types::CallKind::Tail,
                ..
            }
        ),
        "{}",
        ir.render()
    );
    assert!(matches!(stmts.last(), Some(Stmt::Ret { .. })));
    // So is one to an address the code sets:
    // lui $t9, 0x40; addiu $t9, $t9, 0x46a4; jr $t9; nop
    let ir = lifted(code(&[0x3c19_0040, 0x2739_46a4, 0x0320_0008, NOP]));
    let stmts = &ir.blocks[0].stmts;
    assert!(
        matches!(
            stmts[stmts.len() - 2],
            Stmt::Call {
                kind: vlk_types::types::CallKind::Tail,
                target: Some(0x4046a4),
                ..
            }
        ),
        "{}",
        ir.render()
    );
    assert!(matches!(stmts.last(), Some(Stmt::Ret { .. })));
    // Through another register it may follow the table of a switch:
    // lw $v0, 12($a0); jr $v0; nop
    let ir = lifted(code(&[0x8c82_000c, 0x0040_0008, NOP]));
    assert!(matches!(
        ir.blocks[0].stmts.last(),
        Some(Stmt::BrIndirect { .. })
    ));
}

#[test]
fn code_that_read_only_data_points_at_is_a_case_unless_it_begins_a_function() {
    // f: bal h; nop; jr $ra; nop; g: move $v0, $a0; jr $ra; nop;
    // h: jr $ra; nop
    let bytes = code(&[
        0x0411_0006,
        NOP,
        RETURN,
        NOP,
        0x0080_1025,
        RETURN,
        NOP,
        RETURN,
        NOP,
    ]);
    let tabled = FxHashSet::from_iter([0x1010]);
    assert_eq!(
        function_starts(
            &bytes,
            0x1000,
            decode::Variant::default(),
            &tabled,
            &FxHashSet::default()
        ),
        [0x101c]
    );
    // It begins one when it opens a frame: addiu $sp, $sp, -24
    let mut framed = bytes;
    framed[16..20].copy_from_slice(&0x27bd_ffe8u32.to_le_bytes());
    assert_eq!(
        function_starts(
            &framed,
            0x1000,
            decode::Variant::default(),
            &tabled,
            &FxHashSet::default()
        ),
        [0x1010, 0x101c]
    );
    // Or when padding comes before it.
    let padded = code(&[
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
    ]);
    let tabled = FxHashSet::from_iter([0x1014]);
    assert_eq!(
        function_starts(
            &padded,
            0x1000,
            decode::Variant::default(),
            &tabled,
            &FxHashSet::default()
        ),
        [0x1014, 0x1020]
    );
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
    assert!(matches!(plain[1], vlk_ir::ir::Expr::Const(0)));
    assert!(matches!(plain[2], vlk_ir::ir::Expr::Const(0)));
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
    let arguments = |words: &[u32]| {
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
            crate::lift::lift_shared(&program, 0x1000, 0x24, &|_| vlk_loader::loader::Summary {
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
                    target: Some(0x1040),
                    args: Some(args),
                    ..
                } => Some(args.len()),
                _ => None,
            })
    };
    assert_eq!(arguments(&words), Some(1));
    // The branch's slot leaves another address in a0: every register.
    words[1] = 0x3c04_0001;
    assert_eq!(arguments(&words), Some(4));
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

#[test]
fn a_table_address_kept_in_a_frame_slot_is_read_where_the_jump_is() {
    use vlk_arch::arch::mips32::SP;
    use vlk_ir::ir::{BinOp, Block, Cond, Expr};
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 0x40]);
    image.sections.push(vlk_loader::loader::Section {
        name: ".rodata".to_owned(),
        vaddr: 0x2000,
        size: 0x100,
        file_offset: None,
        file_size: 0,
        executable: false,
        loaded: true,
        read_only: true,
    });
    let slot = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(offset));
    let assign = |register: u16, value: Expr| Stmt::Assign {
        dest: vlk_ir::ir::RegRef {
            index: register,
            width: 64,
        },
        value,
        at: None,
    };
    let store = |offset: u64, value: Expr| Stmt::Store {
        addr: slot(offset),
        value,
        width: 4,
        at: None,
    };
    let load = |offset: u64| Expr::Load {
        addr: Box::new(slot(offset)),
        width: 4,
        signed: false,
    };
    // sp -= 0x40; v0 = table; [sp + 0x20] = v0; if (a0 == 0) goto third;
    // second: v1 = 1; third: v1 = [sp + 0x20]; jump through [v1 + a1]
    let function = |table: u64, second: Vec<Stmt>| {
        let mut blocks = vec![
            Block {
                start: 0x1000,
                stmts: vec![
                    assign(
                        SP,
                        Expr::bin(BinOp::Sub, Expr::reg(SP, 64), Expr::Const(0x40)),
                    ),
                    assign(0, Expr::Const(table)),
                    store(0x20, Expr::reg(0, 32)),
                    Stmt::Brif {
                        cond: Cond::Eq,
                        lhs: Expr::reg(2, 32),
                        rhs: Expr::Const(0),
                        target: 0x1020,
                        at: None,
                    },
                ],
            },
            Block {
                start: 0x1010,
                stmts: second,
            },
            Block {
                start: 0x1020,
                stmts: vec![
                    assign(1, load(0x20)),
                    Stmt::BrIndirect {
                        target: Expr::Load {
                            addr: Box::new(Expr::bin(
                                BinOp::Add,
                                Expr::reg(1, 32),
                                Expr::reg(3, 32),
                            )),
                            width: 4,
                            signed: false,
                        },
                        at: None,
                    },
                ],
            },
        ];
        super::fold_table_slots(&image, &mut blocks, &FxHashSet::default(), &[]);
        blocks[2].stmts[0].clone()
    };
    let folded = |stmt: &Stmt| {
        matches!(
            stmt,
            Stmt::Assign {
                value: Expr::Const(0x2000),
                ..
            }
        )
    };
    assert!(folded(&function(0x2000, vec![assign(1, Expr::Const(1))])));
    // An address of code, or of data the program may write, is not a
    // table's.
    assert!(!folded(&function(0x1008, vec![assign(1, Expr::Const(1))])));
    assert!(!folded(&function(0x5000, vec![assign(1, Expr::Const(1))])));
    assert!(!folded(&function(
        0x2000,
        vec![store(0x20, Expr::reg(4, 32))]
    )));
    assert!(!folded(&function(
        0x2000,
        vec![Stmt::Store {
            addr: slot(0x22),
            value: Expr::reg(4, 32),
            width: 1,
            at: None,
        }]
    )));
    assert!(!folded(&function(
        0x2000,
        vec![assign(
            SP,
            Expr::bin(BinOp::Sub, Expr::reg(SP, 64), Expr::Const(8))
        )]
    )));
    assert!(!folded(&function(
        0x2000,
        vec![assign(vlk_arch::arch::mips32::FP, Expr::reg(SP, 64))]
    )));
}

#[test]
fn a_table_address_set_across_a_block_start_is_still_one_stored() {
    use vlk_arch::arch::mips32::SP;
    use vlk_ir::ir::{BinOp, Block, Cond, Expr};
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 0x40]);
    image.sections.push(vlk_loader::loader::Section {
        name: ".rodata".to_owned(),
        vaddr: 0x2000,
        size: 0x100,
        file_offset: None,
        file_size: 0,
        executable: false,
        loaded: true,
        read_only: true,
    });
    let slot = Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(0x20));
    let assign = |register: u16, value: Expr| Stmt::Assign {
        dest: vlk_ir::ir::RegRef {
            index: register,
            width: 64,
        },
        value,
        at: None,
    };
    let read = Expr::Load {
        addr: Box::new(slot.clone()),
        width: 4,
        signed: false,
    };
    // sp -= 0x40; v0 = 0x2000; if (a0 == 0) goto third;
    // second: v0 = `other`; third: v0 += 0x10; [sp + 0x20] = v0;
    // jump through [[sp + 0x20] + a1]
    let folded = |other: u64| {
        let mut blocks = vec![
            Block {
                start: 0x1000,
                stmts: vec![
                    assign(
                        SP,
                        Expr::bin(BinOp::Sub, Expr::reg(SP, 64), Expr::Const(0x40)),
                    ),
                    assign(0, Expr::Const(0x2000)),
                    Stmt::Brif {
                        cond: Cond::Eq,
                        lhs: Expr::reg(2, 32),
                        rhs: Expr::Const(0),
                        target: 0x1020,
                        at: None,
                    },
                ],
            },
            Block {
                start: 0x1010,
                stmts: vec![assign(0, Expr::Const(other))],
            },
            Block {
                start: 0x1020,
                stmts: vec![
                    assign(
                        0,
                        Expr::bin(
                            BinOp::And,
                            Expr::bin(BinOp::Add, Expr::reg(0, 32), Expr::Const(0x10)),
                            Expr::Const(0xffff_ffff),
                        ),
                    ),
                    Stmt::Store {
                        addr: slot.clone(),
                        value: Expr::reg(0, 32),
                        width: 4,
                        at: None,
                    },
                    Stmt::BrIndirect {
                        target: Expr::bin(BinOp::Add, read.clone(), Expr::reg(3, 32)),
                        at: None,
                    },
                ],
            },
        ];
        super::fold_table_slots(&image, &mut blocks, &FxHashSet::default(), &[]);
        matches!(&blocks[2].stmts[2], Stmt::BrIndirect { target: Expr::Bin { lhs, .. }, .. }
            if **lhs == Expr::Const(0x2010))
    };
    assert!(folded(0x2000));
    assert!(!folded(0x2040));
}

#[test]
fn another_jump_through_a_register_may_go_round_the_store() {
    use vlk_arch::arch::mips32::SP;
    use vlk_ir::ir::{BinOp, Block, Expr};
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 0x40]);
    image.sections.push(vlk_loader::loader::Section {
        name: ".rodata".to_owned(),
        vaddr: 0x2000,
        size: 0x100,
        file_offset: None,
        file_size: 0,
        executable: false,
        loaded: true,
        read_only: true,
    });
    let slot = Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(0x20));
    let read = Expr::Load {
        addr: Box::new(slot.clone()),
        width: 4,
        signed: false,
    };
    let through = |target: Expr| Stmt::BrIndirect { target, at: None };
    // first: sp -= 0x40; jump through a1
    // stores: [sp + 0x20] = table; falls into the jump
    // jumps: jump through [[sp + 0x20] + a1]
    // loose: goto jumps, a block no path shown reaches
    let folded = |first: Stmt, tables: &[(u64, Vec<u64>)]| {
        let mut blocks = vec![
            Block {
                start: 0x1000,
                stmts: vec![
                    Stmt::Assign {
                        dest: vlk_ir::ir::RegRef {
                            index: SP,
                            width: 64,
                        },
                        value: Expr::bin(BinOp::Sub, Expr::reg(SP, 64), Expr::Const(0x40)),
                        at: None,
                    },
                    first,
                ],
            },
            Block {
                start: 0x1010,
                stmts: vec![Stmt::Store {
                    addr: slot.clone(),
                    value: Expr::Const(0x2000),
                    width: 4,
                    at: None,
                }],
            },
            Block {
                start: 0x1020,
                stmts: vec![through(Expr::bin(
                    BinOp::Add,
                    read.clone(),
                    Expr::reg(3, 32),
                ))],
            },
            Block {
                start: 0x1030,
                stmts: vec![Stmt::Br {
                    target: Some(0x1020),
                    at: None,
                }],
            },
        ];
        super::fold_table_slots(&image, &mut blocks, &FxHashSet::default(), tables);
        !matches!(&blocks[2].stmts[0], Stmt::BrIndirect { target: Expr::Bin { lhs, .. }, .. } if **lhs == read)
    };
    // The loose block is a case of the jump that reads the slot: the
    // store comes before that jump on every way to it.
    assert!(folded(
        Stmt::Br {
            target: Some(0x1010),
            at: None,
        },
        &[]
    ));
    // With another jump through a register in the function, the loose
    // block may be a case of that one, reached without the store.
    assert!(!folded(through(Expr::reg(3, 32)), &[]));
    // Once that jump's table is read and goes to the store alone, the
    // loose block is no case of it.
    assert!(folded(through(Expr::reg(3, 32)), &[(0x1000, vec![0x1010])]));
}

#[test]
fn a_frame_closed_before_a_block_that_only_returns_is_closed_there() {
    use vlk_arch::arch::mips32::SP;
    use vlk_ir::ir::{BinOp, Block, Expr};
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 0x40]);
    image.sections.push(vlk_loader::loader::Section {
        name: ".rodata".to_owned(),
        vaddr: 0x2000,
        size: 0x100,
        file_offset: None,
        file_size: 0,
        executable: false,
        loaded: true,
        read_only: true,
    });
    let slot = Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(0x20));
    let moved = |op: BinOp| Stmt::Assign {
        dest: vlk_ir::ir::RegRef {
            index: SP,
            width: 64,
        },
        value: Expr::bin(op, Expr::reg(SP, 64), Expr::Const(0x40)),
        at: None,
    };
    let read = Expr::Load {
        addr: Box::new(slot.clone()),
        width: 4,
        signed: false,
    };
    let ret = Stmt::Ret {
        value: Expr::reg(0, 32),
        at: None,
    };
    // sp -= 0x40; [sp + 0x20] = table; jump through [[sp + 0x20] + a1];
    // case: sp += 0x40; last: return
    let folded = |last: Vec<Stmt>| {
        let mut blocks = vec![
            Block {
                start: 0x1000,
                stmts: vec![
                    moved(BinOp::Sub),
                    Stmt::Store {
                        addr: slot.clone(),
                        value: Expr::Const(0x2000),
                        width: 4,
                        at: None,
                    },
                    Stmt::BrIndirect {
                        target: Expr::bin(BinOp::Add, read.clone(), Expr::reg(3, 32)),
                        at: None,
                    },
                ],
            },
            Block {
                start: 0x1010,
                stmts: vec![moved(BinOp::Add)],
            },
            Block {
                start: 0x1020,
                stmts: last,
            },
        ];
        super::fold_table_slots(&image, &mut blocks, &FxHashSet::default(), &[]);
        !matches!(&blocks[0].stmts[2], Stmt::BrIndirect { target: Expr::Bin { lhs, .. }, .. } if **lhs == read)
    };
    assert!(folded(vec![ret.clone()]));
    // A block that does more than return may read the frame.
    assert!(!folded(vec![
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: 0,
                width: 64
            },
            value: Expr::Const(1),
            at: None,
        },
        ret,
    ]));
}

#[test]
fn a_store_on_one_path_only_does_not_give_the_slot_its_value() {
    use vlk_arch::arch::mips32::SP;
    use vlk_ir::ir::{BinOp, Block, Cond, Expr};
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 0x40]);
    image.sections.push(vlk_loader::loader::Section {
        name: ".rodata".to_owned(),
        vaddr: 0x2000,
        size: 0x100,
        file_offset: None,
        file_size: 0,
        executable: false,
        loaded: true,
        read_only: true,
    });
    let slot = Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(0x20));
    let open = Stmt::Assign {
        dest: vlk_ir::ir::RegRef {
            index: SP,
            width: 64,
        },
        value: Expr::bin(BinOp::Sub, Expr::reg(SP, 64), Expr::Const(0x40)),
        at: None,
    };
    let read = Expr::Load {
        addr: Box::new(slot.clone()),
        width: 4,
        signed: false,
    };
    // sp -= 0x40; if (a0 == 0) goto third; second: [sp + 0x20] = table;
    // third: jump through [[sp + 0x20] + a1]
    let mut blocks = vec![
        Block {
            start: 0x1000,
            stmts: vec![
                open,
                Stmt::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(2, 32),
                    rhs: Expr::Const(0),
                    target: 0x1020,
                    at: None,
                },
            ],
        },
        Block {
            start: 0x1010,
            stmts: vec![Stmt::Store {
                addr: slot,
                value: Expr::Const(0x2000),
                width: 4,
                at: None,
            }],
        },
        Block {
            start: 0x1020,
            stmts: vec![Stmt::BrIndirect {
                target: Expr::bin(BinOp::Add, read.clone(), Expr::reg(3, 32)),
                at: None,
            }],
        },
    ];
    super::fold_table_slots(&image, &mut blocks, &FxHashSet::default(), &[]);
    assert!(
        matches!(&blocks[2].stmts[0], Stmt::BrIndirect { target: Expr::Bin { lhs, .. }, .. } if **lhs == read)
    );
}

#[test]
fn code_that_sets_gp_after_a_call_or_a_jump_to_it_begins_a_function() {
    let none = FxHashSet::default();
    // jal h; nop; g: lui $gp, 0x5a; addiu $gp, $gp, 0x4c90; jr $ra; nop;
    // nop; nop; h: jr $ra; nop
    let after_call = code(&[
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
    ]);
    assert_eq!(
        function_starts(
            &after_call,
            0x1000,
            decode::Variant::default(),
            &none,
            &none
        ),
        [0x1008, 0x1020]
    );
    // A call to the instruction past its slot reads where the code
    // runs, and the code goes on: bal <next>
    let reads_address = code(&[0x0411_0001, NOP, 0x3c1c_005a, 0x279c_4c90, RETURN, NOP]);
    assert_eq!(
        function_starts(
            &reads_address,
            0x1000,
            decode::Variant::default(),
            &none,
            &none
        ),
        [0u64; 0]
    );
    // A function that ends by going on to the next: b <next>
    let mut goes_on = reads_address;
    goes_on[0..4].copy_from_slice(&0x1000_0001u32.to_le_bytes());
    assert_eq!(
        function_starts(&goes_on, 0x1000, decode::Variant::default(), &none, &none),
        [0x1008]
    );
    // Or with the other unconditional branch: bgez $zero, <next>
    let mut always = goes_on.clone();
    always[0..4].copy_from_slice(&0x0401_0001u32.to_le_bytes());
    assert_eq!(
        function_starts(&always, 0x1000, decode::Variant::default(), &none, &none),
        [0x1008]
    );
    // Code that does not set gp there is a part of the same function:
    // move $v0, $a0; nop
    goes_on[8..12].copy_from_slice(&0x0080_1025u32.to_le_bytes());
    goes_on[12..16].copy_from_slice(&NOP.to_le_bytes());
    assert_eq!(
        function_starts(&goes_on, 0x1000, decode::Variant::default(), &none, &none),
        [0u64; 0]
    );
    // gp may be set second, after the frame is opened:
    // b <next>; nop; addiu $sp, $sp, -56; lui $gp, 0x5a; addiu $gp, $gp, 0x4c90
    let framed = code(&[
        0x1000_0001,
        NOP,
        0x27bd_ffc8,
        0x3c1c_005a,
        0x279c_4c90,
        RETURN,
        NOP,
    ]);
    assert_eq!(
        function_starts(&framed, 0x1000, decode::Variant::default(), &none, &none),
        [0x1008]
    );
}

#[test]
fn a_jump_back_to_the_code_past_a_return_is_that_code_s_own() {
    // jr $ra; nop; g: move $v0, $a0; b g; nop
    let bytes = code(&[RETURN, NOP, 0x0080_1025, 0x1000_fffe, NOP]);
    assert_eq!(
        function_starts(
            &bytes,
            0x1000,
            decode::Variant::default(),
            &FxHashSet::default(),
            &FxHashSet::default()
        ),
        [0x1008]
    );
}

#[test]
fn code_the_function_before_it_jumps_into_is_a_part_of_that_function() {
    // b <test>; nop; body: lbu $v1, 0($v0); nop; test: bne $a2, $a0, <body>;
    // nop; jr $ra; nop
    let bytes = code(&[
        0x1000_0003,
        NOP,
        0x9043_0000,
        NOP,
        0x14c4_fffd,
        NOP,
        RETURN,
        NOP,
    ]);
    assert_eq!(
        function_starts(
            &bytes,
            0x1000,
            decode::Variant::default(),
            &FxHashSet::default(),
            &FxHashSet::default()
        ),
        [0u64; 0]
    );
    // Without the jump into it, the code past the return is a function:
    // jr $ra; nop; ...
    let mut apart = bytes;
    apart[0..4].copy_from_slice(&RETURN.to_le_bytes());
    assert_eq!(
        function_starts(
            &apart,
            0x1000,
            decode::Variant::default(),
            &FxHashSet::default(),
            &FxHashSet::default()
        ),
        [0x1008]
    );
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
    let mut words = [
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
    let shown = |words: &[u32]| format!("{:?}", lifted(code(words)).blocks);
    // The low two bits written are 01: toward zero. The reads and the
    // writes of the register stay as they are.
    let text = shown(&words);
    assert!(text.contains("TowardZero"), "{text}");
    assert!(!text.contains("Unsupported"), "{text}");
    assert_eq!(text.matches("MipsFloatControl").count(), 3, "{text}");
    // xori $at, $at, 1 leaves 10: up.
    words[2] = 0x3821_0001;
    let text = shown(&words);
    assert!(text.contains("rounding: Up"), "{text}");
    words[3] = 0x44c4_f800;
    let text = shown(&words);
    assert!(text.contains("Unsupported"), "{text}");
    words[3] = 0x44c1_e000;
    let text = shown(&words);
    assert!(text.contains("Unsupported"), "{text}");
    words[3] = NOP;
    words[5] = NOP;
    let text = shown(&words);
    assert!(text.contains("NearestEven"), "{text}");
    assert!(!text.contains("Unsupported"), "{text}");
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
    let arguments = |words: &[u32]| {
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
            crate::lift::lift_shared(&program, 0x1000, 0x10, &|_| vlk_loader::loader::Summary {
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
                    kind: vlk_types::types::CallKind::Tail,
                    target: Some(0x1040),
                    args: Some(args),
                    ..
                } => Some(args.len()),
                _ => None,
            })
    };
    assert_eq!(arguments(&words), Some(1));
    // "%d%s": two more.
    words[12] = u32::from_le_bytes(*b"%d%s");
    assert_eq!(arguments(&words), Some(3));
    // An address that is not a string: every register.
    words[1] = 0x2484_2000;
    assert_eq!(arguments(&words), Some(4));
}

#[test]
fn a_single_fills_its_pair_unless_the_code_uses_the_other_half() {
    // mtc1 $a0, $f0; mfc1 $v0, $f0; jr $ra; nop
    let ir = lifted(code(&[0x4484_0000, 0x4402_0000, RETURN, NOP]));
    assert!(ir.render().contains("f0 = a0"), "{}", ir.render());
    // With mtc1 $a1, $f1 the pair holds two singles, and a write of one
    // keeps the other.
    let ir = lifted(code(&[0x4484_0000, 0x4485_0800, 0x4402_0000, RETURN, NOP]));
    assert!(
        ir.render()
            .contains("f0 = ((f0 & #0xffffffff00000000) | a0)"),
        "{}",
        ir.render()
    );
    assert!(
        ir.render()
            .contains("f0 = ((f0 & #0xffffffff) | (a1 << #0x20))"),
        "{}",
        ir.render()
    );
}

#[test]
fn a_float_branch_reads_its_flag_before_a_comparison_in_its_slot() {
    // c.olt.s $f0, $f2; bc1f +8; c.olt.s $f2, $f0; jr $ra; nop; jr $ra; nop
    let ir = lifted(code(&[
        0x4602_0034,
        0x4500_0002,
        0x4600_1034,
        RETURN,
        NOP,
        RETURN,
        NOP,
    ]));
    let first = &ir.blocks[0].stmts;
    assert!(
        matches!(&first[1], Stmt::Assign { dest, .. } if dest.index == HELD[0]),
        "{}",
        ir.render()
    );
    assert!(matches!(
        first.last(),
        Some(Stmt::Brif {
            lhs: vlk_ir::ir::Expr::Reg { index, .. },
            target: 0x1010,
            ..
        }) if *index == HELD[0]
    ));
}

#[test]
fn position_independent_code_reads_its_own_address_from_t9() {
    // lui $v0, 2; addiu $v0, $v0, 0x10; addu $gp, $v0, $t9; jr $ra; nop
    let ir = lifted(code(&[0x3c02_0002, 0x2442_0010, 0x0059_e021, RETURN, NOP]));
    assert!(ir.render().contains("gp = #0x21010"), "{}", ir.render());
}

#[test]
fn a_function_starts_past_the_delay_slot_of_a_return() {
    // f: bal h; nop; jr $ra; nop; g: addiu; jr $ra; nop; h: jr $ra; nop
    let bytes = code(&[
        0x0411_0006,
        NOP,
        RETURN,
        NOP,
        0x2484_0001,
        RETURN,
        NOP,
        RETURN,
        NOP,
    ]);
    assert_eq!(
        function_starts(
            &bytes,
            0x1000,
            decode::Variant::default(),
            &FxHashSet::default(),
            &FxHashSet::default()
        ),
        [0x1010, 0x101c]
    );
    // A block a branch of the same function goes to is not a start:
    // beqz $a0, +12; nop; jr $ra; nop; addiu; jr $ra; nop
    let bytes = code(&[0x1080_0003, NOP, RETURN, NOP, 0x2484_0001, RETURN, NOP]);
    assert_eq!(
        function_starts(
            &bytes,
            0x1000,
            decode::Variant::default(),
            &FxHashSet::default(),
            &FxHashSet::default()
        ),
        [0u64; 0]
    );
    // The break a division guards itself with ends no function, and
    // what follows it is no delay slot:
    // bnez $a1, +8; divu $zero, $a0, $a1; break 7; mflo $v0; jr $ra; nop
    let bytes = code(&[
        0x14a0_0002,
        0x0085_001b,
        0x0007_000d,
        0x0000_1012,
        RETURN,
        NOP,
    ]);
    assert_eq!(
        function_starts(
            &bytes,
            0x1000,
            decode::Variant::default(),
            &FxHashSet::default(),
            &FxHashSet::default()
        ),
        [0u64; 0]
    );
    // Code past a return that jumps back into the function is its:
    // f: bal h; nop; move $v0, $a0; jr $ra; nop; b to the move; nop;
    // h: jr $ra; nop
    let bytes = code(&[
        0x0411_0006,
        NOP,
        0x0080_1025,
        RETURN,
        NOP,
        0x1000_fffc,
        NOP,
        RETURN,
        NOP,
    ]);
    assert_eq!(
        function_starts(
            &bytes,
            0x1000,
            decode::Variant::default(),
            &FxHashSet::default(),
            &FxHashSet::default()
        ),
        [0x101c]
    );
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
fn a_compact_branch_has_no_delay_slot() {
    // bltc $a0, $a1, +4; addiu $v0, $a1, 3; jrc $ra; addiu $v0, $a0, 0x100; jrc $ra
    let ir = lifted_r6(
        Isa::Mips32,
        &[
            0x5c85_0002,
            0x24a2_0003,
            COMPACT_RETURN,
            0x2482_0100,
            COMPACT_RETURN,
        ],
    );
    let first = &ir.blocks[0].stmts;
    assert!(
        matches!(
            first.as_slice(),
            [Stmt::Brif {
                cond: vlk_ir::ir::Cond::Lt,
                target: 0x100c,
                ..
            }]
        ),
        "{}",
        ir.render()
    );
    assert_eq!(ir.blocks[1].start, 0x1004);
    assert!(matches!(ir.blocks[1].stmts.last(), Some(Stmt::Ret { .. })));
}

#[test]
fn a_compact_branch_that_links_calls_only_when_taken() {
    // bgezalc $a0, +8; addiu $v0, $v0, 1; jrc $ra; ...
    let ir = lifted_r6(
        Isa::Mips32,
        &[0x1884_0002, 0x2442_0001, COMPACT_RETURN, NOP, NOP],
    );
    let rendered = ir.render();
    let first = &ir.blocks[0].stmts;
    // The link is set whether or not the branch is taken.
    assert!(
        matches!(
            first.as_slice(),
            [
                Stmt::Assign { .. },
                Stmt::Brif {
                    cond: vlk_ir::ir::Cond::Lt,
                    target: 0x1004,
                    ..
                }
            ]
        ),
        "{rendered}"
    );
    assert!(rendered.contains("ra = #0x1004"), "{rendered}");
    assert!(
        ir.blocks[1].stmts.iter().any(|stmt| matches!(
            stmt,
            Stmt::Call {
                target: Some(0x100c),
                ..
            }
        )),
        "{rendered}"
    );
    assert_eq!(ir.blocks[2].start, 0x1004);
}

#[test]
fn a_compact_call_returns_to_the_next_instruction() {
    // balc +4; addiu $v0, $v0, 1; jrc $ra; jrc $ra
    let ir = lifted_r6(
        Isa::Mips32,
        &[0xe800_0002, 0x2442_0001, COMPACT_RETURN, COMPACT_RETURN],
    );
    let stmts: Vec<_> = ir.blocks.iter().flat_map(|block| &block.stmts).collect();
    assert!(
        stmts.iter().any(|stmt| matches!(
            stmt,
            Stmt::Call {
                target: Some(0x100c),
                ..
            }
        )),
        "{}",
        ir.render()
    );
    assert!(ir.render().contains("v0 = ((v0 + #0x1)"), "{}", ir.render());
}

#[test]
fn release6_float_registers_each_hold_a_double_on_mips32() {
    // mov.d $f3, $f1; mfhc1 $v0, $f3; jrc $ra
    let ir = lifted_r6(Isa::Mips32, &[0x4620_08c6, 0x4462_1800, COMPACT_RETURN]);
    let rendered = ir.render();
    assert!(rendered.contains("f3 = f1"), "{rendered}");
    assert!(rendered.contains("v0 = ((f3 >> #0x20)"), "{rendered}");
}

#[test]
fn a_float_bit_branch_reads_its_register_before_its_slot_writes_it() {
    // bc1eqz $f4, +8; cmp.lt.s $f4, $f2, $f0; jrc $ra; nop; jrc $ra
    let ir = lifted_r6(
        Isa::Mips32,
        &[
            0x4524_0002,
            0x4680_1104,
            COMPACT_RETURN,
            NOP,
            COMPACT_RETURN,
        ],
    );
    let first = &ir.blocks[0].stmts;
    assert!(
        matches!(&first[0], Stmt::Assign { dest, .. } if dest.index == HELD[0]),
        "{}",
        ir.render()
    );
    assert!(matches!(
        first.last(),
        Some(Stmt::Brif {
            lhs: vlk_ir::ir::Expr::Reg { index, .. },
            cond: vlk_ir::ir::Cond::Eq,
            target: 0x100c,
            ..
        }) if *index == HELD[0]
    ));
}

#[test]
fn a_pc_relative_address_is_a_constant() {
    // nop; auipc $v0, 0x1; addiupc $v1, -4; jrc $ra
    let ir = lifted_r6(
        Isa::Mips64,
        &[NOP, 0xec5e_0001, 0xec67_ffff, COMPACT_RETURN],
    );
    let rendered = ir.render();
    assert!(rendered.contains("v0 = #0x11004"), "{rendered}");
    assert!(rendered.contains("v1 = #0x1004"), "{rendered}");
}

#[test]
fn a_compact_return_closes_a_function() {
    // jrc $ra; then a function that opens a frame.
    let bytes = code(&[
        0x2402_0001,
        COMPACT_RETURN,
        0x27bd_fff0,
        0x27bd_0010,
        COMPACT_RETURN,
    ]);
    assert_eq!(
        function_starts(
            &bytes,
            0x1000,
            R6,
            &FxHashSet::default(),
            &FxHashSet::default()
        ),
        vec![0x1008]
    );
}
