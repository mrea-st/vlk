use super::specialize_widths;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, FunctionIr, Operation, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::Convention;

fn two_outputs() -> Stmt {
    let mut outputs = vlk_ir::ir::fallback_call_outputs(
        Convention::Aapcs64,
        vlk_base::target::Isa::AArch64,
        Some([0, 1].into_iter().collect()),
    );
    for (index, output) in outputs.iter_mut().enumerate() {
        output.dest.index = VARIABLE_BASE + index as u16;
    }
    outputs.reverse();
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
            floats_named: true,
            clobbers: Some([0, 1].into_iter().collect()),
            outputs,
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs64)
        }),
    }
}

#[test]
fn specializing_a_primary_keeps_secondary_bits_and_provenance() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            two_outputs(),
            Stmt::ret(Expr::Apply {
                op: Operation::Results,
                args: vec![
                    Expr::bin(
                        vlk_ir::ir::BinOp::And,
                        Expr::reg(VARIABLE_BASE, 64),
                        Expr::number(0xffff_ffff),
                    ),
                    Expr::reg(VARIABLE_BASE + 1, 64),
                ],
            }),
        ],
    );
    let registers_used_only_at_32_bits = specialize_widths(&mut ir, &|_| true);
    assert!(registers_used_only_at_32_bits.contains(&VARIABLE_BASE));
    assert!(!registers_used_only_at_32_bits.contains(&(VARIABLE_BASE + 1)));
    let outputs = ir.code.blocks[0].stmts[0].call_outputs();
    assert_eq!(
        outputs
            .iter()
            .map(|output| (output.register, output.dest.index, output.dest.width))
            .collect::<Vec<_>>(),
        [(1, VARIABLE_BASE + 1, 64), (0, VARIABLE_BASE, 32),]
    );
}
fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(vlk_ir::ir::RegRef { index, width: 64 }, value)
}

fn word(value: Expr) -> Expr {
    Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    }
}

#[test]
fn a_variable_of_extended_words_becomes_a_32_bit_variable() {
    use vlk_ir::ir::{BinOp, Cond};
    let (count, limit) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut ir = FunctionIr::single_block(
        Isa::RiscV64,
        vec![
            assign(count, Expr::number(u64::MAX)),
            assign(limit, word(Expr::reg(0, 64))),
        ],
    );
    ir.code.blocks.push(Block {
        start: 1,
        stmts: vec![
            assign(
                count,
                word(Expr::bin(BinOp::Add, Expr::reg(count, 64), Expr::number(1))),
            ),
            Stmt::store(Expr::reg(1, 64), Expr::reg(count, 64), 4),
            Stmt::brif(Cond::Lt, Expr::reg(count, 64), Expr::reg(limit, 64), 1),
        ],
    });
    ir.code.blocks.push(Block {
        start: 2,
        stmts: vec![Stmt::ret(Expr::reg(count, 64))],
    });
    let words = super::narrow_extended_words(&mut ir);
    assert_eq!(words, [count, limit].into_iter().collect());
    let narrow = |index| Expr::reg(index, 32);
    let stmts: Vec<&Stmt> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .collect();
    assert!(
        matches!(&stmts[0].kind, StmtKind::Assign { dest, value: Expr::Const(0xffff_ffff, _), .. }
        if dest.width == 32)
    );
    assert!(
        matches!(&stmts[1].kind, StmtKind::Assign { dest, value, .. }
        if dest.width == 32 && *value == Expr::reg(0, 64))
    );
    assert!(
        matches!(&stmts[2].kind, StmtKind::Assign { dest, value, .. }
        if dest.width == 32
            && *value == Expr::bin(BinOp::Add, narrow(count), Expr::number(1)))
    );
    assert!(matches!(&stmts[3].kind, StmtKind::Store { value, .. } if *value == narrow(count)));
    assert!(matches!(&stmts[4].kind, StmtKind::Brif { lhs, rhs, .. }
        if *lhs == narrow(count) && *rhs == narrow(limit)));
    assert!(matches!(&stmts[5].kind, StmtKind::Ret { value, .. } if *value == word(narrow(count))));
}

#[test]
fn a_variable_that_may_hold_more_than_a_word_is_left_alone() {
    use vlk_ir::ir::BinOp;
    let (copy, loaded, mixed, register) = (
        VARIABLE_BASE,
        VARIABLE_BASE + 1,
        VARIABLE_BASE + 2,
        VARIABLE_BASE + 3,
    );
    let stmts = vec![
        // A copy of a register that came in, a 64-bit load, a word in
        // one place and a sum in another, and a variable a call writes.
        assign(copy, Expr::reg(0, 64)),
        assign(
            loaded,
            Expr::Load {
                addr: Box::new(Expr::reg(1, 64)),
                width: 8,
                signed: false,
            },
        ),
        assign(mixed, word(Expr::reg(0, 64))),
        assign(
            mixed,
            Expr::bin(BinOp::Add, Expr::reg(mixed, 64), Expr::number(1)),
        ),
        assign(register, word(Expr::reg(copy, 64))),
        Stmt::machine(
            vlk_ir::ir::MachineInstruction::Rdtsc,
            vec![Expr::reg(register, 64)],
            Vec::new(),
        ),
        // A machine register may hold anything on entry.
        assign(2, word(Expr::reg(0, 64))),
        Stmt::ret(Expr::reg(mixed, 64)),
    ];
    let mut ir = FunctionIr::single_block(Isa::RiscV64, stmts.clone());
    assert!(super::narrow_extended_words(&mut ir).is_empty());
    assert_eq!(
        format!("{:?}", ir.code.blocks[0].stmts),
        format!("{stmts:?}")
    );
}

#[test]
fn a_low_address_is_kept_whole_and_the_number_it_equals_is_a_word() {
    let variable = VARIABLE_BASE;
    for (value, words) in [(Expr::address(0x3a50), 0), (Expr::number(0x3a50), 1)] {
        let stmts = vec![assign(variable, value), Stmt::ret(Expr::reg(variable, 64))];
        let mut ir = FunctionIr::single_block(Isa::RiscV64, stmts);
        assert_eq!(super::narrow_extended_words(&mut ir).len(), words);
    }
}

#[test]
fn a_comparison_with_a_value_no_word_holds_stays_wide() {
    use vlk_ir::ir::Cond;
    let variable = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::RiscV64,
        vec![
            assign(variable, word(Expr::reg(0, 64))),
            Stmt::brif(
                Cond::Cc,
                Expr::reg(variable, 64),
                Expr::number(0x8000_0000),
                0,
            ),
        ],
    );
    super::narrow_extended_words(&mut ir);
    assert!(
        matches!(&ir.code.blocks[0].stmts[1].kind, StmtKind::Brif { lhs, rhs, .. }
        if *lhs == word(Expr::reg(variable, 32)) && *rhs == Expr::number(0x8000_0000))
    );
}

#[test]
fn the_bits_in_which_two_words_differ_are_compared_as_a_word() {
    use vlk_ir::ir::{BinOp, Cond};
    let differ = |a, b| Expr::bin(BinOp::Xor, a, b);
    let mut ir = FunctionIr::single_block(
        Isa::RiscV64,
        vec![Stmt::brif(
            Cond::Cc,
            differ(word(Expr::reg(0, 32)), word(Expr::reg(1, 32))),
            Expr::number(1),
            0,
        )],
    );
    super::narrow_extended_words(&mut ir);
    assert!(
        matches!(&ir.code.blocks[0].stmts[0].kind, StmtKind::Brif { width: 32, lhs, .. }
        if *lhs == differ(Expr::reg(0, 32), Expr::reg(1, 32)))
    );
}

#[test]
fn a_register_some_path_returns_as_it_came_in_is_returned_whole() {
    use vlk_ir::ir::{BinOp, Cond};
    let low = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    for (every_path, width) in [(false, 64), (true, 32)] {
        let mut entry = vec![Stmt::brif(
            Cond::Eq,
            low(Expr::reg(1, 64)),
            Expr::number(0),
            2,
        )];
        if every_path {
            entry.insert(0, assign(0, low(Expr::reg(2, 64))));
        }
        let mut ir = FunctionIr::single_block(Isa::X86_64, entry);
        ir.code.blocks.push(Block {
            start: 1,
            stmts: vec![assign(0, low(Expr::reg(3, 64)))],
        });
        ir.code.blocks.push(Block {
            start: 2,
            stmts: vec![Stmt::ret(Expr::reg(0, 64))],
        });
        specialize_widths(&mut ir, &|_| false);
        assert_eq!(ir.code.blocks[2].stmts[0], Stmt::ret(Expr::reg(0, width)));
    }
}

#[test]
fn a_word_a_call_extends_by_its_sign_is_returned_whole() {
    for (isa, convention, width) in [
        (Isa::RiscV64, Convention::Lp64, 64),
        (Isa::Mips64, Convention::N64, 64),
        (Isa::AArch64, Convention::Aapcs64, 32),
    ] {
        let returned = convention.results()[0];
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt {
                    at: None,
                    kind: StmtKind::Call(Call {
                        target: Some(0x1000),
                        args: Some(Vec::new()),
                        outputs: vlk_ir::ir::fallback_call_outputs(
                            convention,
                            isa,
                            Some([returned].into_iter().collect()),
                        ),
                        ..Call::new(vlk_types::types::CallKind::Tail, convention)
                    }),
                },
                Stmt::ret(Expr::reg(returned, 64)),
            ],
        );
        specialize_widths(&mut ir, &|_| true);
        assert_eq!(
            ir.code.blocks[0].stmts[1],
            Stmt::ret(Expr::reg(returned, width)),
            "{isa:?}"
        );
    }
}

#[test]
fn a_word_an_instruction_leaves_is_read_without_a_mask() {
    use vlk_ir::ir::{BinOp, MachineInstruction, RegRef};
    let low = |width| {
        let mut ir = FunctionIr::single_block(
            Isa::I386,
            vec![
                Stmt {
                    at: None,
                    kind: StmtKind::Machine {
                        instruction: MachineInstruction::Xgetbv,
                        inputs: vec![Expr::number(0)],
                        outputs: vec![RegRef::new(VARIABLE_BASE, width)],
                    },
                },
                Stmt::ret(Expr::bin(
                    BinOp::And,
                    Expr::reg(VARIABLE_BASE, 64),
                    Expr::number(0xffff_ffff),
                )),
            ],
        );
        super::read_words(&mut ir);
        let StmtKind::Ret { value, .. } = &ir.code.blocks[0].stmts[1].kind else {
            panic!("a return");
        };
        !matches!(value, Expr::Bin { .. })
    };
    assert!(low(32));
    assert!(!low(64));
}

#[test]
fn a_register_is_a_word_where_its_values_and_what_is_needed_of_them_are() {
    use vlk_ir::ir::BinOp;
    let loaded = |width| Expr::load(Expr::reg(1, 64), width);
    let byte = |value| Expr::bin(BinOp::And, value, Expr::number(0xff));
    let high = |value| Expr::bin(BinOp::Shr, value, Expr::number(8));
    for (value, used, word) in [
        (loaded(4), byte(Expr::reg(3, 64)), true),
        (Expr::number(7), byte(high(Expr::reg(3, 64))), true),
        (Expr::address(0x4000), byte(Expr::reg(3, 64)), false),
        (loaded(8), byte(Expr::reg(3, 64)), false),
        (loaded(4), Expr::reg(3, 64), false),
    ] {
        let name = format!("{value:?} read as {used:?}");
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![assign(3, value), Stmt::store(Expr::reg(2, 64), used, 8)],
        );
        let words = specialize_widths(&mut ir, &|_| false);
        assert_eq!(words.contains(&3), word, "{name}");
    }
}

#[test]
fn a_byte_of_a_word_stays_a_byte_without_its_mask() {
    use vlk_ir::ir::BinOp;
    let high_bits = |byte| Expr::bin(BinOp::Shr, byte, Expr::number(4));
    let byte = Expr::reg(3, 8);
    let masked = Expr::bin(BinOp::And, byte.clone(), Expr::number(0xffff_ffff));
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![
            assign(3, Expr::load(Expr::reg(1, 64), 4)),
            Stmt::store(Expr::reg(2, 64), high_bits(masked), 4),
        ],
    );
    assert!(specialize_widths(&mut ir, &|_| false).contains(&3));
    assert_eq!(
        ir.code.blocks[0].stmts[1],
        Stmt::store(Expr::reg(2, 64), high_bits(byte), 4)
    );
}
