use super::{returns_32, specialize_widths};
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
fn a_secondary_only_call_is_not_a_narrow_primary() {
    let mut call = two_outputs();
    if let StmtKind::Call(Call { outputs, .. }) = &mut call.kind {
        outputs.retain(|output| output.register == 1);
    }
    let blocks = vec![Block {
        start: 0,
        stmts: vec![call, Stmt::ret(Expr::reg(VARIABLE_BASE + 1, 64))],
    }];
    assert!(!returns_32(&blocks, &|_| true));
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
                        Expr::Const(0xffff_ffff),
                    ),
                    Expr::reg(VARIABLE_BASE + 1, 64),
                ],
            }),
        ],
    );
    let registers_used_only_at_32_bits = specialize_widths(&mut ir, &|_| true);
    assert!(registers_used_only_at_32_bits.contains(&VARIABLE_BASE));
    assert!(!registers_used_only_at_32_bits.contains(&(VARIABLE_BASE + 1)));
    let outputs = ir.blocks[0].stmts[0].call_outputs();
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
            assign(count, Expr::Const(u64::MAX)),
            assign(limit, word(Expr::reg(0, 64))),
        ],
    );
    ir.blocks.push(Block {
        start: 1,
        stmts: vec![
            assign(
                count,
                word(Expr::bin(BinOp::Add, Expr::reg(count, 64), Expr::Const(1))),
            ),
            Stmt::store(Expr::reg(1, 64), Expr::reg(count, 64), 4),
            Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Lt,
                    lhs: Expr::reg(count, 64),
                    rhs: Expr::reg(limit, 64),
                    target: 1,
                },
            },
        ],
    });
    ir.blocks.push(Block {
        start: 2,
        stmts: vec![Stmt::ret(Expr::reg(count, 64))],
    });
    let words = super::narrow_extended_words(&mut ir);
    assert_eq!(words, [count, limit].into_iter().collect());
    let narrow = |index| Expr::reg(index, 32);
    let stmts: Vec<&Stmt> = ir.blocks.iter().flat_map(|block| &block.stmts).collect();
    assert!(
        matches!(&stmts[0].kind, StmtKind::Assign { dest, value: Expr::Const(0xffff_ffff), .. }
        if dest.width == 32)
    );
    assert!(
        matches!(&stmts[1].kind, StmtKind::Assign { dest, value, .. }
        if dest.width == 32 && *value == Expr::reg(0, 64))
    );
    assert!(
        matches!(&stmts[2].kind, StmtKind::Assign { dest, value, .. }
        if dest.width == 32
            && *value == Expr::bin(BinOp::Add, narrow(count), Expr::Const(1)))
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
            Expr::bin(BinOp::Add, Expr::reg(mixed, 64), Expr::Const(1)),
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
    assert_eq!(format!("{:?}", ir.blocks[0].stmts), format!("{stmts:?}"));
}

#[test]
fn a_comparison_with_a_value_no_word_holds_stays_wide() {
    use vlk_ir::ir::Cond;
    let variable = VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::RiscV64,
        vec![
            assign(variable, word(Expr::reg(0, 64))),
            Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Cc,
                    lhs: Expr::reg(variable, 64),
                    rhs: Expr::Const(0x8000_0000),
                    target: 0,
                },
            },
        ],
    );
    super::narrow_extended_words(&mut ir);
    assert!(
        matches!(&ir.blocks[0].stmts[1].kind, StmtKind::Brif { lhs, rhs, .. }
        if *lhs == word(Expr::reg(variable, 32)) && *rhs == Expr::Const(0x8000_0000))
    );
}

#[test]
fn a_low_byte_written_over_a_narrow_value_in_the_block_returns_32_bits() {
    use vlk_ir::ir::BinOp;
    let low_byte = Expr::bin(
        BinOp::Or,
        Expr::bin(
            BinOp::And,
            Expr::reg(0, 64),
            Expr::Const(0xffff_ffff_ffff_ff00),
        ),
        Expr::reg(1, 64),
    );
    let ret = Stmt::ret(Expr::reg(0, 64));
    let narrow = vec![Block {
        start: 0,
        stmts: vec![
            assign(0, Expr::Const(0)),
            assign(0, low_byte.clone()),
            ret.clone(),
        ],
    }];
    assert!(returns_32(&narrow, &|_| false));
    // The upper bits are the entry value's when nothing narrow precedes it.
    let entry = vec![Block {
        start: 0,
        stmts: vec![assign(0, low_byte.clone()), ret.clone()],
    }];
    assert!(!returns_32(&entry, &|_| false));
    let wide = vec![Block {
        start: 0,
        stmts: vec![
            assign(0, Expr::Const(0)),
            assign(0, Expr::reg(2, 64)),
            assign(0, low_byte),
            ret,
        ],
    }];
    assert!(!returns_32(&wide, &|_| false));
}
