use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{Cond, MachineInstruction};
use vlk_types::types::Convention;

use crate::passes::va_list::tests::{
    AREA_AT, LIST, LIST_AT, branch, field, function, give, jump, memory, plus, put, read, same,
    set, value, variable,
};

const COUNTED: RegisterIndex = 9;

fn low(expr: Expr) -> Expr {
    Expr::bin(BinOp::And, expr, Expr::number(0xffff_ffff))
}

/// Adds up integers. The count and the overflow pointer live in registers, and
/// the arguments past the registers have a loop of their own, which adds `more`.
fn split(more: i64) -> FunctionIr {
    let area = (AREA_AT - LIST_AT) as i64;
    let sum = |argument: Expr, more: i64| {
        let sum = Expr::bin(BinOp::Add, low(value(3, 8)), read(argument, 4));
        set(3, 8, low(if more == 0 { sum } else { plus(sum, more) }))
    };
    let count = || set(COUNTED, 8, plus(value(COUNTED, 8), -1));
    function(
        Isa::X86_64,
        false,
        vec![
            vec![
                put(field(0), Expr::number(8), 4),
                put(field(8), field(area + 0x80), 8),
                put(field(16), field(area), 8),
                set(1, 8, Expr::number(8)),
                set(2, 8, field(area + 0x80)),
                set(3, 8, Expr::number(0)),
                jump(2),
            ],
            vec![
                set(5, 8, low(value(1, 8))),
                set(1, 8, low(plus(low(value(1, 8)), 8))),
                sum(Expr::bin(BinOp::Add, field(area), value(5, 8)), 0),
                count(),
                branch(Cond::Eq, value(COUNTED, 8), 0, 4),
            ],
            vec![branch(Cond::Ls, low(value(1, 8)), 0x2f, 1)],
            vec![
                set(6, 8, value(2, 8)),
                set(2, 8, plus(value(2, 8), 8)),
                sum(value(6, 8), more),
                count(),
                branch(Cond::Ne, value(COUNTED, 8), 0, 3),
            ],
            // The frame goes.
            vec![
                put(field(0), Expr::number(0), 8),
                put(field(8), Expr::number(0), 8),
                put(field(16), Expr::number(0), 8),
                give(value(3, 8)),
            ],
        ],
    )
}

fn recovered(original: &FunctionIr) -> FunctionIr {
    let classes: Vec<List> = [false, true]
        .map(|floating| List {
            floating,
            pair: false,
            layout: Convention::SysV.variadic().expect("a list"),
            base: 0,
            sp: LIST,
            named: 1,
            named_floats: 0,
        })
        .into();
    let mut ir = original.clone();
    keep_in_list(&mut ir, &classes[0]);
    super::super::read_from_list(&mut ir, &classes[0]);
    crate::passes::dce::dce(&mut ir);
    let mut fresh = (0..16).map(variable).collect();
    let list = classes[0];
    let frame = super::super::contents::Frame::new(&[list], &[], ir.big_endian);
    let lists = [classes];
    while let Some(next) = super::super::region::recover(&ir, &lists, &frame, &mut fresh) {
        ir = next;
    }
    super::super::ways::join(&mut ir, &list);
    ir
}

fn arguments(ir: &FunctionIr) -> usize {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Machine {
                    instruction: MachineInstruction::VaArg(_),
                    ..
                }
            )
        })
        .count()
}

#[test]
fn a_list_kept_in_registers_is_read_in_one_loop() {
    // Ways that differ stay apart.
    for (more, reads) in [(0, 1), (1, 2)] {
        let original = split(more);
        let mut found = recovered(&original);
        assert_eq!(arguments(&found), reads, "{}", found.render());
        vlk_ir::ir::va_list::expand(&mut found.code.blocks, false);
        let states: Vec<_> = (1..=9)
            .map(|turns| (memory(&[]), vec![(variable(COUNTED), turns)]))
            .collect();
        same(&original, &found, &states);
    }
}
