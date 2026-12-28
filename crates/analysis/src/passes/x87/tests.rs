use super::{float, read_floats};
use crate::testing::assign;
use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::x86::{X87_RESULT, st};
use vlk_base::target::Isa;
use vlk_ir::ir::temporaries::X86_HELD;
use vlk_ir::ir::{Block, Expr, FunctionIr, Operation, Stmt, StmtKind};
use vlk_types::types::Precision::{self, Double, Single};

fn pair(position: u16, significand: Expr, top: Expr) -> [Stmt; 2] {
    [
        assign(st(position, false), significand),
        assign(st(position, true), top),
    ]
}

fn widened(position: u16, precision: Precision, value: &Expr) -> [Stmt; 2] {
    let of = |op| Expr::apply(op, vec![value.clone()]);
    pair(
        position,
        of(Operation::ExtendSignificand {
            from: precision,
            quiet: true,
        }),
        of(Operation::ExtendTop(precision)),
    )
}

fn moved(to: u16, from: u16) -> [Stmt; 2] {
    let of = |high| Expr::reg(st(from, high), 64);
    pair(to, of(false), of(true))
}

fn rounded(position: u16, precision: Precision) -> Stmt {
    let of = |high| Expr::reg(st(position, high), 64);
    Stmt::ret(Expr::apply(
        Operation::RoundExtended(precision),
        vec![of(false), of(true)],
    ))
}

fn block(start: u64, stmts: impl IntoIterator<Item = Stmt>) -> Block {
    Block {
        start,
        stmts: stmts.into_iter().collect(),
    }
}

/// What the last block of `blocks` returns after the pass.
fn returned(blocks: Vec<Block>) -> Expr {
    let mut ir = FunctionIr::single_block(Isa::I386, Vec::new());
    *ir.code.blocks = blocks;
    read_floats(&mut ir);
    match ir.code.blocks.last().and_then(|block| block.stmts.last()) {
        Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) => value.clone(),
        other => panic!("{other:?}"),
    }
}

fn read(place: usize, of: Precision, to: Precision) -> Expr {
    let value = Expr::reg(float(place, of), of.bits());
    Expr::apply(
        Operation::RoundExtended(to),
        vec![
            Expr::apply(
                Operation::ExtendSignificand {
                    from: of,
                    quiet: true,
                },
                vec![value.clone()],
            ),
            Expr::apply(Operation::ExtendTop(of), vec![value]),
        ],
    )
}

fn branch(target: u64) -> Stmt {
    Stmt::brif(
        vlk_ir::ir::Cond::Eq,
        Expr::reg(0, 64),
        Expr::number(0),
        target,
    )
}

#[test]
fn a_place_is_read_as_the_float_it_was_widened_from() {
    let a = Expr::reg(1, 64);
    // Moved to another place and pushed down by a second value.
    let stmts = widened(0, Double, &a)
        .into_iter()
        .chain(moved(1, 0))
        .chain(widened(0, Single, &a));
    let through = |last| returned(vec![block(0, stmts.clone().chain([last]))]);
    assert_eq!(through(rounded(1, Double)), read(1, Double, Double));
    assert_eq!(through(rounded(1, Single)), read(1, Double, Single));
    assert_eq!(through(rounded(0, Double)), read(0, Single, Double));
}

#[test]
fn a_place_every_way_gives_a_float_of_one_precision_is_read_as_it() {
    let a = Expr::reg(1, 64);
    let one = || pair(0, Expr::number(1 << 63), Expr::number(0x3fff));
    let joined = |first: [Stmt; 2], second: [Stmt; 2]| {
        returned(vec![
            block(0, first.into_iter().chain([branch(16)])),
            block(8, second),
            block(16, [rounded(0, Double)]),
        ])
    };
    let kept = joined(
        widened(0, Double, &a),
        widened(0, Double, &Expr::reg(2, 64)),
    );
    assert_eq!(kept, read(0, Double, Double));
    // One is a float of either precision.
    assert_eq!(
        joined(widened(0, Double, &a), one()),
        read(0, Double, Double)
    );
    assert_eq!(
        joined(widened(0, Single, &a), one()),
        read(0, Single, Double)
    );
    // A tenth is of neither, and one precision is not the other.
    let StmtKind::Ret {
        value: pair_read, ..
    } = rounded(0, Double).kind
    else {
        unreachable!()
    };
    let tenth = pair(0, Expr::number(0xcccc_cccc_cccc_cccd), Expr::number(0x3ffb));
    assert_eq!(joined(widened(0, Double, &a), tenth), pair_read);
    assert_eq!(
        joined(widened(0, Double, &a), widened(0, Single, &a)),
        pair_read
    );
}

#[test]
fn a_place_written_otherwise_is_no_float_known() {
    let a = Expr::reg(1, 64);
    let StmtKind::Ret {
        value: pair_read, ..
    } = rounded(0, Double).kind
    else {
        unreachable!()
    };
    let unmodeled = Stmt::from(StmtKind::Unsupported {
        text: String::new(),
        writes: Some(vec![st(0, false), st(0, true)]),
        reads: None,
    });
    let top = assign(st(0, true), Expr::number(0x3fff));
    for written in [unmodeled, top] {
        let stmts = widened(0, Double, &a)
            .into_iter()
            .chain([written, rounded(0, Double)]);
        assert_eq!(returned(vec![block(0, stmts)]), pair_read);
    }
}

#[test]
fn a_write_of_each_register_of_the_stack_goes_where_nothing_reads_it() {
    let registers: Vec<RegisterIndex> = (st(0, false)..X87_RESULT)
        .chain(X86_HELD..X86_HELD + 4)
        .collect();
    for &read in &registers {
        let mut stmts: Vec<Stmt> = registers
            .iter()
            .map(|&register| assign(register, Expr::number(1)))
            .collect();
        let ret = Stmt::ret(Expr::reg(read, 64));
        stmts.push(ret.clone());
        let mut blocks = vec![Block { start: 0, stmts }];
        super::drop_unread(&mut blocks);
        assert_eq!(blocks[0].stmts, [assign(read, Expr::number(1)), ret]);
    }
}
