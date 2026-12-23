use super::{Width, returned_width};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Call, Cond, Expr, FunctionIr, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::Convention;

fn width(isa: Isa, stmts: Vec<Stmt>) -> (Width, Vec<u16>) {
    let ir = FunctionIr::single_block(isa, stmts);
    let returned = returned_width(&ir, &|target| target == 0x1000).expect("an SSA form");
    (returned.width, returned.entered)
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(vlk_ir::ir::RegRef { index, width: 64 }, value)
}

fn ret(value: Expr) -> Stmt {
    Stmt::ret(value)
}

fn load(width: u8, signed: bool) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::Const(0x2000)),
        width,
        signed,
    }
}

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
    let stmts = vec![call, ret(Expr::reg(VARIABLE_BASE + 1, 64))];
    assert_eq!(width(Isa::AArch64, stmts).0, Width::Wide);
}

#[test]
fn a_low_byte_written_over_a_value_is_as_wide_as_the_value() {
    let low_byte = Expr::bin(
        BinOp::Or,
        Expr::bin(
            BinOp::And,
            Expr::reg(0, 64),
            Expr::Const(0xffff_ffff_ffff_ff00),
        ),
        load(1, false),
    );
    let after = |first: Vec<Stmt>| {
        let mut stmts = first;
        stmts.extend([assign(0, low_byte.clone()), ret(Expr::reg(0, 64))]);
        width(Isa::X86_64, stmts)
    };
    let word = (Width::Word, vec![]);
    assert_eq!(after(vec![assign(0, Expr::Const(0))]), word);
    assert_eq!(after(vec![assign(0, load(4, false))]), word);
    assert_eq!(after(vec![]), (Width::Word, vec![0]));
    let wide = vec![assign(0, Expr::Const(0)), assign(0, load(8, false))];
    assert_eq!(after(wide).0, Width::Wide);
}

/// The value the calling convention leaves above an `int` differs: zeros or
/// anything on most, copies of the sign on RISC-V and MIPS64, and on
/// PowerPC either, by the type's own signedness.
#[test]
fn an_extended_word_is_wide_only_where_an_int_is_not_held_so() {
    for (isa, zero, sign) in [
        (Isa::X86_64, Width::Word, Width::Wide),
        (Isa::AArch64, Width::Word, Width::Wide),
        (Isa::RiscV64, Width::Wide, Width::Word),
        (Isa::Mips64, Width::Wide, Width::Word),
        (Isa::PowerPc64, Width::Word, Width::Word),
    ] {
        for (signed, expected) in [(false, zero), (true, sign)] {
            let stmts = vec![assign(0, load(4, signed)), ret(Expr::reg(0, 64))];
            assert_eq!(width(isa, stmts).0, expected, "{isa:?} {signed}");
        }
        let difference = Expr::bin(BinOp::Sub, load(1, false), load(1, false));
        assert_eq!(width(isa, vec![ret(difference)]).0, sign, "{isa:?}");
    }
}

#[test]
fn constants_alone_do_not_tell_the_width() {
    let stmts = |value| vec![ret(Expr::Const(value))];
    assert_eq!(width(Isa::X86_64, stmts(0x2000)).0, Width::Constant);
    assert_eq!(width(Isa::X86_64, stmts(0xffff_ffff)).0, Width::Word);
    assert_eq!(width(Isa::X86_64, stmts(u64::MAX)).0, Width::Wide);
}

#[test]
fn a_value_held_since_entry_is_as_wide_as_its_register() {
    let mut ir = FunctionIr::single_block(
        Isa::RiscV64,
        vec![
            assign(8, Expr::reg(10, 64)),
            Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::reg(11, 64),
                    rhs: Expr::Const(0),
                    target: 2,
                },
            },
        ],
    );
    ir.blocks.push(Block {
        start: 1,
        stmts: vec![assign(8, load(4, true))],
    });
    ir.blocks.push(Block {
        start: 2,
        stmts: vec![ret(Expr::reg(8, 64))],
    });
    let returned = returned_width(&ir, &|_| false).expect("an SSA form");
    assert_eq!((returned.width, returned.entered), (Width::Word, vec![10]));
}
