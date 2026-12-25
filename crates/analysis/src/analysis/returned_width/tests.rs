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
        addr: Box::new(Expr::number(0x2000)),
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
            Expr::number(0xffff_ffff_ffff_ff00),
        ),
        load(1, false),
    );
    let after = |first: Vec<Stmt>| {
        let mut stmts = first;
        stmts.extend([assign(0, low_byte.clone()), ret(Expr::reg(0, 64))]);
        width(Isa::X86_64, stmts)
    };
    let word = (Width::Word, vec![]);
    assert_eq!(after(vec![assign(0, Expr::number(0))]), word);
    assert_eq!(after(vec![assign(0, load(4, false))]), word);
    assert_eq!(after(vec![]), (Width::Word, vec![0]));
    let wide = vec![assign(0, Expr::number(0)), assign(0, load(8, false))];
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
    let stmts = |value| vec![ret(Expr::number(value))];
    assert_eq!(width(Isa::X86_64, stmts(0x2000)).0, Width::Constant);
    assert_eq!(width(Isa::X86_64, stmts(0xffff_ffff)).0, Width::Word);
    assert_eq!(width(Isa::X86_64, stmts(u64::MAX)).0, Width::Wide);
}

#[test]
fn a_constant_made_of_parts_is_as_wide_as_their_sum() {
    for (upper, lower, expected) in [
        (0x4000, -0x660, Width::Constant),
        (-0x12000, -0x345, Width::Word),
        (0x7fff_f000, 0x7ff + 0x801, Width::Wide),
    ] {
        let part = Expr::number(lower as u64);
        let stmts = vec![
            assign(10, Expr::number(upper as u64)),
            assign(10, Expr::bin(BinOp::Add, Expr::reg(10, 64), part)),
            ret(Expr::reg(10, 64)),
        ];
        assert_eq!(width(Isa::RiscV64, stmts).0, expected, "{upper:#x}");
    }
}

#[test]
fn a_value_held_since_entry_is_as_wide_as_its_register() {
    let mut ir = FunctionIr::single_block(
        Isa::RiscV64,
        vec![
            assign(8, Expr::reg(10, 64)),
            Stmt::brif(Cond::Eq, Expr::reg(11, 64), Expr::number(0), 2),
        ],
    );
    ir.code.blocks.push(Block {
        start: 1,
        stmts: vec![assign(8, load(4, true))],
    });
    ir.code.blocks.push(Block {
        start: 2,
        stmts: vec![ret(Expr::reg(8, 64))],
    });
    let returned = returned_width(&ir, &|_| false).expect("an SSA form");
    assert_eq!((returned.width, returned.entered), (Width::Word, vec![10]));
}

/// Whichever of two values a function returns.
fn either(isa: Isa, one: Vec<Stmt>, other: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        isa,
        vec![Stmt::brif(
            Cond::Eq,
            Expr::reg(VARIABLE_BASE, 64),
            Expr::number(0),
            2,
        )],
    );
    for (start, mut stmts) in [(1, one), (2, other)] {
        stmts.push(ret(Expr::reg(VARIABLE_BASE + 1, 64)));
        ir.code.blocks.push(Block { start, stmts });
    }
    ir
}

#[test]
fn a_result_extended_both_ways_is_no_word_on_powerpc() {
    let words = |one, other| {
        let set = |signed| vec![assign(VARIABLE_BASE + 1, load(4, signed))];
        let ir = either(Isa::PowerPc64, set(one), set(other));
        returned_width(&ir, &|_| false).expect("an SSA form").width
    };
    assert_eq!(words(true, true), Width::Word);
    assert_eq!(words(false, false), Width::Word);
    assert_eq!(words(true, false), Width::Wide);
}

/// The least `int` divided by -1 is 2³¹.
#[test]
fn a_quotient_of_words_is_a_word_where_the_divisor_is_not_minus_one() {
    let quotient = |divisor| {
        let value = Expr::op(BinOp::DivS, 64, load(4, true), divisor);
        width(Isa::RiscV64, vec![ret(value)]).0
    };
    assert_eq!(quotient(load(4, true)), Width::Wide);
    assert_eq!(quotient(Expr::number(u64::MAX)), Width::Wide);
    assert_eq!(quotient(Expr::number(10)), Width::Word);
    assert_eq!(quotient(load(2, false)), Width::Word);
}

/// `0xffffffff` beside the result of a callee is -1 where that may be an
/// `int`, and a number of 64 bits where the callee is declared to return one.
#[test]
fn a_declared_wide_result_makes_the_negative_word_beside_it_wide() {
    for (name, expected) in [("atoi", Width::Word), ("strlen", Width::Wide)] {
        let mut image = vlk_loader::loader::Image::from_code(Isa::AArch64, 0, Vec::new());
        image.imports.insert(0x3000, name.to_owned());
        let program = vlk_program::program::Program::new(image);
        let mut call = two_outputs();
        if let StmtKind::Call(call) = &mut call.kind {
            call.target = None;
            call.through = Some(Expr::load(Expr::number(0x3000), 8));
            call.outputs.retain(|output| output.register == 0);
            call.outputs[0].dest.index = VARIABLE_BASE + 1;
        }
        let ir = either(
            Isa::AArch64,
            vec![call],
            vec![assign(VARIABLE_BASE + 1, Expr::number(0xffff_ffff))],
        );
        let returned = returned_width(&ir, &|_| false).expect("an SSA form");
        let returned = super::with_words(&program, &ir, ir.addr, returned);
        assert_eq!(returned.width, expected, "{name}");
    }
}
