use super::*;
use vlk_base::target::Isa;

#[test]
fn a_word_returned_from_the_frame_is_read_a_member_at_a_time() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset as u64));
    let load = |addr: Expr, width: u8| Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    };
    let part = |offset: i64, shift: u64| {
        let part = Expr::bin(BinOp::And, load(slot(offset), 4), Expr::Const(0xffff_ffff));
        match shift {
            0 => part,
            shift => Expr::bin(BinOp::Shl, part, Expr::Const(shift)),
        }
    };
    let little = Expr::bin(BinOp::Or, part(-16, 0), part(-12, 32));
    let big = Expr::bin(BinOp::Or, part(-16, 32), part(-12, 0));
    let outside = load(Expr::reg(7, 64), 8);
    for (value, big_endian, expected) in [
        (load(slot(-16), 8), false, Some(little)),
        (load(slot(-16), 8), true, Some(big)),
        (load(slot(-16), 4), false, None),
        (outside, false, None),
    ] {
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(value.clone())]);
        ir.big_endian = big_endian;
        assert_eq!(
            split_returned(&mut ir, 0, 8, &[(0, 4), (4, 4)]),
            expected.is_some()
        );
        assert_eq!(
            ir.blocks[0].stmts,
            [Stmt::ret(expected.unwrap_or(value))],
            "{}",
            ir.render()
        );
    }
}
