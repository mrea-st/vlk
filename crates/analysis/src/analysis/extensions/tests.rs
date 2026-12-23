use super::*;

fn r(index: u16) -> Expr {
    Expr::reg(index, 64)
}

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Bin {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

/// A word read of a stack argument its declaration makes a short.
#[test]
fn a_read_of_a_narrow_stack_arguments_word_reads_its_value_and_extends_it() {
    const SP: u16 = 29;
    let rules = vlk_ir::ir::frame::Rules {
        sp: SP,
        convention: vlk_types::types::Convention::O32,
        alignment: None,
        narrow: true,
    };
    let state = State::on_entry(rules, []);
    let load = |offset: u64, width, signed| Expr::Load {
        addr: Box::new(bin(BinOp::Add, r(SP), Expr::Const(offset))),
        width,
        signed,
    };
    let read = |mut expr: Expr, signed, big_endian| {
        let slot = Slot {
            offset: 16,
            size: 4,
            extension: Extension {
                bits: 16,
                width: 32,
                signed,
            },
        };
        narrow_reads(&mut expr, &state, &[slot], big_endian);
        expr
    };
    let masked = |value| bin(BinOp::And, value, Expr::Const(0xffff_ffff));
    assert_eq!(read(load(16, 4, true), true, false), load(16, 2, true));
    assert_eq!(
        read(load(16, 4, false), true, false),
        masked(load(16, 2, true))
    );
    assert_eq!(read(load(16, 4, false), false, false), load(16, 2, false));
    let last = Expr::Load {
        addr: Box::new(bin(
            BinOp::Add,
            bin(BinOp::Add, r(SP), Expr::Const(16)),
            Expr::Const(2),
        )),
        width: 2,
        signed: false,
    };
    assert_eq!(read(load(16, 4, false), false, true), last);
    // The value itself, a byte of it, and the next argument.
    for expr in [load(16, 2, true), load(16, 1, false), load(20, 4, false)] {
        assert_eq!(read(expr.clone(), true, false), expr);
    }
}
