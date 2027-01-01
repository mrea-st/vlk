use super::*;
use vlk_base::target::Isa;

const PAIR: RegisterIndex = VARIABLE_BASE;

fn half(shift: u64) -> Expr {
    let pair = Expr::reg(PAIR, 64);
    match shift {
        0 => Expr::bin(BinOp::And, pair, Expr::number(LOW)),
        shift => Expr::bin(BinOp::Shr, pair, Expr::number(shift)),
    }
}

fn kept(bits: u64, value: Expr) -> Expr {
    let kept = Expr::bin(BinOp::And, Expr::reg(PAIR, 64), Expr::number(bits));
    Expr::bin(BinOp::Or, kept, value)
}

fn high(value: Expr) -> Expr {
    Expr::bin(BinOp::Shl, value, Expr::number(32))
}

fn set(value: Expr) -> Stmt {
    let dest = RegRef {
        index: PAIR,
        width: 64,
    };
    Stmt::assign(dest, value)
}

fn reads_pair(ir: &FunctionIr) -> bool {
    let halves = Halves::from_iter([(PAIR, [0, 0])]);
    (ir.code.blocks.iter().flat_map(|block| &block.stmts)).any(|stmt| touches(stmt, &halves))
}

#[test]
fn halves_set_and_read_apart_become_variables() {
    let load = |register| Expr::load(Expr::reg(register, 64), 4);
    let sum = Expr::bin(BinOp::Add, half(0), half(32));
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![
            set(Expr::bin(BinOp::Or, load(0), high(load(1)))),
            set(kept(HIGH, load(2))),
            set(kept(LOW, high(half(0)))),
            Stmt::ret(sum),
        ],
    );
    split(&mut ir);
    assert!(!reads_pair(&ir), "{}", ir.render());
    assert!(!ir.render().contains("<<"), "{}", ir.render());
    // Nothing reads what the first one sets, but each load stays one.
    let loads: usize = (ir.code.blocks[0].stmts.iter())
        .flat_map(Stmt::operands)
        .map(effects)
        .sum();
    assert_eq!(loads, 3, "{}", ir.render());
}

#[test]
fn a_variable_read_whole_stays_one() {
    let join = || {
        set(Expr::bin(
            BinOp::Or,
            Expr::reg(0, 32),
            high(Expr::reg(1, 32)),
        ))
    };
    let wide = Expr::bin(BinOp::Add, Expr::reg(PAIR, 64), Expr::number(1));
    let swap = Expr::bin(BinOp::Or, half(32), high(half(0)));
    let loaded = Expr::load(Expr::reg(2, 64), 8);
    for body in [
        vec![join(), Stmt::ret(wide)],
        vec![join(), set(swap), Stmt::ret(half(32))],
        vec![join(), set(loaded), Stmt::ret(half(32))],
    ] {
        let mut ir = FunctionIr::single_block(Isa::Arm32, body);
        let before = ir.render();
        split(&mut ir);
        assert_eq!(ir.render(), before);
    }
}
