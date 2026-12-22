use super::*;
use vlk_ir::ir::RegRef;

const EAX: u16 = 0;
const ESP: u16 = 4;
const EBP: u16 = 5;

fn reg(index: u16) -> Expr {
    Expr::reg(index, 64)
}

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::bin(op, lhs, rhs)
}

fn at(base: u16, offset: i64) -> Expr {
    bin(BinOp::Add, reg(base), Expr::constant(offset as u64))
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::Store {
        addr,
        value,
        width: 4,
        at: None,
    }
}

fn load(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    }
}

/// Whether an alignment is chosen for `push ebp; mov ebp, esp; and esp, -8;
/// sub esp, 16`, `code`, and a return: the locals are above `esp`, and the
/// arguments above `ebp + 8`.
fn chosen(code: Vec<Stmt>) -> bool {
    let mut stmts = vec![
        assign(ESP, at(ESP, -4)),
        store(reg(ESP), reg(EBP)),
        assign(EBP, reg(ESP)),
        assign(ESP, bin(BinOp::And, reg(ESP), Expr::Const(0xffff_fff8))),
        assign(ESP, at(ESP, -16)),
    ];
    stmts.extend(code);
    stmts.extend([
        assign(ESP, reg(EBP)),
        assign(EBP, load(reg(ESP))),
        assign(ESP, at(ESP, 4)),
        Stmt::Ret {
            value: reg(EAX),
            at: None,
        },
    ]);
    let mut ir = FunctionIr::single_block(Isa::I386, stmts);
    choose_alignment(&mut ir);
    ir.entry_alignment == Some(CHOSEN)
}

#[test]
fn an_alignment_is_chosen_where_nothing_depends_on_it() {
    let masked = |mask| assign(EAX, bin(BinOp::And, at(ESP, 8), Expr::Const(mask)));
    assert!(chosen(vec![assign(EAX, load(at(EBP, 8)))]));
    assert!(chosen(vec![store(at(ESP, 8), load(at(EBP, 8)))]));
    // The address of a local passed on, and its bits below the rounding.
    assert!(chosen(vec![store(reg(ESP), at(ESP, 8))]));
    assert!(chosen(vec![masked(7)]));
    assert!(chosen(vec![masked(0xffff_ffff)]));
    // The distance between two locals.
    assert!(chosen(vec![assign(
        EAX,
        bin(BinOp::Sub, at(ESP, 8), reg(ESP))
    )]));
}

#[test]
fn no_alignment_is_chosen_where_a_result_shows_it() {
    // Bits of a local's address that the rounding leaves, and of an
    // argument's.
    for mask in [15, 8, 0xffff_fff0] {
        for base in [ESP, EBP] {
            let masked = bin(BinOp::And, at(base, 8), Expr::Const(mask));
            assert!(!chosen(vec![assign(EAX, masked)]), "{base} {mask:#x}");
        }
    }
    // The distance from a local to an argument: at once, and with the
    // local's address kept in memory meanwhile.
    let distance = |local| assign(EAX, bin(BinOp::Sub, at(EBP, 8), local));
    assert!(!chosen(vec![distance(at(ESP, 8))]));
    assert!(!chosen(vec![
        store(at(ESP, 4), at(ESP, 8)),
        distance(load(at(ESP, 4))),
    ]));
    // Which of the two is lower.
    let lower = Expr::Select {
        cond: vlk_ir::ir::Cond::Eq,
        lhs: Box::new(at(ESP, 8)),
        rhs: Box::new(at(EBP, 8)),
        then: Box::new(Expr::Const(1)),
        els: Box::new(Expr::Const(0)),
    };
    assert!(!chosen(vec![assign(EAX, lower)]));
}
