use super::*;
use crate::testing::assign;

const EAX: u16 = 0;
const ECX: u16 = 1;
const ESP: u16 = 4;
const EBP: u16 = 5;

fn reg(index: u16) -> Expr {
    Expr::reg(index, 64)
}

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::bin(op, lhs, rhs)
}

fn at(base: u16, offset: i64) -> Expr {
    bin(BinOp::Add, reg(base), Expr::number(offset as u64))
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 4)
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
        assign(ESP, bin(BinOp::And, reg(ESP), Expr::number(0xffff_fff8))),
        assign(ESP, at(ESP, -16)),
    ];
    stmts.extend(code);
    stmts.extend([
        assign(ESP, reg(EBP)),
        assign(EBP, load(reg(ESP))),
        assign(ESP, at(ESP, 4)),
        Stmt::ret(reg(EAX)),
    ]);
    let mut ir = FunctionIr::single_block(Isa::I386, stmts);
    choose_alignment(&mut ir);
    ir.frame.entry_alignment.is_some()
}

#[test]
fn an_alignment_is_chosen_where_nothing_depends_on_it() {
    let masked = |mask| assign(EAX, bin(BinOp::And, at(ESP, 8), Expr::number(mask)));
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
fn an_index_may_be_set_into_the_address_of_an_aligned_local() {
    let index = |mask| assign(ECX, bin(BinOp::And, load(at(EBP, 8)), Expr::number(mask)));
    let element = |op| assign(EAX, load(bin(op, reg(ESP), reg(ECX))));
    // [esp | (i & 7)] and [esp + (i & 7)], in the eight bytes the rounding leaves clear.
    assert!(chosen(vec![index(7), element(BinOp::Or)]));
    assert!(chosen(vec![index(7), element(BinOp::Add)]));
    assert!(chosen(vec![index(7), element(BinOp::Xor)]));
    // A bit above them changes with what the rounding left.
    assert!(!chosen(vec![index(15), element(BinOp::Or)]));
    assert!(!chosen(vec![index(8), element(BinOp::Xor)]));
}

#[test]
fn no_alignment_is_chosen_where_a_result_shows_it() {
    // Bits of a local's address that the rounding leaves, and of an
    // argument's.
    for mask in [15, 8, 0xffff_fff0] {
        for base in [ESP, EBP] {
            let masked = bin(BinOp::And, at(base, 8), Expr::number(mask));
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
    let lower = Expr::choice(
        vlk_ir::ir::Cond::Eq,
        at(ESP, 8),
        at(EBP, 8),
        Expr::number(1),
        Expr::number(0),
    );
    assert!(!chosen(vec![assign(EAX, lower)]));
}

#[test]
fn what_either_of_two_locals_holds_is_no_address_kept_elsewhere() {
    // The address of a local is stored at `kept`; the code widens the double at one of
    // two others.
    let code = |kept| {
        let either = Expr::choice(
            vlk_ir::ir::Cond::Eq,
            reg(EAX),
            Expr::number(0),
            at(ESP, 8),
            at(ESP, 16),
        );
        let double = Expr::Load {
            addr: Box::new(either),
            width: 8,
            signed: false,
        };
        let widened = Expr::apply(
            vlk_ir::ir::Operation::RoundExtended(vlk_types::types::Precision::Double),
            vec![double, Expr::number(0)],
        );
        vec![store(at(ESP, kept), at(ESP, 8)), assign(EAX, widened)]
    };
    assert!(chosen(code(0)));
    assert!(!chosen(code(12)));
}

#[test]
fn the_stack_pointer_may_be_rounded_by_what_a_register_holds() {
    // r11, which passes nothing.
    const R11: u16 = 8;
    let chosen = |code: Vec<Stmt>, result: Expr| {
        let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc64);
        let mut stmts = vec![assign(30, reg(sp))];
        stmts.extend(code);
        stmts.extend([assign(sp, reg(30)), Stmt::ret(result)]);
        let mut ir = FunctionIr::single_block(Isa::PowerPc64, stmts);
        choose_alignment(&mut ir);
        ir.frame.entry_alignment.map(|entry| entry.modulus)
    };
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc64);
    let masked = vec![
        assign(R11, Expr::number(-32i64 as u64)),
        assign(sp, bin(BinOp::And, reg(sp), reg(R11))),
    ];
    assert_eq!(chosen(masked, Expr::number(0)), Some(32));
    let moved = || {
        vec![
            assign(R11, bin(BinOp::And, reg(sp), Expr::number(31))),
            assign(R11, bin(BinOp::Sub, Expr::number(-96i64 as u64), reg(R11))),
            assign(sp, bin(BinOp::Add, reg(sp), reg(R11))),
        ]
    };
    assert_eq!(chosen(moved(), Expr::number(0)), Some(32));
    // The result tells how far the stack pointer was from the multiple.
    assert_eq!(chosen(moved(), reg(R11)), None);
}
