use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::RegRef;

const POINTER: RegisterIndex = 7;
const INDEX: RegisterIndex = 6;

fn word(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
}

fn add(lhs: Expr, rhs: Expr) -> Expr {
    Expr::bin(BinOp::Add, lhs, rhs)
}

fn sub(lhs: Expr, rhs: Expr) -> Expr {
    Expr::bin(BinOp::Sub, lhs, rhs)
}

fn times_four(value: Expr) -> Expr {
    Expr::bin(BinOp::Shl, value, Expr::number(2))
}

fn with_sign(value: Expr) -> Expr {
    Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    }
}

#[test]
fn a_pointer_stays_whole_and_an_index_keeps_its_sign() {
    let ir = FunctionIr::single_block(Isa::I386, vec![Stmt::ret(Expr::number(0))]);
    let nowhere = |_: &Expr| None;
    let data = |address: u64| (0x1000..0x2000).contains(&address);
    let addresses = Addresses::of(&ir, [POINTER], &nowhere, &data).expect("a 32-bit target");
    let pointer = || Expr::reg(POINTER, 64);
    let low_pointer = || Expr::reg(POINTER, 32);
    let index = || Expr::reg(INDEX, 32);
    let table = || Expr::address(0x1000);
    let minus = |by: i64| Expr::number(by as u64);
    for (value, expected) in [
        (
            word(add(low_pointer(), Expr::number(8))),
            Some(add(pointer(), Expr::number(8))),
        ),
        (
            word(add(pointer(), Expr::number(0xffff_fffc))),
            Some(add(pointer(), minus(-4))),
        ),
        (
            word(add(
                add(pointer(), word(times_four(index()))),
                Expr::number(4),
            )),
            Some(add(
                add(pointer(), times_four(with_sign(index()))),
                Expr::number(4),
            )),
        ),
        (
            add(pointer(), times_four(Expr::reg(INDEX, 8))),
            Some(add(pointer(), times_four(Expr::reg(INDEX, 8)))),
        ),
        (
            word(sub(pointer(), index())),
            Some(sub(pointer(), with_sign(index()))),
        ),
        (
            Expr::bin(BinOp::And, low_pointer(), Expr::number(0xffff_fff0)),
            Some(Expr::bin(BinOp::And, pointer(), minus(-16))),
        ),
        (
            word(add(times_four(index()), table())),
            Some(add(table(), times_four(with_sign(index())))),
        ),
        // Beside a pointer, a number that is also an address of data is a distance.
        (
            word(add(pointer(), table())),
            Some(add(pointer(), Expr::number(0x1000))),
        ),
        (word(add(index(), Expr::number(0x1000))), None),
        (word(sub(index(), pointer())), None),
        (word(sub(pointer(), low_pointer())), None),
        (Expr::bin(BinOp::And, pointer(), Expr::number(7)), None),
    ] {
        assert_eq!(
            addresses.address(&value),
            expected,
            "{}",
            value.render(Isa::I386)
        );
    }
}

#[test]
fn what_is_computed_from_a_pointer_is_one() {
    let assign = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    let step = word(add(Expr::reg(5, 64), Expr::number(4)));
    let stmts = vec![
        assign(5, Expr::reg(POINTER, 64)),
        assign(5, step.clone()),
        assign(3, step),
        assign(2, word(sub(Expr::reg(5, 64), Expr::reg(POINTER, 64)))),
        Stmt::ret(Expr::number(0)),
    ];
    let nowhere = |_: &Expr| None;
    let none = |_: u64| false;
    let ir = FunctionIr::single_block(Isa::RiscV32, stmts.clone());
    let addresses = Addresses::of(&ir, [POINTER], &nowhere, &none).expect("a 32-bit target");
    for (register, address) in [(5, true), (3, true), (2, false)] {
        assert_eq!(
            addresses.registers().any(|held| held == register),
            address,
            "{register}"
        );
    }
    let widened = addresses.widened(&ir, &mut []);
    let next = add(Expr::reg(5, 64), Expr::number(4));
    assert_eq!(widened.code.blocks[0].stmts[1], assign(5, next));
    assert_eq!(widened.code.blocks[0].stmts[3], stmts[3]);

    let wide = FunctionIr::single_block(Isa::X86_64, stmts);
    assert!(Addresses::of(&wide, [POINTER], &nowhere, &none).is_none());
}

#[test]
fn a_word_of_the_frame_holds_the_address_stored_in_it() {
    let stack = vlk_arch::arch::stack_pointer(Isa::RiscV32);
    let at = |offset: i64| add(Expr::reg(stack, 64), Expr::number(offset as u64));
    let load = |offset| Expr::load(at(offset), 4);
    let store = |offset, value| Stmt::store(at(offset), value, 4);
    let slots = |addr: &Expr| {
        [(-8, "held"), (-12, "copied"), (-16, "count")]
            .into_iter()
            .find(|(offset, _)| *addr == at(*offset))
            .map(|(_, name)| Slot::Word(name))
    };
    let none = |_: u64| false;
    let ir = FunctionIr::single_block(
        Isa::RiscV32,
        vec![
            store(-12, load(-8)),
            store(-8, word(add(Expr::reg(POINTER, 64), Expr::number(4)))),
            store(-16, Expr::number(3)),
            Stmt::ret(Expr::number(0)),
        ],
    );
    let addresses = Addresses::of(&ir, [POINTER], &slots, &none).expect("a 32-bit target");
    let mut words: Vec<_> = addresses.words().collect();
    words.sort_unstable();
    assert_eq!(words, ["copied", "held"]);
    assert_eq!(
        addresses.address(&word(add(load(-8), load(-16)))),
        Some(add(load(-8), with_sign(load(-16))))
    );
    // An index into the frame counts from a place in it.
    assert_eq!(
        addresses.address(&word(add(
            add(Expr::reg(stack, 64), load(-16)),
            Expr::number(12)
        ))),
        Some(add(at(12), with_sign(load(-16))))
    );
}
