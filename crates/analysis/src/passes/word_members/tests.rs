use super::*;
use vlk_base::target::Isa;

#[test]
fn a_word_returned_from_the_frame_is_read_a_member_at_a_time() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let load = |addr: Expr, width: u8| Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    };
    let part = |offset: i64, shift: u64| {
        let part = Expr::bin(BinOp::And, load(slot(offset), 4), Expr::number(0xffff_ffff));
        match shift {
            0 => part,
            shift => Expr::bin(BinOp::Shl, part, Expr::number(shift)),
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
            ir.code.blocks[0].stmts,
            [Stmt::ret(expected.unwrap_or(value))],
            "{}",
            ir.render()
        );
    }
}

fn part(shift: u64, kept: u64) -> Expr {
    let word = Expr::reg(7, 64);
    let word = if shift == 0 {
        word
    } else {
        Expr::bin(BinOp::Shr, word, Expr::number(shift))
    };
    Expr::bin(BinOp::And, word, Expr::number(kept))
}

/// The members of `struct { uint32_t a; uint16_t b; uint8_t c[2]; }` in one register.
const PLACES: [(u64, u8); 4] = [(0, 4), (4, 2), (6, 1), (7, 1)];

#[test]
fn members_of_differing_sizes_become_variables() {
    let sum = |lhs, rhs| Expr::bin(BinOp::Add, lhs, rhs);
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(sum(
            sum(part(0, 0xffff_ffff), part(32, 0xffff)),
            Expr::bin(BinOp::Shr, Expr::reg(7, 64), Expr::number(56)),
        ))],
    );
    let variables = split(&mut ir, 7, 8, &PLACES).expect("whole members are read");
    assert_eq!(
        ir.code.blocks[0].stmts.last(),
        Some(&Stmt::ret(sum(
            sum(Expr::reg(variables[0], 32), Expr::reg(variables[1], 16)),
            Expr::reg(variables[3], 8),
        )))
    );
    assert_eq!(ir.code.blocks[0].stmts.len(), 5);
}

#[test]
fn a_member_is_read_with_its_sign() {
    let extended = |value, width| Expr::SignExtend {
        value: Box::new(value),
        width,
    };
    let word = || Expr::reg(7, 64);
    let shifted = |value, bits| Expr::inferred(BinOp::Sar, value, Expr::number(bits));
    let upper = Expr::bin(BinOp::Shr, word(), Expr::number(32));
    for (value, member) in [
        (extended(word(), 4), Some((0, 4))),
        (extended(upper.clone(), 2), Some((1, 2))),
        (shifted(extended(word(), 8), 56), Some((3, 1))),
        (shifted(extended(upper, 4), 24), Some((3, 1))),
        (extended(word(), 2), None),
        (shifted(extended(word(), 8), 48), None),
    ] {
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(value.clone())]);
        let variables = split(&mut ir, 7, 8, &PLACES);
        let expected = member.map_or(value, |(member, width)| {
            let variables = variables.expect("a whole member is read");
            extended(Expr::reg(variables[member], 64), width)
        });
        assert_eq!(ir.code.blocks[0].stmts.last(), Some(&Stmt::ret(expected)));
    }
    // The upper half of a member is read from that member.
    let half = |word| Stmt::ret(shifted(extended(word, 4), 16));
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![half(word())]);
    let variables = split(&mut ir, 7, 8, &PLACES).expect("a whole member is read");
    assert_eq!(
        ir.code.blocks[0].stmts.last(),
        Some(&half(Expr::reg(variables[0], 64)))
    );
}

#[test]
fn a_member_shifted_down_in_a_word_leaves_the_bits_above_it_clear() {
    let extended = |value, width| Expr::SignExtend {
        value: Box::new(value),
        width,
    };
    let upper = Expr::bin(BinOp::Shr, Expr::reg(7, 64), Expr::number(32));
    let value = Expr::op(BinOp::Sar, 32, extended(upper, 4), Expr::number(24));
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(value)]);
    let variables = split(&mut ir, 7, 8, &PLACES).expect("a whole member is read");
    let member = extended(Expr::reg(variables[3], 64), 1);
    let expected = Expr::bin(BinOp::And, member, Expr::number(0xffff_ffff));
    assert_eq!(ir.code.blocks[0].stmts.last(), Some(&Stmt::ret(expected)));
}

#[test]
fn a_read_across_members_keeps_the_word() {
    let ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(part(16, 0xffff_ffff))]);
    let mut split_ir = ir.clone();
    assert_eq!(split(&mut split_ir, 7, 8, &PLACES), None);
    assert_eq!(split_ir.code.blocks[0].stmts, ir.code.blocks[0].stmts);
}

#[test]
fn a_copy_of_the_word_is_read_a_member_at_a_time() {
    use vlk_types::types::{CType, Param};
    let copy = 40;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::assign(
                RegRef {
                    index: copy,
                    width: 64,
                },
                Expr::reg(7, 64),
            ),
            Stmt::ret(Expr::bin(
                BinOp::And,
                Expr::reg(copy, 64),
                Expr::number(0xffff_ffff),
            )),
        ],
    );
    ir.declaration.params = vec![Param {
        index: 7,
        name: "a0".to_owned(),
        ty: CType::U64,
    }];
    ir.code.variable_registers.insert(copy, 7);
    let variables = split(&mut ir, 7, 8, &PLACES).expect("a whole member is read");
    let stmts = &ir.code.blocks[0].stmts;
    assert_eq!(stmts.len(), PLACES.len() + 1);
    assert_eq!(stmts.last(), Some(&Stmt::ret(Expr::reg(variables[0], 32))));
}
