use super::*;
use crate::ir::semantics::{evaluate, holds, mask, scalar};
use vlk_arch::arch::RegisterIndex;

const VALUES: [u64; 9] = [
    0,
    1,
    0x7f,
    0x80,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    1 << 63,
    u64::MAX,
];

fn operands(register: RegisterIndex, value: u64) -> Vec<Expr> {
    let reg = |width| Expr::reg(register, width);
    vec![
        Expr::number(value),
        reg(8),
        reg(32),
        reg(64),
        Expr::bin(BinOp::Add, reg(64), Expr::number(1)),
    ]
}

#[test]
fn an_operation_computes_at_the_width_it_is_given() {
    use BinOp::*;
    for op in [
        Add, Sub, Mul, MulHigh, MulHighS, And, Or, Xor, Shl, Shr, Sar, DivS, ModS, DivU, ModU,
    ] {
        for width in [8u8, 16, 32, 64] {
            let bits = u32::from(width);
            for (a, b) in VALUES
                .iter()
                .flat_map(|a| VALUES.iter().map(move |b| (*a, *b)))
            {
                let b = match op {
                    Shl | Shr | Sar => b & 7,
                    _ => b,
                };
                let given = |register| Some([a, b][register as usize]);
                for lhs in operands(0, a) {
                    for rhs in operands(1, b) {
                        let value = |expr: &Expr| evaluate(expr, &given).unwrap() & mask(bits);
                        let (x, y) = (value(&lhs), value(&rhs));
                        if matches!(op, Shl | Shr | Sar) && y >= u64::from(bits) {
                            continue;
                        }
                        let wanted = match op {
                            MulHigh if bits < 64 => Some((x * y) >> bits),
                            MulHighS if bits < 64 => {
                                let signed = |value| semantics::sign_extend(value, bits);
                                Some(((signed(x) * signed(y)) as u64 >> bits) & mask(bits))
                            }
                            _ => scalar(op, x, y, bits).map(|value| value & mask(bits)),
                        };
                        let built = Expr::op(op, width, lhs.clone(), rhs.clone());
                        assert_eq!(
                            evaluate(&built, &given),
                            wanted,
                            "{op:?} {width} {lhs:?} {rhs:?} {a:x} {b:x}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn a_comparison_is_made_at_the_width_it_is_given() {
    for code in 0..14 {
        let cond = Cond::from_code(code).unwrap();
        for width in [8u8, 16, 32, 64] {
            for (a, b) in VALUES
                .iter()
                .flat_map(|a| VALUES.iter().map(move |b| (*a, *b)))
            {
                let given = |register| Some([a, b][register as usize]);
                for lhs in operands(0, a) {
                    for rhs in operands(1, b) {
                        let value = |expr: &Expr| evaluate(expr, &given).unwrap();
                        let wanted = holds(cond, value(&lhs), value(&rhs), u32::from(width));
                        let built = Expr::holds(cond, width, lhs.clone(), rhs);
                        assert_eq!(value(&built), u64::from(wanted), "{cond:?} {width}");
                    }
                }
            }
        }
    }
}

#[test]
fn expressions_are_equal_by_value_and_told_apart_by_origin() {
    let hash = |expr: &Expr| {
        use std::hash::BuildHasher;
        rustc_hash::FxBuildHasher.hash_one(expr)
    };
    let sum = |at| Expr::bin(BinOp::Add, Expr::reg(0, 64), at);
    let (address, number) = (sum(Expr::address(0x1000)), sum(Expr::number(0x1000)));
    assert_eq!(address, number);
    assert_eq!(hash(&address), hash(&number));
    assert!(address.same_origins(&address.clone()));
    assert!(!address.same_origins(&number));
    let mut joined = address.clone();
    assert!(!joined.join_origins(&address));
    assert!(joined.join_origins(&number));
    assert!(joined.same_origins(&sum(Expr::literal(0x1000, Origin::Unknown))));
    assert_ne!(number, sum(Expr::number(0x1001)));
    assert_ne!(
        number,
        Expr::bin(BinOp::Sub, Expr::reg(0, 64), Expr::number(0x1000))
    );
}

#[test]
fn a_part_of_an_address_is_no_constant() {
    let at = |op, by| Expr::bin(op, Expr::address(0x12344), Expr::number(by));
    for part in [
        at(BinOp::Shr, 12),
        at(BinOp::Shl, 5),
        at(BinOp::Shl, 16),
        at(BinOp::Shl, 48),
        at(BinOp::And, 0xff),
        at(BinOp::And, !0xff),
        at(BinOp::Mul, 3),
        at(BinOp::Xor, 1),
        at(BinOp::Or, 4),
        Expr::address(0x12344).low(8),
        Expr::address(0x12344).low(16),
        Expr::bin(BinOp::Sub, Expr::number(8), Expr::address(0x12344)),
    ] {
        assert!(!matches!(part, Expr::Const(..)), "{part:?}");
    }
    for (whole, value) in [
        (at(BinOp::Add, 4), 0x12348),
        (at(BinOp::Sub, 4), 0x12340),
        (at(BinOp::Or, 3), 0x12347),
        (at(BinOp::And, !0xfff), 0x12000),
        (at(BinOp::And, 0xffff_f000), 0x12000),
        (Expr::address(0x12344).low(32), 0x12344),
    ] {
        assert!(whole.is_address(), "{whole:?}");
        assert_eq!(whole, Expr::number(value));
    }
}

#[test]
fn the_first_part_of_an_address_makes_room_for_the_next() {
    let part = || Expr::literal(0x12, Origin::Part);
    let up = Expr::bin(BinOp::Shl, part(), Expr::number(16));
    assert!(up.is_address());
    assert_eq!(up, Expr::number(0x12_0000));
    assert!(
        Expr::bin(BinOp::Shl, part(), Expr::number(5))
            .known_bits()
            .is_none()
    );
    assert!(!matches!(
        Expr::bin(BinOp::Shl, part(), Expr::number(5)),
        Expr::Const(..)
    ));
    // As ARM code does, which sets the low half first.
    let low = || Expr::literal(0x2344, Origin::Part).low(16);
    assert_eq!(low(), Expr::number(0x2344));
    let whole = Expr::bin(BinOp::Or, low(), Expr::number(0x1_0000));
    assert!(whole.same_origins(&Expr::address(0x1_2344)));
}

#[test]
fn a_value_that_an_operation_replaces_is_not_read() {
    let register = || Expr::reg(2, 64);
    for (width, ones) in [(32, 0xffff_ffff), (64, u64::MAX)] {
        let set = Expr::op(BinOp::Or, width, register(), Expr::number(u64::MAX));
        assert_eq!(set, Expr::number(ones));
    }
    let part = Expr::op(BinOp::Or, 64, register(), Expr::number(0xffff_ffff));
    assert!(matches!(part, Expr::Bin { .. }));
    let cleared = Expr::op(BinOp::And, 32, register(), Expr::number(0));
    assert_eq!(cleared, Expr::number(0));
    // A load may fault, and is not left out.
    let loaded = Expr::op(
        BinOp::Or,
        64,
        Expr::load(register(), 8),
        Expr::number(u64::MAX),
    );
    assert!(matches!(loaded, Expr::Bin { .. }));
}
