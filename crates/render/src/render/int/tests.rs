use rustc_hash::FxHashMap;

use super::*;
use vlk_ir::ir::{BinOp, FunctionIr, Stmt};

/// The bound on the bits of a shifted 8-bit value contains every evaluated result, and is
/// exact for the counts that wrap at 64 or move it out entirely.
#[test]
fn shift_width_bounds_cover_evaluated_results() {
    let exact = FxHashMap::from_iter([
        ((BinOp::Shl, 63), 64),
        ((BinOp::Shr, 63), 0),
        ((BinOp::Shl, 64), 8),
        ((BinOp::Shr, 64), 8),
        ((BinOp::Shl, 65), 9),
        ((BinOp::Shr, 65), 7),
        ((BinOp::Shl, 128), 8),
        ((BinOp::Shr, 128), 8),
    ]);
    for width in [8, 16, 32, 64] {
        let known = FxHashMap::from_iter([(7, width)]);
        let source_mask = vlk_ir::ir::semantics::mask(width);
        for amount in [0, 1, 31, 32, 40, 63, 64, 65, 127, 128, u64::MAX] {
            for op in [BinOp::Shl, BinOp::Shr] {
                let expr = Expr::bin(op, Expr::reg(7, 64), Expr::number(amount));
                let bound = value_width_in(&expr, &known);
                if width == 8
                    && let Some(&expected) = exact.get(&(op, amount))
                {
                    assert_eq!(bound, expected, "{op:?} {amount}");
                }
                for value in [0, 1, 1u64 << (width - 1), source_mask] {
                    let result = vlk_ir::ir::semantics::evaluate(&expr, &|index| {
                        (index == 7).then_some(value)
                    })
                    .expect("a register expression");
                    assert!(
                        64 - result.leading_zeros() <= bound,
                        "{width}-bit {value:x} {op:?} {amount}: {result:x} exceeds {bound} bits"
                    );
                }
            }
        }
    }
}

#[test]
fn a_cast_is_parenthesized_before_a_postfix_operator() {
    let cast = Printed::pointer("(uint32_t *)p".to_owned(), 12, None);
    assert_eq!(cast.within(12, false).text, "(uint32_t *)p");
    assert_eq!(cast.within(13, false).text, "((uint32_t *)p)");
}

#[test]
fn address_conversion_only_changes_pointer_values() {
    let pointer = Printed::pointer("p + 0x1".to_owned(), 10, None).address_integer();
    assert_eq!(pointer.kind, ValueKind::Integer);
    assert_eq!(pointer.text, "(uintptr_t)(p + 0x1)");
    assert_eq!(pointer.ty, Int::U64);
    assert_eq!(pointer.exact, ALL);
    let object = Printed::pointer("(&object)".to_owned(), 13, None).address_integer();
    assert_eq!(object.text, "(uintptr_t)&object");
    let opaque = Printed::opaque("sqrt(x)".to_owned(), 13).address_integer();
    assert_eq!(opaque.kind, ValueKind::Opaque);
    assert_eq!(opaque.text, "sqrt(x)");
}

#[test]
fn destination_conversion_omits_only_outer_integer_casts() {
    let value = printed(Int::U64, ALL);
    assert_eq!(value.clone().cast(32, false, 32).assigned(32).text, "x");
    assert_eq!(
        value.clone().cast(32, false, 32).assigned(64).text,
        "(uint32_t)x"
    );
    assert_eq!(
        value.clone().cast(32, true, 32).cast(16, false, 16).text,
        "(uint16_t)x"
    );
    assert_eq!(value.cast(64, true, 64).cast(64, false, ALL).text, "x");
    assert_eq!(
        Printed::pointer("p".into(), 13, None)
            .cast(64, false, ALL)
            .assigned(64)
            .text,
        "(uint64_t)p"
    );
}

#[test]
fn a_cast_of_an_unfollowed_value_is_left_only_to_destinations() {
    let call = Printed::opaque("f()".into(), 13).cast(64, true, ALL);
    assert_eq!(call.text, "(int64_t)f()");
    assert_eq!(call.clone().assigned(64).text, "f()");
    assert_eq!(call.clone().assigned(32).text, "f()");
    // The call's own type is not followed, so a reader of another type casts it.
    assert_eq!(call.clone().cast(64, false, ALL).text, "(uint64_t)f()");
    assert_eq!(call.cast(32, true, 32).text, "(int32_t)f()");
}

fn printed(ty: Int, exact: u32) -> Printed {
    Printed::new("x".to_owned(), ty, exact, 13)
}

const TYPES: [Int; 4] = [
    Int::INT,
    Int::U32,
    Int {
        bits: 64,
        signed: true,
    },
    Int::U64,
];

/// The low bits in which a C value, an exact integer, equals the IR's 64-bit value.
fn agreement(c: i128, ir: u64) -> u32 {
    (c ^ i128::from(ir)).trailing_zeros()
}

/// C's conversion of a value to an integer type: modulo its width, as C11 6.3.1.3
/// gives for unsigned types and the compilers define for signed ones.
fn convert(c: i128, to: Int) -> i128 {
    match (to.bits, to.signed) {
        (32, true) => i128::from(c as i32),
        (32, false) => i128::from(c as u32),
        (64, true) => i128::from(c as i64),
        _ => i128::from(c as u64),
    }
}

/// C values of `ty` near `ir`: the value itself where it fits, its low bits, and each
/// one-bit change of them.
fn values_near(ir: u64, ty: Int) -> impl Iterator<Item = i128> {
    std::iter::once(i128::from(ir))
        .chain((0..64).map(move |bit| i128::from(ir ^ 1 << bit)))
        .map(move |value| convert(value, ty))
        .chain(std::iter::once(i128::from(ir)).filter(move |&value| convert(value, ty) == value))
}

const IR_VALUES: [u64; 14] = [
    0,
    1,
    0x7f,
    0x80,
    0xffff,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    0x1_0000_0000,
    0x1_8000_0000,
    0xffff_ffff_8000_0000,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    u64::MAX,
];

#[test]
fn converted_values_keep_the_bits_c_keeps() {
    for from in TYPES {
        for ir in IR_VALUES {
            for c in values_near(ir, from) {
                let exact = agreement(c, ir);
                for claimed in (0..=exact.min(65)).chain([exact]) {
                    let value = printed(from, claimed);
                    for to in TYPES {
                        let kept = agreement(convert(c, to), ir);
                        assert!(
                            converted(&value, to) <= kept,
                            "{from:?} {c:#x} agreeing with {ir:#x} in {claimed} bits keeps {kept} as {to:?}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn sums_and_products_c_wraps_keep_the_bits_of_their_operands() {
    for ty in TYPES {
        let operands: Vec<(i128, u64)> = IR_VALUES
            .into_iter()
            .flat_map(|ir| values_near(ir, ty).map(move |c| (c, ir)))
            .collect();
        for &(a, x) in &operands {
            for &(b, y) in &operands {
                let exact = agreement(a, x).min(agreement(b, y));
                for (c, ir) in [
                    (a + b, x.wrapping_add(y)),
                    (a.wrapping_mul(b), x.wrapping_mul(y)),
                ] {
                    let kept = agreement(convert(c, ty), ir);
                    assert!(
                        wrapped(exact, ty) <= kept,
                        "{ty:?} {a:#x} {b:#x} for {x:#x} {y:#x}: {kept} bits"
                    );
                }
            }
        }
    }
}

#[test]
fn converted_and_wrapped_values_claim_every_bit_c_keeps() {
    for (from, exact, to, kept) in [
        (Int::INT, 64, Int::U64, ALL),
        (Int::INT, 32, Int::U64, 32),
        (Int::INT, ALL, Int::U32, ALL),
        (Int::U32, ALL, Int::INT, 32),
        (Int::U32, ALL, Int::U64, ALL),
        (TYPES[2], ALL, Int::U32, 32),
    ] {
        assert_eq!(
            converted(&printed(from, exact), to),
            kept,
            "{from:?} {exact} {to:?}"
        );
    }
    assert_eq!(wrapped(ALL, Int::U32), 32);
    assert_eq!(wrapped(64, Int::U64), ALL);
    assert_eq!(wrapped(ALL, TYPES[2]), 64);
}

/// C11 6.4.4.1: a hexadecimal constant has the first of `int`, `unsigned int`, `long`
/// and `unsigned long` that represents it, `long` being 64 bits wide.
#[test]
fn literals_take_the_first_type_that_holds_them() {
    for value in IR_VALUES {
        let ty = Int::literal(value);
        let fits = |ty: Int| convert(i128::from(value), ty) == i128::from(value);
        assert!(fits(ty), "{value:#x} as {ty:?}");
        let position = TYPES.iter().position(|&each| each == ty).unwrap();
        assert!(
            !TYPES[..position].iter().any(|&each| fits(each)),
            "{value:#x} as {ty:?}"
        );
    }
}

/// C11 6.3.1.8: of two types of one rank the unsigned one, of two ranks the wider,
/// whose signed form holds every value of a 32-bit type.
#[test]
fn the_common_type_holds_the_values_of_both_or_wraps_as_c_does() {
    for a in TYPES {
        for b in TYPES {
            let common = a.common(b);
            assert_eq!(common, b.common(a));
            assert_eq!(common.bits, a.bits.max(b.bits), "{a:?} {b:?}");
            let unsigned =
                (a.bits == common.bits && !a.signed) || (b.bits == common.bits && !b.signed);
            assert_eq!(common.signed, !unsigned, "{a:?} {b:?}");
        }
    }
}

#[test]
fn a_variable_fits_in_the_bits_its_values_range_over() {
    use vlk_ir::ir::{RegRef, VARIABLE_BASE};
    // v1 = load16(a0) / 0x100 is at most 0xff, which the bits of a
    // division alone would put at 16 bits.
    let ir = FunctionIr::single_block(
        vlk_base::target::Isa::X86_64,
        vec![Stmt::assign(
            RegRef {
                index: VARIABLE_BASE,
                width: 64,
            },
            Expr::bin(
                BinOp::DivU,
                Expr::Load {
                    addr: Box::new(Expr::reg(7, 64)),
                    width: 2,
                    signed: false,
                },
                Expr::number(0x100),
            ),
        )],
    );
    assert_eq!(
        vlk_analysis::analysis::value_width::value_bits(&ir).get(&VARIABLE_BASE),
        Some(&8)
    );
}

#[test]
fn a_pointer_converted_twice_is_converted_from_the_start() {
    let word = || Printed::pointer("p".into(), 13, Some(CType::int(4, false)));
    let address = word().address_integer();
    assert_eq!(address.text, "(uintptr_t)p");
    assert_eq!(address.clone().pointing(&CType::U64).text, "(uint64_t *)p");
    assert_eq!(address.pointing(&CType::int(4, false)).text, "p");
    let bytes = word().pointing(&CType::int(1, false));
    assert_eq!(bytes.text, "(uint8_t *)p");
    assert_eq!(bytes.clone().address_integer().text, "(uintptr_t)p");
    assert_eq!(bytes.cast(64, true, ALL).text, "(int64_t)p");
    // A number that is cut before it is an address stays cut.
    let cut = word().address_integer().cast(32, false, ALL);
    assert_eq!(
        cut.address_sized().pointing(&CType::U64).text,
        "(uint64_t *)(uintptr_t)(uint32_t)(uintptr_t)p"
    );
}
