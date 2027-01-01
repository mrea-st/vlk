use rustc_hash::FxHashMap;

use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Operation, Stmt};
use vlk_types::types::{CType, Param, Precision};

fn function(stmts: Vec<Stmt>, params: &[CType]) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.params = params
        .iter()
        .zip([7, 6, 2])
        .enumerate()
        .map(|(position, (ty, index))| Param::new(index, format!("a{position}"), ty.clone()))
        .collect();
    ir.declaration.ret_type = CType::U64;
    ir
}

fn rendered(stmts: Vec<Stmt>, params: &[CType]) -> String {
    crate::render::render(
        &function(stmts, params),
        &[],
        &crate::render::Symbols::default(),
        &[],
    )
}

fn global_returned(value: Expr, ty: CType, params: &[CType]) -> String {
    let mut ir = function(vec![Stmt::ret(value)], params);
    ir.declaration.ret_type = ty;
    let symbols = crate::render::Symbols {
        data: FxHashMap::from_iter([(0x1000, "counter".to_owned())]),
        ..Default::default()
    };
    crate::render::render(&ir, &[], &symbols, &[(0x1000, 0x100)])
}

fn returned(value: Expr, params: &[CType]) -> String {
    rendered(vec![Stmt::ret(value)], params)
}

fn pointer() -> CType {
    CType::pointer_to(CType::U32)
}

fn choice(then: Expr, els: Expr) -> Expr {
    Expr::choice(Cond::Ne, Expr::reg(6, 64), Expr::number(0), then, els)
}

/// Choices of 1 and 0 print as the test they make, masked or not; a test inside
/// arithmetic or a bitwise operation keeps its parentheses; a test of such a truth value
/// against 0 is the test itself on either side; and 0 on the left keeps its direction.
#[test]
fn truth_values_print_as_the_tests_they_are() {
    let select = |cond, lhs, rhs, then, els| {
        Expr::choice(cond, lhs, rhs, Expr::number(then), Expr::number(els))
    };
    let mut rows = Vec::new();
    for (then, els, returned, scaled) in [
        (1, 0, &["return a0 == 0;"], &["return (a0 == 0) * 2;"]),
        (0, 1, &["return a0 != 0;"], &["return (a0 != 0) * 2;"]),
    ] {
        let choice = select(Cond::Eq, Expr::reg(7, 32), Expr::number(0), then, els);
        let unchosen: &[&str] = &[" ? "];
        for (name, value, present, absent) in [
            ("a choice of 1 and 0", choice.clone(), returned, unchosen),
            (
                "a masked choice of 1 and 0",
                Expr::bin(BinOp::And, choice.clone(), Expr::number(0xffff_ffff)),
                returned,
                unchosen,
            ),
            (
                "a scaled choice of 1 and 0",
                Expr::bin(BinOp::Mul, choice, Expr::number(2)),
                scaled,
                &[],
            ),
        ] {
            rows.push(Spelled {
                name,
                value,
                params: vec![CType::I32],
                ret: CType::U64,
                present,
                absent,
            });
        }
    }
    for (op, present) in [
        (BinOp::And, &["return (a1 != 0) & a0;"]),
        (BinOp::Or, &["return (a1 != 0) | a0;"]),
        (BinOp::Xor, &["return (a1 != 0) ^ a0;"]),
    ] {
        rows.push(Spelled {
            name: "a test in a bitwise operation",
            value: Expr::bin(
                op,
                choice(Expr::number(1), Expr::number(0)),
                Expr::reg(7, 64),
            ),
            params: vec![CType::U64, CType::U64],
            ret: CType::U64,
            present,
            absent: &[],
        });
    }
    let boolean = choice(Expr::number(1), Expr::number(0));
    for (cond, present) in [
        (Cond::Ne, &["return a1 != 0;"]),
        (Cond::Eq, &["return a1 == 0;"]),
    ] {
        for (lhs, rhs) in [
            (boolean.clone(), Expr::number(0)),
            (Expr::number(0), boolean.clone()),
        ] {
            rows.push(Spelled {
                name: "a truth value tested against 0",
                value: select(cond, lhs, rhs, 1, 0),
                params: vec![CType::U64, CType::U64],
                ret: CType::U64,
                present,
                absent: &[],
            });
        }
    }
    rows.push(Spelled {
        name: "0 on the left of a relational test",
        value: select(Cond::Lt, Expr::number(0), Expr::reg(7, 64), 1, 0),
        params: vec![CType::I64],
        ret: CType::U64,
        present: &["return 0 < a0;"],
        absent: &[],
    });
    assert_spelled(rows);
}

#[test]
fn operands_only_group_when_precedence_or_readability_needs_it() {
    let product = Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::reg(6, 64));
    let sum = Expr::bin(BinOp::Add, product, Expr::reg(2, 64));
    let text = returned(sum, &[CType::U64, CType::U64, CType::U64]);
    assert!(text.contains("return a0 * a1 + a2;"), "{text}");
    let sum = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1));
    let text = returned(Expr::bin(BinOp::Shr, sum, Expr::number(3)), &[CType::U64]);
    assert!(text.contains("return (a0 + 0x1) >> 3;"), "{text}");
    let text = returned(
        Expr::SignExtend {
            value: Box::new(Expr::reg(7, 64)),
            width: 1,
        },
        &[CType::U64],
    );
    assert!(text.contains("return (int8_t)a0;"), "{text}");
}

#[test]
fn shift_update_uses_a_decimal_count() {
    let slot = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number((-8i64) as u64));
    let load = Expr::load(slot.clone(), 8);
    let text = rendered(
        vec![
            Stmt::store(slot.clone(), Expr::reg(7, 64), 8),
            Stmt::store(
                slot,
                Expr::inferred(BinOp::Sar, load.clone(), Expr::number(3)),
                8,
            ),
            Stmt::ret(load),
        ],
        &[CType::U64],
    );
    assert!(text.contains("return result >> 3;"), "{text}");
}

#[test]
fn an_address_choice_still_recovers_the_named_address() {
    let text = global_returned(
        choice(Expr::address(0x1000), Expr::number(0)),
        CType::U64,
        &[CType::U64, CType::U64],
    );
    assert!(text.contains("extern uint8_t counter;"), "{text}");
    assert!(
        text.contains("return (a1 != 0 ? (uintptr_t)&counter : 0);"),
        "{text}"
    );
}

#[test]
fn signed_global_reads_cast_the_unsigned_storage_at_the_access_width() {
    for (width, ty) in [
        (1, "int8_t"),
        (2, "int16_t"),
        (4, "int32_t"),
        (8, "int64_t"),
    ] {
        for addr in [
            Expr::address(0x1000),
            Expr::bin(
                BinOp::Add,
                Expr::address(0x1000),
                Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::number(u64::from(width))),
            ),
        ] {
            let value = Expr::Load {
                addr: Box::new(addr),
                width,
                signed: true,
            };
            let text = global_returned(value, CType::U64, &[CType::U64]);
            assert_eq!(text.contains(&format!("({ty})")), width < 8, "{text}");
            assert!(
                text.contains(&format!("extern uint{}_t counter", width * 8)),
                "{text}"
            );
            assert!(!text.contains(&format!("({ty})(uint64_t)")), "{text}");
        }
    }
}

#[test]
fn covering_masks_keep_matching_float_results_in_float_consumers() {
    for (precision, ty, mask) in [
        (Precision::Single, "float", 0xffff_ffff),
        (Precision::Single, "float", 0xffff_ffff_ffff_ffff),
        (Precision::Double, "double", 0xffff_ffff_ffff_ffff),
    ] {
        let value = Expr::bin(
            BinOp::And,
            Expr::apply(
                Operation::FloatAdd(precision),
                vec![Expr::reg(7, 64), Expr::reg(6, 64)],
            ),
            Expr::number(mask),
        );
        let text = global_returned(
            value,
            CType::Named(ty.to_owned()),
            &[CType::Named(ty.to_owned()), CType::Named(ty.to_owned())],
        );
        assert!(text.contains("return a0 + a1;"), "{text}");
    }
}

#[test]
fn nested_masked_float_results_keep_precedence_and_fused_operations() {
    let float = CType::Named("float".to_owned());
    let params = [float.clone(), float.clone(), float.clone()];
    let masked = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    let source = Expr::apply(
        Operation::FloatSub(Precision::Single),
        vec![Expr::reg(6, 64), Expr::reg(7, 64)],
    );
    let product = Expr::apply(
        Operation::FloatMul(Precision::Single),
        vec![source, Expr::reg(2, 64)],
    );
    let lerp = Expr::apply(
        Operation::FloatAdd(Precision::Single),
        vec![Expr::reg(7, 64), masked(product)],
    );
    let text = global_returned(lerp, float.clone(), &params);
    assert!(text.contains("return a0 + (a1 - a0) * a2;"), "{text}");

    let sum = Expr::apply(
        Operation::FloatAdd(Precision::Single),
        vec![Expr::reg(6, 64), Expr::reg(2, 64)],
    );
    let difference = Expr::apply(
        Operation::FloatSub(Precision::Single),
        vec![Expr::reg(7, 64), masked(sum)],
    );
    let text = global_returned(difference, float.clone(), &params);
    assert!(text.contains("return a0 - (a1 + a2);"), "{text}");

    let fused = Expr::apply(
        Operation::FloatMulAdd(Precision::Single),
        vec![Expr::reg(7, 64), Expr::reg(6, 64), Expr::reg(2, 64)],
    );
    let negated = Expr::apply(
        Operation::FloatNegate(Precision::Single),
        vec![masked(fused)],
    );
    let text = global_returned(negated, float, &params);
    assert!(text.contains("return -fmaf(a0, a1, a2);"), "{text}");
}

#[test]
fn a_float_made_quiet_prints_as_the_float() {
    let double = CType::Named("double".to_owned());
    let params = [double.clone(), double.clone(), double.clone()];
    let of = |op, args| Expr::apply(op, args);
    let quiet = |value| of(Operation::FloatQuiet(Precision::Double), vec![value]);
    let sum = of(
        Operation::FloatAdd(Precision::Double),
        vec![Expr::reg(7, 64), quiet(Expr::reg(6, 64))],
    );
    let product = of(
        Operation::FloatMul(Precision::Double),
        vec![quiet(sum), Expr::reg(2, 64)],
    );
    let text = global_returned(quiet(product), double, &params);
    assert!(text.contains("return (a0 + a1) * a2;"), "{text}");
}

#[test]
fn a_float_widened_and_rounded_to_another_precision_prints_as_its_conversion() {
    let (single, double) = (
        CType::Named("float".to_owned()),
        CType::Named("double".to_owned()),
    );
    let through = |from, to, value: Expr| {
        Expr::apply(
            Operation::RoundExtended(to),
            vec![
                Expr::apply(
                    Operation::ExtendSignificand { from, quiet: true },
                    vec![value.clone()],
                ),
                Expr::apply(Operation::ExtendTop(from), vec![value]),
            ],
        )
    };
    let narrowed = through(Precision::Double, Precision::Single, Expr::reg(7, 64));
    let text = global_returned(narrowed.clone(), single, std::slice::from_ref(&double));
    assert!(text.contains("return a0;"), "{text}");
    let sum = Expr::apply(
        Operation::FloatAdd(Precision::Single),
        vec![narrowed.clone(), narrowed],
    );
    let text = global_returned(sum, CType::Named("float".to_owned()), &[double]);
    assert!(text.contains("return (float)a0 + (float)a0;"), "{text}");
}

#[test]
fn a_float_mask_view_rejects_changed_bits_and_precision() {
    let float = |precision| {
        Expr::apply(
            Operation::FloatAdd(precision),
            vec![Expr::reg(7, 64), Expr::reg(6, 64)],
        )
    };
    for (source, consumer, mask) in [
        (Precision::Single, Precision::Single, 0x7fff_ffff),
        (Precision::Single, Precision::Single, 0xffff_fffe),
        (Precision::Double, Precision::Single, 0xffff_ffff),
        (Precision::Double, Precision::Single, u64::MAX),
        (Precision::Single, Precision::Double, u64::MAX),
        (Precision::Double, Precision::Double, 0xffff_ffff),
    ] {
        let value = Expr::bin(BinOp::And, float(source), Expr::number(mask));
        assert!(super::unmasked_float(&value, consumer).is_none());
    }
    let variable_mask = Expr::bin(BinOp::And, float(Precision::Single), Expr::reg(2, 64));
    assert!(super::unmasked_float(&variable_mask, Precision::Single).is_none());
    let integer = Expr::bin(
        BinOp::And,
        Expr::apply(
            Operation::FloatToInt {
                signed: false,
                bits: 32,
                from: Precision::Single,
                rounding: vlk_ir::ir::Rounding::TowardZero,
                invalid: vlk_ir::ir::Unrepresentable::constant(vlk_ir::ir::Limit::Least),
            },
            vec![Expr::reg(7, 64)],
        ),
        Expr::number(0xffff_ffff),
    );
    assert!(super::unmasked_float(&integer, Precision::Single).is_none());
}

#[test]
fn float_global_reads_use_float_views_for_scalar_and_indexed_addresses() {
    for (precision, ty, one) in [
        (Precision::Single, "float", u64::from(1.0f32.to_bits())),
        (Precision::Double, "double", 1.0f64.to_bits()),
    ] {
        let width = precision.bits() / 8;
        let scaled =
            |index, factor| Expr::bin(BinOp::Mul, Expr::reg(index, 64), Expr::number(factor));
        for addr in [
            Expr::address(0x1000),
            Expr::bin(
                BinOp::Add,
                Expr::address(0x1000),
                scaled(7, u64::from(width)),
            ),
            Expr::bin(
                BinOp::Add,
                Expr::bin(
                    BinOp::Add,
                    Expr::address(0x1000),
                    scaled(7, u64::from(width)),
                ),
                scaled(6, u64::from(width) * 2),
            ),
        ] {
            let value = Expr::Apply {
                op: Operation::FloatAdd(precision),
                args: Box::new([Expr::load(addr, width), Expr::number(one)]),
            };
            let text = global_returned(
                value,
                CType::Named(ty.to_owned()),
                &[CType::U64, CType::U64],
            );
            assert!(text.contains(&format!("extern {ty} counter")), "{text}");
            assert!(
                !text.contains(&format!("extern uint{}_t counter", width * 8)),
                "{text}"
            );
            assert!(
                text.contains("counter[") || text.contains("counter +"),
                "{text}"
            );
        }
    }
}

#[test]
fn named_data_address_values_keep_the_address_and_arithmetic_immediates_stay_numeric() {
    let address = global_returned(Expr::address(0x1000), CType::U64, &[]);
    assert!(address.contains("extern uint8_t counter;"), "{address}");
    assert!(address.contains("return (uintptr_t)&counter;"), "{address}");
    assert!(!address.contains("void counter(void);"), "{address}");

    let index = Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::number(4));
    let before = global_returned(
        Expr::load(Expr::bin(BinOp::Add, Expr::address(0xffc), index), 4),
        CType::U32,
        &[CType::U64],
    );
    assert!(before.contains("(uintptr_t)&counter - 0x4"), "{before}");

    let arithmetic = global_returned(
        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(0x1000)),
        CType::U64,
        &[CType::U64],
    );
    assert!(arithmetic.contains("return a0 + 0x1000;"), "{arithmetic}");
    assert!(!arithmetic.contains("counter"), "{arithmetic}");
}

#[test]
fn global_indices_take_pointer_values_as_integer_addresses() {
    let scaled = |index, factor| Expr::bin(BinOp::Mul, Expr::reg(index, 64), Expr::number(factor));
    for (addr, width, expected) in [
        (
            Expr::bin(BinOp::Add, Expr::address(0x1000), Expr::reg(7, 64)),
            1,
            "counter[(uintptr_t)a0]",
        ),
        (
            Expr::bin(BinOp::Add, Expr::address(0x1000), scaled(7, 4)),
            4,
            "counter[(uintptr_t)a0]",
        ),
        (
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, Expr::address(0x1000), scaled(7, 4)),
                scaled(6, 8),
            ),
            4,
            "counter[(uintptr_t)a0 + (uintptr_t)a1 * 2]",
        ),
    ] {
        let value = Expr::load(addr, width);
        let text = global_returned(value, CType::U64, &[pointer(), pointer()]);
        assert!(text.contains(expected), "{expected:?} in {text}");
    }
}

#[test]
fn flat_global_indices_keep_wide_products_and_sums_of_narrow_parameters() {
    let scaled = |index, factor| Expr::bin(BinOp::Mul, Expr::reg(index, 32), Expr::number(factor));
    for addr in [
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::address(0x1000), scaled(7, 8)),
            scaled(6, 4),
        ),
        Expr::bin(
            BinOp::Add,
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, Expr::address(0x1000), scaled(7, 4)),
                scaled(6, 4),
            ),
            scaled(2, 4),
        ),
    ] {
        let value = Expr::load(addr, 4);
        let text = global_returned(value, CType::U64, &[CType::U32, CType::U32, CType::U32]);
        assert!(text.contains("counter["), "{text}");
        assert!(text.contains("(uint64_t)a0"), "{text}");
    }
}

/// A data address beside a value typed as a pointer to no structure stays the
/// table it names: the value may be an index, typed as a pointer only for
/// this very access.
#[test]
fn a_data_address_beside_a_scalar_pointer_stays_a_table() {
    let load = |addr: Expr, width: u8| Expr::load(addr, width);
    let byte = load(
        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::address(0x1000)),
        1,
    );
    let text = global_returned(
        byte,
        CType::int(1, false),
        &[CType::pointer_to(CType::int(1, false))],
    );
    assert!(text.contains("counter"), "{text}");
    let row = Expr::bin(
        BinOp::Mul,
        Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::number(3)),
        Expr::number(8),
    );
    let word = load(
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::reg(6, 64), row),
            Expr::address(0x1000),
        ),
        8,
    );
    let text = global_returned(
        word,
        CType::U64,
        &[CType::U64, CType::pointer_to(CType::U64)],
    );
    assert!(text.contains("counter"), "{text}");
}

#[test]
fn address_sums_and_differences_compute_on_unsigned_machine_addresses() {
    for (op, lhs, rhs, expected) in [
        (
            BinOp::Add,
            Expr::reg(7, 64),
            Expr::reg(6, 64),
            "return (uintptr_t)a0 + (uintptr_t)a1;",
        ),
        (
            BinOp::Sub,
            Expr::reg(7, 64),
            Expr::reg(6, 64),
            "return (uintptr_t)a0 - (uintptr_t)a1;",
        ),
        (
            BinOp::Sub,
            Expr::address(0x1000),
            Expr::reg(7, 64),
            "return 0x1000 - (uintptr_t)a0;",
        ),
    ] {
        let text = returned(Expr::bin(op, lhs, rhs), &[pointer(), pointer()]);
        assert!(text.contains(expected), "{expected:?} in {text}");
    }
}

#[test]
fn offsets_preserve_pointer_arithmetic_in_bytes() {
    for (op, lhs, rhs, expected) in [
        (
            BinOp::Add,
            Expr::reg(7, 64),
            Expr::number(4),
            "return (uintptr_t)(a0 + 0x1);",
        ),
        (
            BinOp::Sub,
            Expr::reg(7, 64),
            Expr::number(4),
            "return (uintptr_t)(a0 - 0x1);",
        ),
        (
            BinOp::Add,
            Expr::number(4),
            Expr::reg(7, 64),
            "return (uintptr_t)(a0 + 0x1);",
        ),
        (
            BinOp::Add,
            Expr::reg(7, 64),
            Expr::number(1),
            "return (uintptr_t)((uint8_t *)a0 + 0x1);",
        ),
        (
            BinOp::Add,
            Expr::reg(7, 64),
            Expr::number(u64::MAX),
            "return (uintptr_t)((uint8_t *)a0 - 0x1);",
        ),
    ] {
        let text = returned(Expr::bin(op, lhs, rhs), &[pointer()]);
        assert!(text.contains(expected), "{expected:?} in {text}");
    }
    // The distance to another address is in bytes too, past whole elements.
    let moved = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(4));
    let text = returned(
        Expr::bin(BinOp::Sub, moved, Expr::reg(6, 64)),
        &[pointer(), CType::U64],
    );
    assert!(
        text.contains("return (uintptr_t)(a0 + 0x1) - a1;"),
        "{text}"
    );
}

#[test]
fn a_pointer_selected_with_a_nonzero_integer_has_integer_arms() {
    for (value, expected) in [
        (
            choice(Expr::reg(7, 64), Expr::number(1)),
            "return (a1 != 0 ? (uintptr_t)a0 : 1);",
        ),
        (
            choice(Expr::number(1), Expr::reg(7, 64)),
            "return (a1 != 0 ? 1 : (uintptr_t)a0);",
        ),
        (
            choice(Expr::reg(7, 64), Expr::number(0)),
            "return (uintptr_t)(a1 != 0 ? a0 : 0);",
        ),
    ] {
        let text = returned(value, &[pointer(), CType::U64]);
        assert!(text.contains(expected), "{expected:?} in {text}");
    }
}

#[test]
fn integer_operations_read_pointers_as_addresses() {
    for (value, expected) in [
        (
            Expr::bin(BinOp::Sub, Expr::number(0), Expr::reg(7, 64)),
            "return -(uintptr_t)a0;",
        ),
        (
            Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::number(7)),
            "return (uintptr_t)a0 & 0x7;",
        ),
        (
            Expr::bin(BinOp::Shl, Expr::number(1), Expr::reg(7, 64)),
            "<< ((uintptr_t)a0 & 0x3f);",
        ),
        (
            Expr::Apply {
                op: Operation::PopCount(64),
                args: Box::new([Expr::reg(7, 64)]),
            },
            "__builtin_popcountll((uintptr_t)a0)",
        ),
        (
            Expr::Apply {
                op: Operation::IntToFloat {
                    signed: false,
                    bits: 64,
                    to: Precision::Double,
                },
                args: Box::new([Expr::reg(7, 64)]),
            },
            "(double)(uintptr_t)a0",
        ),
    ] {
        let text = returned(value, &[pointer()]);
        assert!(text.contains(expected), "{expected:?} in {text}");
    }
}

#[test]
fn a_narrow_pointer_register_read_stays_integer_during_arithmetic() {
    let text = returned(
        Expr::bin(BinOp::Add, Expr::reg(7, 32), Expr::number(1)),
        &[pointer()],
    );
    assert!(text.contains("(uint32_t)(uintptr_t)a0"), "{text}");
    assert!(!text.contains("(uint8_t *)a0"), "{text}");
}

#[test]
fn a_whole_pointer_local_load_is_an_address_but_a_partial_load_is_integer() {
    let slot = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number((-8i64) as u64));
    let loaded = |width| Expr::load(slot.clone(), width);
    let setup = || {
        vec![
            Stmt::store(slot.clone(), Expr::reg(7, 64), 8),
            Stmt::store(
                slot.clone(),
                Expr::bin(BinOp::Add, loaded(8), Expr::number(4)),
                8,
            ),
            Stmt::store(loaded(8), Expr::number(1), 1),
        ]
    };
    let mut stmts = setup();
    stmts.push(Stmt::ret(Expr::bin(BinOp::And, loaded(8), Expr::number(7))));
    let text = rendered(stmts, &[CType::pointer_to(CType::int(1, false))]);
    assert!(text.contains("uint8_t *result;"), "{text}");
    assert!(text.contains("return (uintptr_t)result & 0x7;"), "{text}");
    let mut stmts = setup();
    stmts.push(Stmt::ret(loaded(4)));
    let text = rendered(stmts, &[CType::pointer_to(CType::int(1, false))]);
    assert!(text.contains("return *(uint32_t *)&result;"), "{text}");
}

/// A returned value, the C types of its parameters and of the function, and what the
/// printed function must and must not contain.
struct Spelled {
    name: &'static str,
    value: Expr,
    params: Vec<CType>,
    ret: CType,
    present: &'static [&'static str],
    absent: &'static [&'static str],
}

fn assert_spelled(rows: impl IntoIterator<Item = Spelled>) {
    for row in rows {
        let mut ir = function(vec![Stmt::ret(row.value)], &row.params);
        ir.declaration.ret_type = row.ret;
        let text = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
        for part in row.present {
            assert!(text.contains(part), "{}: {text}", row.name);
        }
        for part in row.absent {
            assert!(!text.contains(part), "{}: {text}", row.name);
        }
    }
}

/// Shift counts wrap at 64 and keep the mask that bounds them, narrow operands widen for
/// wide counts, signed operands shift unsigned, and a truncation or a result mask stays
/// only where the bits it removes are read.
#[test]
fn shifts_spell_their_counts_operands_and_masks() {
    let shift = |op, value, count| Expr::inferred(op, value, count);
    let mut rows = Vec::new();
    for op in [BinOp::Shl, BinOp::Shr] {
        rows.extend([
            Spelled {
                name: "a count of 64",
                value: shift(op, Expr::reg(7, 64), Expr::number(64)),
                params: vec![CType::U64],
                ret: CType::U64,
                present: &["return a0;"],
                absent: &[],
            },
            Spelled {
                name: "a variable count",
                value: shift(op, Expr::reg(7, 64), Expr::reg(6, 64)),
                params: vec![CType::U64, CType::U64],
                ret: CType::U64,
                present: &["(a1 & 0x3f)"],
                absent: &[],
            },
            Spelled {
                name: "a count bounded by a mask",
                value: shift(
                    op,
                    Expr::reg(7, 64),
                    Expr::bin(BinOp::And, Expr::reg(6, 64), Expr::number(31)),
                ),
                params: vec![CType::U64, CType::U64],
                ret: CType::U64,
                present: &["(a1 & 0x1f)"],
                absent: &["0x3f"],
            },
        ]);
    }
    for count in [64, 65] {
        rows.push(Spelled {
            name: "a masked wrapping right shift",
            value: Expr::bin(
                BinOp::And,
                shift(BinOp::Shr, Expr::reg(7, 64), Expr::number(count)),
                Expr::number(255),
            ),
            params: vec![CType::U64],
            ret: CType::U64,
            present: &["& 0xff"],
            absent: &["0x40", "0x41"],
        });
    }
    let field = |op| {
        Expr::bin(
            BinOp::And,
            shift(op, Expr::reg(7, 32), Expr::number(4)),
            Expr::number(0xff),
        )
    };
    rows.extend([
        Spelled {
            name: "a wide logical count of a narrow operand",
            value: shift(BinOp::Shr, Expr::reg(7, 32), Expr::number(40)),
            params: vec![CType::U32],
            ret: CType::U64,
            present: &["return (uint64_t)a0 >> 40;"],
            absent: &[],
        },
        Spelled {
            name: "a wide arithmetic count of a narrow operand",
            value: shift(BinOp::Sar, Expr::reg(7, 32), Expr::number(40)),
            params: vec![CType::U32],
            ret: CType::U64,
            present: &["(int64_t)(int32_t)a0 >> 40", "return (uint32_t)"],
            absent: &[],
        },
        Spelled {
            name: "a left shift of a signed operand",
            value: shift(BinOp::Shl, Expr::reg(7, 64), Expr::number(1)),
            params: vec![CType::I64],
            ret: CType::U64,
            present: &["return (uint64_t)a0 << 1;"],
            absent: &[],
        },
        Spelled {
            name: "a left shift of a promoted byte",
            value: shift(BinOp::Shl, Expr::reg(7, 8), Expr::number(24)),
            params: vec![CType::int(1, false)],
            ret: CType::U32,
            present: &["return (uint64_t)a0 << 24;"],
            absent: &[],
        },
        Spelled {
            name: "a truncation the narrow reader drops anyway",
            value: shift(BinOp::Shl, Expr::reg(7, 32), Expr::number(1)),
            params: vec![CType::U64],
            ret: CType::U32,
            present: &["return a0 << 1;"],
            absent: &[],
        },
        Spelled {
            name: "a truncation the wide reader sees",
            value: shift(BinOp::Shl, Expr::reg(7, 32), Expr::number(1)),
            params: vec![CType::U64],
            ret: CType::U64,
            present: &["(uint32_t)a0"],
            absent: &["return a0 <<"],
        },
        Spelled {
            name: "a logical shift whose new bits are not read",
            value: field(BinOp::Shr),
            params: vec![CType::I32],
            ret: CType::U64,
            present: &["return a0 >> 4 & 0xff;"],
            absent: &[],
        },
        Spelled {
            name: "an arithmetic shift whose new bits are not read",
            value: field(BinOp::Sar),
            params: vec![CType::U32],
            ret: CType::U64,
            present: &["return a0 >> 4 & 0xff;"],
            absent: &[],
        },
        Spelled {
            name: "a logical shift whose new bits are read",
            value: Expr::bin(
                BinOp::And,
                shift(BinOp::Shr, Expr::reg(7, 32), Expr::number(4)),
                Expr::number(0x1fff_ffff),
            ),
            params: vec![CType::I32],
            ret: CType::U64,
            present: &["(uint32_t)a0 >> 4"],
            absent: &[],
        },
    ]);
    assert_spelled(rows);
}

#[test]
fn a_32_bit_address_local_computes_in_the_width_it_is_declared_with() {
    let mask = |value| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    let load = |addr| Expr::load(addr, 4);
    let address = Stmt::assign(
        vlk_ir::ir::RegRef::new(0, 64),
        mask(Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::number(12)),
            Expr::number(8),
        )),
    );
    let read = Stmt::ret(Expr::bin(
        BinOp::Add,
        load(mask(Expr::bin(
            BinOp::Add,
            Expr::reg(0, 64),
            Expr::number(0xffff_fffc),
        ))),
        Expr::bin(
            BinOp::Add,
            load(Expr::reg(0, 64)),
            Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::number(3)),
        ),
    ));
    let mut ir = function(vec![address, read], &[CType::U32]);
    ir.isa = Isa::I386;
    ir.declaration.ret_type = CType::U32;
    let text = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert!(text.contains("uintptr_t v"), "{text}");
    assert!(text.contains(" - 4) & 0xffffffff)"), "{text}");
}

#[test]
fn an_update_of_an_address_keeps_only_the_word_that_is_read() {
    let counter = vlk_ir::ir::VARIABLE_BASE;
    let assign = |value| Stmt::assign(vlk_ir::ir::RegRef::new(counter, 64), value);
    let next = Expr::bin(BinOp::Add, Expr::reg(counter, 32), Expr::number(4));
    let render = |returned| {
        let mut ir = function(vec![], &[CType::U32]);
        let block = |start, stmts| vlk_ir::ir::Block { start, stmts };
        *ir.code.blocks = vec![
            block(0, vec![assign(Expr::reg(7, 32))]),
            block(
                10,
                vec![
                    Stmt::store(
                        Expr::reg(counter, 32),
                        Expr::bin(BinOp::Mul, Expr::reg(counter, 32), Expr::number(3)),
                        4,
                    ),
                    assign(next.clone()),
                    Stmt::brif(
                        Cond::Ne,
                        Expr::load(Expr::reg(counter, 32), 4),
                        Expr::number(0),
                        10,
                    ),
                ],
            ),
            block(20, vec![Stmt::ret(returned)]),
        ];
        ir.isa = Isa::Arm32;
        ir.declaration.ret_type = CType::U64;
        crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
    };
    let word = render(Expr::number(0));
    assert!(word.contains(" += 4;"), "{word}");
    let whole = render(Expr::reg(counter, 64));
    assert!(!whole.contains(" += 4;"), "{whole}");
}

#[test]
fn a_32_bit_addition_of_a_word_with_its_sign_bit_set_is_a_subtraction() {
    let value = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(0xffff_fff0));
    let mut ir = function(vec![Stmt::ret(value)], &[CType::U32]);
    ir.declaration.ret_type = CType::U32;
    let text = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert!(text.contains("return a0 - 16;"), "{text}");
}

#[test]
fn a_sign_bit_test_of_a_signed_variable_is_a_comparison_with_zero() {
    let test = |param: CType| {
        let mut ir = function(
            vec![Stmt::brif(
                Cond::Eq,
                Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::number(0x8000_0000)),
                Expr::number(0),
                0x20,
            )],
            &[param],
        );
        for (start, value) in [(0x10, 0), (0x20, 1)] {
            ir.code.blocks.push(vlk_ir::ir::Block {
                start,
                stmts: vec![Stmt::ret(Expr::number(value))],
            });
        }
        crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
    };
    let signed = test(CType::I32);
    assert!(signed.contains("a0 >= 0"), "{signed}");
    let unsigned = test(CType::U32);
    assert!(unsigned.contains("0x80000000"), "{unsigned}");
}

#[test]
fn a_byte_pointer_less_a_variable_offset_needs_no_cast_to_its_own_type() {
    let bytes = CType::pointer_to(CType::int(1, false));
    let text = |params: &[CType]| {
        let mut ir = function(
            vec![Stmt::ret(Expr::bin(
                BinOp::Sub,
                Expr::reg(7, 64),
                Expr::reg(6, 64),
            ))],
            params,
        );
        ir.declaration.ret_type = bytes.clone();
        crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
    };
    let byte = text(&[bytes.clone(), CType::U64]);
    assert!(byte.contains("return a0 - a1;"), "{byte}");
    let word = text(&[pointer(), CType::U64]);
    assert!(word.contains("return (uint8_t *)"), "{word}");
    // Two pointers differ by a count, which C cannot spell as p - q into a pointer.
    let difference = text(&[bytes.clone(), CType::pointer_to(CType::Void)]);
    assert!(!difference.contains("return a0 - a1;"), "{difference}");
}

/// On a 32-bit target the host's pointer agrees with the target's address only in
/// its low 32 bits, so a pointer compared with an integer is compared at that width.
#[test]
fn a_pointer_on_a_32_bit_target_compares_with_an_integer_at_its_width() {
    let mut ir = function(
        vec![Stmt::ret(Expr::choice(
            Cond::Ne,
            Expr::reg(7, 32),
            Expr::reg(6, 32),
            Expr::number(1),
            Expr::number(0),
        ))],
        &[pointer(), CType::U32],
    );
    ir.isa = Isa::RiscV32;
    ir.declaration.ret_type = CType::U32;
    let code = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert!(code.contains("(uint32_t)(uintptr_t)a0 != a1"), "{code}");
}

#[test]
fn an_address_in_the_frame_of_a_32_bit_target_is_compared_by_its_name() {
    let sp = vlk_arch::arch::stack_pointer(Isa::RiscV32);
    let slot = || Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(-20_i64 as u64));
    let mut ir = function(
        vec![
            // A parameter kept there would be read by its own name.
            Stmt::store(slot(), Expr::load(Expr::reg(7, 64), 4), 4),
            Stmt::ret(Expr::select(
                Cond::Cc,
                32,
                slot(),
                Expr::reg(6, 32),
                Expr::load(slot(), 4),
                Expr::number(0),
            )),
        ],
        &[pointer(), CType::U32],
    );
    ir.isa = Isa::RiscV32;
    ir.declaration.ret_type = CType::U32;
    let code = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert!(code.contains("&local_0 < a1"), "{code}");
}

/// C converts between pointers and integers as wide as them, and code for a 32-bit
/// target may be compiled where pointers are 64 bits: a narrower integer converts to a
/// pointer through `uintptr_t`, and a pointer to a narrower integer the same way, while
/// a constant converts as is.
#[test]
fn narrow_integers_and_pointers_convert_through_uintptr_t() {
    let render = |stmts: Vec<Stmt>, params: &[CType], ret: CType| {
        let mut ir = function(stmts, params);
        ir.isa = Isa::Mips32;
        ir.declaration.params = params
            .iter()
            .zip([4, 5])
            .enumerate()
            .map(|(position, (ty, index))| Param::new(index, format!("a{position}"), ty.clone()))
            .collect();
        ir.declaration.ret_type = ret;
        crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
    };
    let load = |addr: Expr| Expr::load(addr, 4);
    let text = render(
        vec![Stmt::ret(load(Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, Expr::reg(4, 32), Expr::reg(5, 32)),
            Expr::number(0xffff_ffff),
        )))],
        &[CType::U32, CType::U32],
        CType::U32,
    );
    assert!(text.contains("*(uint32_t *)(uintptr_t)(a0 + a1)"), "{text}");
    let text = render(
        vec![Stmt::ret(load(Expr::address(0x1000)))],
        &[],
        CType::U32,
    );
    assert!(!text.contains("(uintptr_t)"), "{text}");
    let text = render(
        vec![Stmt::ret(Expr::bin(
            BinOp::Add,
            Expr::reg(4, 32),
            Expr::number(1),
        ))],
        &[CType::pointer_to(CType::U32)],
        CType::U32,
    );
    assert!(text.contains("(uintptr_t)"), "{text}");
    assert!(!text.contains("(uint32_t)a0"), "{text}");
}

#[test]
fn an_integer_operation_takes_the_bits_of_a_float() {
    let float = CType::Named("float".to_owned());
    let sum = Expr::apply(
        Operation::FloatAdd(Precision::Single),
        vec![Expr::reg(7, 64), Expr::reg(6, 64)],
    );
    for (op, rhs) in [
        (BinOp::And, Expr::number(0xffff_ffff)),
        (BinOp::And, Expr::number(0x7fff_ffff)),
        (BinOp::Xor, Expr::reg(2, 64)),
        (BinOp::Shl, Expr::number(32)),
    ] {
        let text = global_returned(
            Expr::bin(op, sum.clone(), rhs),
            CType::U64,
            &[float.clone(), float.clone(), CType::U64],
        );
        assert!(
            text.contains("(union { float value; uint32_t bits; }){ .value = a0 + a1 }).bits"),
            "{text}"
        );
    }
}

/// Operands of 31 bits have a difference, and operands of 31 bits together a product,
/// that `int` holds, so neither is computed as an unsigned number.
#[test]
fn a_result_that_fits_the_signed_type_stays_signed() {
    let below = |index, mask| Expr::bin(BinOp::And, Expr::reg(index, 64), Expr::number(mask));
    let params = [CType::I32, CType::I32];
    let low = 0x7fff_ffff;
    for (value, expected) in [
        (
            Expr::bin(BinOp::Sub, below(7, low), below(6, low)),
            "return (a0 & 0x7fffffff) - (a1 & 0x7fffffff);",
        ),
        (
            Expr::bin(BinOp::Sub, Expr::number(5), below(7, low)),
            "return 5 - (a0 & 0x7fffffff);",
        ),
        (
            Expr::bin(BinOp::Mul, below(7, 0xffff), below(6, 0x7fff)),
            "return (a0 & 0xffff) * (a1 & 0x7fff);",
        ),
    ] {
        let text = returned(value, &params);
        assert!(text.contains(expected), "{text}");
    }
}

/// A function of the output that returns 32 bits is computed on at the width and the sign
/// of the IR's value.
#[test]
fn a_helper_is_read_as_the_type_it_returns() {
    let args = || vec![Expr::reg(7, 64), Expr::reg(6, 64)];
    let checksum = Operation::Crc32 {
        castagnoli: true,
        bits: 32,
    };
    let integer = Operation::Extended(vlk_ir::ir::ExtendedOp::ToInteger {
        bits: 32,
        rounding: vlk_ir::ir::Rounding::TowardZero,
    });
    for (op, by, value, expected) in [
        (checksum, BinOp::Shl, 32, "return (uint64_t)vlk_crc32c_32("),
        (
            integer,
            BinOp::Shr,
            4,
            "return (uint32_t)vlk_extended_to_int32",
        ),
    ] {
        let shifted = Expr::bin(by, Expr::apply(op, args()), Expr::number(value));
        let text = returned(shifted, &[CType::U64, CType::U64]);
        assert!(text.contains(expected), "{text}");
    }
}

/// The condition of a choice is printed once, however deep its operand nests.
#[test]
fn nested_choices_take_no_more_work_than_their_text() {
    let mut value = Expr::reg(7, 64);
    for _ in 0..24 {
        value = Expr::choice(
            Cond::Ne,
            value,
            Expr::number(0),
            Expr::reg(6, 64),
            Expr::number(0),
        );
    }
    let text = returned(value, &[CType::U64, CType::U64]);
    assert_eq!(text.matches(" ? a1 : 0").count(), 24, "{text}");
}

/// A signalling NaN made quiet leaves no trace in C, so the sign it stands under would
/// meet the sign of its operand.
#[test]
fn two_signs_in_a_row_are_no_decrement() {
    let negated = |value| Expr::apply(Operation::FloatNegate(Precision::Double), vec![value]);
    let quiet = Expr::apply(
        Operation::FloatQuiet(Precision::Double),
        vec![negated(Expr::reg(7, 64))],
    );
    let text = returned(negated(quiet), &[CType::Named("double".to_owned())]);
    assert!(text.contains("-(-a0)"), "{text}");
}

#[test]
fn a_long_double_loaded_with_a_mask_on_its_top_is_read_whole() {
    let load = |offset, width| {
        Expr::load(
            Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset)),
            width,
        )
    };
    let top = Expr::bin(BinOp::And, load(24, 2), Expr::number(0xffff));
    let value = Expr::apply(
        Operation::RoundExtended(Precision::Double),
        vec![load(16, 8), top],
    );
    let text = returned(value, &[CType::U64]);
    assert!(text.contains("(double)*(long double *)("), "{text}");
    assert!(!text.contains("vlk_extended"), "{text}");
}

#[test]
fn an_extended_value_rounds_to_an_integer_by_the_function_of_its_type() {
    use vlk_ir::ir::{ExtendedArithmetic, ExtendedOp, Rounding};
    for (from, rounding, expected) in [
        (
            Precision::Double,
            Rounding::NearestEven,
            "(double)__builtin_rintl(",
        ),
        (
            Precision::Double,
            Rounding::TowardZero,
            "(double)__builtin_truncl(",
        ),
        (Precision::Single, Rounding::Down, "__builtin_floorf("),
    ] {
        let value = Expr::reg(7, from.bits());
        let quiet = true;
        let halves = vec![
            Expr::apply(
                Operation::ExtendSignificand { from, quiet },
                vec![value.clone()],
            ),
            Expr::apply(Operation::ExtendTop(from), vec![value]),
        ];
        let op = ExtendedArithmetic::Round(rounding);
        let rounded = [ExtendedOp::Significand(op), ExtendedOp::Top(op)]
            .map(|half| Expr::apply(Operation::Extended(half), halves.clone()));
        let value = Expr::apply(Operation::RoundExtended(from), rounded.to_vec());
        let text = returned(value, &[CType::Named(from.name().to_owned())]);
        assert!(text.contains(expected), "{text}");
    }
}

#[test]
fn what_no_c_function_computes_runs_its_x87_instruction() {
    use vlk_ir::ir::{Approximated, ExtendedArithmetic, ExtendedOp};
    let halves = |register| {
        let value = Expr::reg(register, 64);
        let (from, quiet) = (Precision::Double, true);
        [
            Operation::ExtendSignificand { from, quiet },
            Operation::ExtendTop(from),
        ]
        .map(|op| Expr::apply(op, vec![value.clone()]))
    };
    let args = [halves(7), halves(6)].concat();
    for (op, expected) in [
        (ExtendedArithmetic::Scale, "vlk_extended_scale("),
        (
            ExtendedArithmetic::PartialRemainder { nearest: false },
            "vlk_partial_remainder(",
        ),
        (
            ExtendedArithmetic::PartialRemainder { nearest: true },
            "vlk_partial_remainder_nearest(",
        ),
        (
            ExtendedArithmetic::Approximate(Approximated::ArcTangent),
            "vlk_fpatan(",
        ),
        (
            ExtendedArithmetic::Approximate(Approximated::TimesLogarithm),
            "vlk_fyl2x(",
        ),
    ] {
        for to in [Precision::Single, Precision::Double] {
            let both = [ExtendedOp::Significand(op), ExtendedOp::Top(op)]
                .map(|half| Expr::apply(Operation::Extended(half), args.clone()));
            let value = Expr::apply(Operation::RoundExtended(to), both.to_vec());
            let double = CType::Named("double".to_owned());
            let text = returned(value, &[double.clone(), double]);
            assert!(text.contains(expected), "{text}");
        }
    }
}

/// Only the bits as they are, and at the precision of the float, are the float again.
#[test]
fn a_float_taken_from_its_own_bits_is_the_float() {
    use super::{bits_to_float, float_bits};
    use crate::render::int::{ALL, Printed};
    let double = Precision::Double;
    let bits = || float_bits(Printed::float("half(a0)".to_owned(), double, 13), double);
    let again = bits_to_float(bits(), double);
    assert_eq!((again.text.as_str(), again.precedence), ("half(a0)", 13));
    let low = bits_to_float(bits().cast(32, false, ALL), double).text;
    assert!(low.contains(".bits = (uint32_t)"), "{low}");
    let single = bits_to_float(bits(), Precision::Single).text;
    assert!(single.contains("float value;"), "{single}");
}

/// A byte of a field has no name, so a test of its bits reads the field, whose bits these are
/// in the target's byte order.
#[test]
fn a_test_of_a_byte_within_a_field_is_one_of_the_field() {
    use vlk_smt::smt::Proofs;
    let at = |offset| Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(offset));
    let tested = |value, mask| {
        let bits = Expr::bin(BinOp::And, value, Expr::number(mask));
        Expr::choice(
            Cond::Ne,
            bits,
            Expr::number(0),
            Expr::number(1),
            Expr::number(0),
        )
    };
    let structure = |fields| {
        move |value: Expr, big_endian| {
            let record = CType::pointer_to(CType::Named("struct S1".to_owned()));
            let mut ir = function(vec![Stmt::ret(value)], &[record]);
            ir.big_endian = big_endian;
            ir.types.structures = vec![vlk_types::types::Structure {
                name: "S1".to_owned(),
                fields,
                size: None,
                elements: Vec::new(),
                names: Default::default(),
            }];
            let text = crate::render::render(&ir, &[], &Default::default(), &[]);
            (ir, text)
        }
    };
    let mut proofs = Proofs::default();
    for (width, signed_field) in [(2, false), (4, true), (4, false), (8, true), (8, false)] {
        for (byte, big_endian) in (0..width).flat_map(|byte| [(byte, false), (byte, true)]) {
            for (signed, mask) in [(false, 0x40), (true, 0x3), (true, 0x8000_0000)] {
                let load = Expr::Load {
                    addr: Box::new(at(0x10 + u64::from(byte))),
                    width: 1,
                    signed,
                };
                let fields = vec![(8, CType::U64), (0x10, CType::int(width, signed_field))];
                let (before, text) = structure(fields)(tested(load, mask), big_endian);
                let (_, printed) = text
                    .split_once("return (a0->f_10 & 0x")
                    .unwrap_or_else(|| panic!("{text}"));
                let digits = printed
                    .split(|digit: char| !digit.is_ascii_hexdigit())
                    .next();
                let printed = u64::from_str_radix(digits.unwrap(), 16).unwrap();
                let mut after = before.clone();
                after.code.blocks[0].stmts =
                    vec![Stmt::ret(tested(Expr::load(at(0x10), width), printed))];
                let name = format!("{width}/{byte}/{big_endian}/{mask:#x}");
                proofs.function(name, &before, &after);
            }
        }
    }
    if Proofs::available() {
        proofs.check();
    }
    let byte = || Expr::load(at(0x11), 1);
    let equal = |value, to| {
        Expr::choice(
            Cond::Eq,
            value,
            Expr::number(to),
            Expr::number(1),
            Expr::number(0),
        )
    };
    let whole = vec![(8, CType::U64), (0x10, CType::U32)];
    let pointer = vec![(8, CType::U64), (0x10, CType::pointer_to(CType::U32))];
    let own = vec![
        (8, CType::U64),
        (0x10, CType::U32),
        (0x11, CType::int(1, false)),
    ];
    let bits = Expr::bin(BinOp::And, byte(), Expr::number(4));
    for (fields, value) in [
        (whole.clone(), equal(byte(), 0)),
        (whole.clone(), equal(bits.clone(), 4)),
        (whole, bits),
        (vec![(8, CType::U64), (0x12, CType::U32)], tested(byte(), 4)),
        (pointer, tested(byte(), 4)),
        (own, tested(byte(), 4)),
    ] {
        let (_, text) = structure(fields)(value, false);
        assert!(!text.contains("& 0x400"), "{text}");
    }
}
