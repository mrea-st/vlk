use rustc_hash::FxHashMap;

use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Operation, Stmt};
use vlk_types::types::{CType, Param, Precision};

fn function(stmts: Vec<Stmt>, params: &[CType]) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.params = params
        .iter()
        .zip([7, 6, 2])
        .enumerate()
        .map(|(position, (ty, index))| Param {
            index,
            name: format!("a{position}"),
            ty: ty.clone(),
        })
        .collect();
    ir.ret_type = CType::U64;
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
    let mut ir = function(vec![Stmt::Ret { value, at: None }], params);
    ir.ret_type = ty;
    let symbols = crate::render::Symbols {
        data: FxHashMap::from_iter([(0x1000, "counter".to_owned())]),
        ..Default::default()
    };
    crate::render::render(&ir, &[], &symbols, &[(0x1000, 0x100)])
}

fn returned(value: Expr, params: &[CType]) -> String {
    rendered(vec![Stmt::Ret { value, at: None }], params)
}

fn pointer() -> CType {
    CType::pointer_to(CType::U32)
}

fn choice(then: Expr, els: Expr) -> Expr {
    Expr::Select {
        cond: Cond::Ne,
        lhs: Box::new(Expr::reg(6, 64)),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(then),
        els: Box::new(els),
    }
}

/// Choices of 1 and 0 print as the test they make, masked or not; a test inside
/// arithmetic or a bitwise operation keeps its parentheses; a test of such a truth value
/// against 0 is the test itself on either side; and 0 on the left keeps its direction.
#[test]
fn truth_values_print_as_the_tests_they_are() {
    let select = |cond, lhs, rhs, then, els| Expr::Select {
        cond,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        then: Box::new(Expr::Const(then)),
        els: Box::new(Expr::Const(els)),
    };
    let mut rows = Vec::new();
    for (then, els, returned, scaled) in [
        (1, 0, &["return a0 == 0;"], &["return (a0 == 0) * 2;"]),
        (0, 1, &["return a0 != 0;"], &["return (a0 != 0) * 2;"]),
    ] {
        let choice = select(Cond::Eq, Expr::reg(7, 32), Expr::Const(0), then, els);
        let unchosen: &[&str] = &[" ? "];
        for (name, value, present, absent) in [
            ("a choice of 1 and 0", choice.clone(), returned, unchosen),
            (
                "a masked choice of 1 and 0",
                Expr::bin(BinOp::And, choice.clone(), Expr::Const(0xffff_ffff)),
                returned,
                unchosen,
            ),
            (
                "a scaled choice of 1 and 0",
                Expr::bin(BinOp::Mul, choice, Expr::Const(2)),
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
            value: Expr::bin(op, choice(Expr::Const(1), Expr::Const(0)), Expr::reg(7, 64)),
            params: vec![CType::U64, CType::U64],
            ret: CType::U64,
            present,
            absent: &[],
        });
    }
    let boolean = choice(Expr::Const(1), Expr::Const(0));
    for (cond, present) in [
        (Cond::Ne, &["return a1 != 0;"]),
        (Cond::Eq, &["return a1 == 0;"]),
    ] {
        for (lhs, rhs) in [
            (boolean.clone(), Expr::Const(0)),
            (Expr::Const(0), boolean.clone()),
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
        value: select(Cond::Lt, Expr::Const(0), Expr::reg(7, 64), 1, 0),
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
    let sum = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(1));
    let text = returned(Expr::bin(BinOp::Shr, sum, Expr::Const(3)), &[CType::U64]);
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
    let slot = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::Const((-8i64) as u64));
    let load = Expr::Load {
        addr: Box::new(slot.clone()),
        width: 8,
        signed: false,
    };
    let text = rendered(
        vec![
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(7, 64),
                width: 8,
                at: None,
            },
            Stmt::Store {
                addr: slot,
                value: Expr::bin(BinOp::Sar, load.clone(), Expr::Const(3)),
                width: 8,
                at: None,
            },
            Stmt::Ret {
                value: load,
                at: None,
            },
        ],
        &[CType::U64],
    );
    assert!(text.contains("return result >> 3;"), "{text}");
}

#[test]
fn an_address_choice_still_recovers_the_named_address() {
    let text = global_returned(
        choice(Expr::Const(0x1000), Expr::Const(0)),
        CType::U64,
        &[CType::U64, CType::U64],
    );
    assert!(text.contains("extern uint8_t counter;"), "{text}");
    assert!(
        text.contains("return (a1 != 0 ? (uintptr_t)(&counter) : 0);"),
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
            Expr::Const(0x1000),
            Expr::bin(
                BinOp::Add,
                Expr::Const(0x1000),
                Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::Const(u64::from(width))),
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
            Expr::Const(mask),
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
    let masked = |value| Expr::bin(BinOp::And, value, Expr::Const(0xffff_ffff));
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
    assert!(text.contains("return -(fmaf(a0, a1, a2));"), "{text}");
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
                Expr::apply(Operation::ExtendSignificand(from), vec![value.clone()]),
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
        let value = Expr::bin(BinOp::And, float(source), Expr::Const(mask));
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
        Expr::Const(0xffff_ffff),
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
            |index, factor| Expr::bin(BinOp::Mul, Expr::reg(index, 64), Expr::Const(factor));
        for addr in [
            Expr::Const(0x1000),
            Expr::bin(BinOp::Add, Expr::Const(0x1000), scaled(7, u64::from(width))),
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, Expr::Const(0x1000), scaled(7, u64::from(width))),
                scaled(6, u64::from(width) * 2),
            ),
        ] {
            let value = Expr::Apply {
                op: Operation::FloatAdd(precision),
                args: vec![
                    Expr::Load {
                        addr: Box::new(addr),
                        width,
                        signed: false,
                    },
                    Expr::Const(one),
                ],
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
    let address = global_returned(Expr::Const(0x1000), CType::U64, &[]);
    assert!(address.contains("extern uint8_t counter;"), "{address}");
    assert!(
        address.contains("return (uintptr_t)(&counter);"),
        "{address}"
    );
    assert!(!address.contains("void counter(void);"), "{address}");

    let arithmetic = global_returned(
        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(0x1000)),
        CType::U64,
        &[CType::U64],
    );
    assert!(arithmetic.contains("return a0 + 0x1000;"), "{arithmetic}");
    assert!(!arithmetic.contains("counter"), "{arithmetic}");
}

#[test]
fn global_indices_take_pointer_values_as_integer_addresses() {
    let scaled = |index, factor| Expr::bin(BinOp::Mul, Expr::reg(index, 64), Expr::Const(factor));
    for (addr, width, expected) in [
        (
            Expr::bin(BinOp::Add, Expr::Const(0x1000), Expr::reg(7, 64)),
            1,
            "counter[(uintptr_t)a0]",
        ),
        (
            Expr::bin(BinOp::Add, Expr::Const(0x1000), scaled(7, 4)),
            4,
            "counter[(uintptr_t)a0]",
        ),
        (
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, Expr::Const(0x1000), scaled(7, 4)),
                scaled(6, 8),
            ),
            4,
            "counter[(uintptr_t)a0 + (uintptr_t)a1 * 2]",
        ),
    ] {
        let value = Expr::Load {
            addr: Box::new(addr),
            width,
            signed: false,
        };
        let text = global_returned(value, CType::U64, &[pointer(), pointer()]);
        assert!(text.contains(expected), "{expected:?} in {text}");
    }
}

#[test]
fn flat_global_indices_keep_wide_products_and_sums_of_narrow_parameters() {
    let scaled = |index, factor| Expr::bin(BinOp::Mul, Expr::reg(index, 32), Expr::Const(factor));
    for addr in [
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::Const(0x1000), scaled(7, 8)),
            scaled(6, 4),
        ),
        Expr::bin(
            BinOp::Add,
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, Expr::Const(0x1000), scaled(7, 4)),
                scaled(6, 4),
            ),
            scaled(2, 4),
        ),
    ] {
        let value = Expr::Load {
            addr: Box::new(addr),
            width: 4,
            signed: false,
        };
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
    let load = |addr: Expr, width: u8| Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    };
    let byte = load(
        Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(0x1000)),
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
        Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::Const(3)),
        Expr::Const(8),
    );
    let word = load(
        Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, Expr::reg(6, 64), row),
            Expr::Const(0x1000),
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
            Expr::Const(0x1000),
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
            Expr::Const(4),
            "return (uintptr_t)(a0 + 0x1);",
        ),
        (
            BinOp::Sub,
            Expr::reg(7, 64),
            Expr::Const(4),
            "return (uintptr_t)(a0 - 0x1);",
        ),
        (
            BinOp::Add,
            Expr::Const(4),
            Expr::reg(7, 64),
            "return (uintptr_t)(a0 + 0x1);",
        ),
        (
            BinOp::Add,
            Expr::reg(7, 64),
            Expr::Const(1),
            "return (uintptr_t)((uint8_t *)a0 + 0x1);",
        ),
        (
            BinOp::Add,
            Expr::reg(7, 64),
            Expr::Const(u64::MAX),
            "return (uintptr_t)((uint8_t *)a0 - 0x1);",
        ),
    ] {
        let text = returned(Expr::bin(op, lhs, rhs), &[pointer()]);
        assert!(text.contains(expected), "{expected:?} in {text}");
    }
}

#[test]
fn a_pointer_selected_with_a_nonzero_integer_has_integer_arms() {
    for (value, expected) in [
        (
            choice(Expr::reg(7, 64), Expr::Const(1)),
            "return (a1 != 0 ? (uintptr_t)a0 : 1);",
        ),
        (
            choice(Expr::Const(1), Expr::reg(7, 64)),
            "return (a1 != 0 ? 1 : (uintptr_t)a0);",
        ),
        (
            choice(Expr::reg(7, 64), Expr::Const(0)),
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
            Expr::bin(BinOp::Sub, Expr::Const(0), Expr::reg(7, 64)),
            "return -(uintptr_t)a0;",
        ),
        (
            Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::Const(7)),
            "return (uintptr_t)a0 & 0x7;",
        ),
        (
            Expr::bin(BinOp::Shl, Expr::Const(1), Expr::reg(7, 64)),
            "<< ((uintptr_t)a0 & 0x3f);",
        ),
        (
            Expr::Apply {
                op: Operation::PopCount(64),
                args: vec![Expr::reg(7, 64)],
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
                args: vec![Expr::reg(7, 64)],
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
        Expr::bin(BinOp::Add, Expr::reg(7, 32), Expr::Const(1)),
        &[pointer()],
    );
    assert!(text.contains("(uint32_t)(uintptr_t)a0"), "{text}");
    assert!(!text.contains("(uint8_t *)a0"), "{text}");
}

#[test]
fn a_whole_pointer_local_load_is_an_address_but_a_partial_load_is_integer() {
    let slot = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::Const((-8i64) as u64));
    let loaded = |width| Expr::Load {
        addr: Box::new(slot.clone()),
        width,
        signed: false,
    };
    let setup = || {
        vec![
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(7, 64),
                width: 8,
                at: None,
            },
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::bin(BinOp::Add, loaded(8), Expr::Const(4)),
                width: 8,
                at: None,
            },
            Stmt::Store {
                addr: loaded(8),
                value: Expr::Const(1),
                width: 1,
                at: None,
            },
        ]
    };
    let mut stmts = setup();
    stmts.push(Stmt::Ret {
        value: Expr::bin(BinOp::And, loaded(8), Expr::Const(7)),
        at: None,
    });
    let text = rendered(stmts, &[CType::pointer_to(CType::int(1, false))]);
    assert!(text.contains("uint8_t *result;"), "{text}");
    assert!(text.contains("return (uintptr_t)result & 0x7;"), "{text}");
    let mut stmts = setup();
    stmts.push(Stmt::Ret {
        value: loaded(4),
        at: None,
    });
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
        let mut ir = function(
            vec![Stmt::Ret {
                value: row.value,
                at: None,
            }],
            &row.params,
        );
        ir.ret_type = row.ret;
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
    let shift = |op, value, count| Expr::bin(op, value, count);
    let mut rows = Vec::new();
    for op in [BinOp::Shl, BinOp::Shr] {
        rows.extend([
            Spelled {
                name: "a count of 64",
                value: shift(op, Expr::reg(7, 64), Expr::Const(64)),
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
                    Expr::bin(BinOp::And, Expr::reg(6, 64), Expr::Const(31)),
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
                shift(BinOp::Shr, Expr::reg(7, 64), Expr::Const(count)),
                Expr::Const(255),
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
            shift(op, Expr::reg(7, 32), Expr::Const(4)),
            Expr::Const(0xff),
        )
    };
    rows.extend([
        Spelled {
            name: "a wide logical count of a narrow operand",
            value: shift(BinOp::Shr, Expr::reg(7, 32), Expr::Const(40)),
            params: vec![CType::U32],
            ret: CType::U64,
            present: &["return (uint64_t)a0 >> 40;"],
            absent: &[],
        },
        Spelled {
            name: "a wide arithmetic count of a narrow operand",
            value: shift(BinOp::Sar, Expr::reg(7, 32), Expr::Const(40)),
            params: vec![CType::U32],
            ret: CType::U64,
            present: &["(int64_t)(int32_t)a0 >> 40", "return (uint32_t)"],
            absent: &[],
        },
        Spelled {
            name: "a left shift of a signed operand",
            value: shift(BinOp::Shl, Expr::reg(7, 64), Expr::Const(1)),
            params: vec![CType::I64],
            ret: CType::U64,
            present: &["return (uint64_t)a0 << 1;"],
            absent: &[],
        },
        Spelled {
            name: "a left shift of a promoted byte",
            value: shift(BinOp::Shl, Expr::reg(7, 8), Expr::Const(24)),
            params: vec![CType::int(1, false)],
            ret: CType::U32,
            present: &["return (uint64_t)a0 << 24;"],
            absent: &[],
        },
        Spelled {
            name: "a truncation the narrow reader drops anyway",
            value: shift(BinOp::Shl, Expr::reg(7, 32), Expr::Const(1)),
            params: vec![CType::U64],
            ret: CType::U32,
            present: &["return a0 << 1;"],
            absent: &[],
        },
        Spelled {
            name: "a truncation the wide reader sees",
            value: shift(BinOp::Shl, Expr::reg(7, 32), Expr::Const(1)),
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
                shift(BinOp::Shr, Expr::reg(7, 32), Expr::Const(4)),
                Expr::Const(0x1fff_ffff),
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
    let mask = |value| Expr::bin(BinOp::And, value, Expr::Const(0xffff_ffff));
    let load = |addr| Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    };
    let address = Stmt::Assign {
        dest: vlk_ir::ir::RegRef {
            index: 0,
            width: 64,
        },
        value: mask(Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Mul, Expr::reg(7, 64), Expr::Const(12)),
            Expr::Const(8),
        )),
        at: None,
    };
    let read = Stmt::Ret {
        value: Expr::bin(
            BinOp::Add,
            load(mask(Expr::bin(
                BinOp::Add,
                Expr::reg(0, 64),
                Expr::Const(0xffff_fffc),
            ))),
            Expr::bin(
                BinOp::Add,
                load(Expr::reg(0, 64)),
                Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::Const(3)),
            ),
        ),
        at: None,
    };
    let mut ir = function(vec![address, read], &[CType::U32]);
    ir.isa = Isa::I386;
    ir.ret_type = CType::U32;
    let text = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert!(text.contains("uintptr_t v"), "{text}");
    assert!(text.contains(" - 4) & 0xffffffff)"), "{text}");
}

#[test]
fn a_32_bit_addition_of_a_word_with_its_sign_bit_set_is_a_subtraction() {
    let value = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(0xffff_fff0));
    let mut ir = function(vec![Stmt::Ret { value, at: None }], &[CType::U32]);
    ir.ret_type = CType::U32;
    let text = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert!(text.contains("return a0 - 16;"), "{text}");
}

#[test]
fn a_sign_bit_test_of_a_signed_variable_is_a_comparison_with_zero() {
    let test = |param: CType| {
        let mut ir = function(
            vec![
                Stmt::Brif {
                    cond: Cond::Eq,
                    lhs: Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::Const(0x8000_0000)),
                    rhs: Expr::Const(0),
                    target: 0x20,
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                },
            ],
            &[param],
        );
        ir.blocks.push(vlk_ir::ir::Block {
            start: 0x20,
            stmts: vec![Stmt::Ret {
                value: Expr::Const(1),
                at: None,
            }],
        });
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
            vec![Stmt::Ret {
                value: Expr::bin(BinOp::Sub, Expr::reg(7, 64), Expr::reg(6, 64)),
                at: None,
            }],
            params,
        );
        ir.ret_type = bytes.clone();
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
        vec![Stmt::Ret {
            value: Expr::Select {
                cond: Cond::Ne,
                lhs: Box::new(Expr::reg(7, 32)),
                rhs: Box::new(Expr::reg(6, 32)),
                then: Box::new(Expr::Const(1)),
                els: Box::new(Expr::Const(0)),
            },
            at: None,
        }],
        &[pointer(), CType::U32],
    );
    ir.isa = Isa::RiscV32;
    ir.ret_type = CType::U32;
    let code = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert!(code.contains("(uint32_t)(uintptr_t)a0 != a1"), "{code}");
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
        ir.params = params
            .iter()
            .zip([4, 5])
            .enumerate()
            .map(|(position, (ty, index))| Param {
                index,
                name: format!("a{position}"),
                ty: ty.clone(),
            })
            .collect();
        ir.ret_type = ret;
        crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
    };
    let load = |addr: Expr| Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    };
    let text = render(
        vec![Stmt::Ret {
            value: load(Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Add, Expr::reg(4, 32), Expr::reg(5, 32)),
                Expr::Const(0xffff_ffff),
            )),
            at: None,
        }],
        &[CType::U32, CType::U32],
        CType::U32,
    );
    assert!(text.contains("*(uint32_t *)(uintptr_t)(a0 + a1)"), "{text}");
    let text = render(
        vec![Stmt::Ret {
            value: load(Expr::Const(0x1000)),
            at: None,
        }],
        &[],
        CType::U32,
    );
    assert!(!text.contains("(uintptr_t)"), "{text}");
    let text = render(
        vec![Stmt::Ret {
            value: Expr::bin(BinOp::Add, Expr::reg(4, 32), Expr::Const(1)),
            at: None,
        }],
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
        (BinOp::And, Expr::Const(0xffff_ffff)),
        (BinOp::And, Expr::Const(0x7fff_ffff)),
        (BinOp::Xor, Expr::reg(2, 64)),
        (BinOp::Shl, Expr::Const(32)),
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
