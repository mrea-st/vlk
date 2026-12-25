use rustc_hash::FxHashMap;

use vlk_analysis::analysis::refs::Reference;
use vlk_base::target::Isa;
use vlk_ir::ir::{Call, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::{CType, Convention, Param};

#[test]
fn void_call_outputs_keep_identity_values_and_define_other_destinations() {
    for dest in [VARIABLE_BASE, 0] {
        for width in [32, 64] {
            for preserved in [false, true] {
                let mut call = call(0x1000, vec![]);
                if let StmtKind::Call(Call {
                    outputs, clobbers, ..
                }) = &mut call.kind
                {
                    *outputs = vec![output(0, dest, width)];
                    if preserved {
                        *clobbers = Some(vlk_types::types::Registers::default());
                    }
                }
                let ir = FunctionIr::single_block(
                    Isa::X86_64,
                    vec![call, Stmt::ret(Expr::reg(dest, width))],
                );
                let symbols = crate::render::Symbols {
                    function_returns: FxHashMap::from_iter([(0x1000, CType::Void)]),
                    ..Default::default()
                };
                let text = crate::render::render(&ir, &[], &symbols, &[]);
                assert!(text.contains("sub_1000();"), "{text}");
                assert_eq!(
                    text.contains("/* undefined */"),
                    !preserved && (dest >= VARIABLE_BASE || width != 64),
                    "{text}"
                );
                if preserved && width == 32 {
                    assert!(text.contains("(uint32_t)"), "{text}");
                }
                assert!(!text.contains("also returned by the call"), "{text}");
            }
        }
    }
}

fn call(target: u64, args: Vec<Expr>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(target),
            args: Some(args),
            floats_named: true,
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
        }),
    }
}

/// `v1 = f(a0);` then `reader` reading `v1` once, in a function returning `ret`.
fn read_once_by(reader: Stmt, ret: CType) -> String {
    let mut stmts = vec![
        call(0x1000, vec![Expr::reg(7, 64)]),
        Stmt::assign(
            RegRef {
                index: VARIABLE_BASE,
                width: 64,
            },
            Expr::reg(0, 64),
        ),
        reader,
    ];
    if !matches!(&stmts[2].kind, StmtKind::Ret { .. }) {
        stmts.push(Stmt::ret(Expr::number(0)));
    }
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.declaration.ret_type = ret;
    ir.declaration.params = vec![
        Param {
            index: 7,
            name: "a0".to_owned(),
            ty: CType::I64,
        },
        Param {
            index: 6,
            name: "a1".to_owned(),
            ty: CType::pointer_to(CType::I64),
        },
    ];
    vlk_analysis::ssa::split_variables(&mut ir, Convention::SysV.results());
    vlk_analysis::passes::call_results::take_results_directly(&mut ir);
    crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
}

#[test]
fn a_result_read_once_reads_as_the_call_where_that_keeps_its_value() {
    let variable = || Expr::reg(VARIABLE_BASE, 64);
    let load = Expr::Load {
        addr: Box::new(Expr::reg(6, 64)),
        width: 8,
        signed: false,
    };
    for (name, reader, ret, expected, absent) in [
        (
            "an argument",
            call(0x2000, vec![variable(), Expr::number(1)]),
            CType::U64,
            "sub_2000((int64_t)sub_1000(a0), 1);",
            Some("v1"),
        ),
        (
            "an argument beside a read of memory",
            call(0x2000, vec![variable(), load]),
            CType::U64,
            "v1 = sub_1000(a0);",
            None,
        ),
        (
            "a narrower store, which converts it",
            Stmt::store(Expr::reg(6, 64), variable(), 4),
            CType::I64,
            " = sub_1000(a0);",
            None,
        ),
        (
            "a return of the low half, which converts it",
            Stmt::ret(Expr::bin(
                vlk_ir::ir::BinOp::And,
                variable(),
                Expr::number(0xffff_ffff),
            )),
            CType::I32,
            "return sub_1000(a0);",
            None,
        ),
        (
            "a shift, which computes at the type of its operand",
            Stmt::ret(Expr::inferred(
                vlk_ir::ir::BinOp::Sar,
                variable(),
                Expr::number(3),
            )),
            CType::I64,
            "(int64_t)sub_1000(a0)",
            None,
        ),
    ] {
        let text = read_once_by(reader, ret);
        assert!(text.contains(expected), "{name}: {text}");
        if let Some(absent) = absent {
            assert!(!text.contains(absent), "{name}: {text}");
        }
    }
}

fn output(register: u16, dest: u16, width: u8) -> vlk_ir::ir::CallOutput {
    vlk_ir::ir::CallOutput {
        register,
        dest: RegRef { index: dest, width },
    }
}

#[test]
fn reordered_outputs_keep_the_primary_and_narrow_secondary_destinations() {
    let (first, second) = (VARIABLE_BASE, VARIABLE_BASE + 1);
    let mut call = call(0x1000, vec![]);
    if let StmtKind::Call(Call { outputs, .. }) = &mut call.kind {
        *outputs = vec![output(2, second, 32), output(0, first, 64)];
    }
    let ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call,
            Stmt::ret(Expr::bin(
                vlk_ir::ir::BinOp::Add,
                Expr::reg(first, 64),
                Expr::reg(second, 64),
            )),
        ],
    );
    let text = crate::render::render(&ir, &[], &Default::default(), &[]);
    for expected in [
        " v1 =",
        "uint64_t v3;",
        "v1 = sub_1000();",
        "v2 = (uint32_t)v3; /* also returned by the call */",
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
    assert!(!text.contains("return sub_1000()"), "{text}");
    let body = crate::render::unit::body(&text);
    assert_eq!(body.matches("sub_1000()").count(), 1, "{text}");
    let setup = vlk_eval::eval::Setup {
        seed: 1,
        convention: vlk_eval::eval::Convention {
            arguments: &[],
            clobbered: &[],
        },
        registers: &[],
        memory: &[],
        step_limit: 100,
    };
    let state = vlk_eval::eval::registers_after(&ir, &setup).expect("call must return");
    let mut wide = ir;
    wide.code.blocks[0].stmts[0].call_outputs_mut()[0]
        .dest
        .width = 64;
    let wide_state = vlk_eval::eval::registers_after(&wide, &setup).expect("wide call must return");
    assert!(wide_state[&second] > u64::from(u32::MAX));
    assert_eq!(state[&second], wide_state[&second] & u64::from(u32::MAX));
    assert_eq!(state[&first], wide_state[&first]);
}

#[test]
fn preserved_output_swaps_snapshot_every_source_before_destination_writes() {
    let mut call = call(0x1000, vec![Expr::reg(7, 64), Expr::reg(6, 64)]);
    if let StmtKind::Call(Call {
        outputs, clobbers, ..
    }) = &mut call.kind
    {
        *outputs = vec![output(7, 6, 64), output(6, 7, 64)];
        *clobbers = Some(vlk_types::types::Registers::default());
    }
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call,
            Stmt::ret(Expr::bin(
                vlk_ir::ir::BinOp::Sub,
                Expr::reg(7, 64),
                Expr::reg(6, 64),
            )),
        ],
    );
    ir.declaration.params = [(7, "left"), (6, "right")]
        .into_iter()
        .map(|(index, name)| Param {
            index,
            name: name.to_owned(),
            ty: CType::U64,
        })
        .collect();
    let outcome = vlk_eval::eval::run(
        &ir,
        &vlk_eval::eval::Setup {
            seed: 1,
            convention: vlk_eval::eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[(7, 0x31), (6, 0x17)],
            memory: &[],
            step_limit: 100,
        },
    );
    assert_eq!(
        outcome,
        vlk_eval::eval::Outcome::Return {
            value: 0x17u64.wrapping_sub(0x31),
            calls: vec![vlk_eval::eval::Call {
                target: Some(0x1000),
                arguments: vec![0x31, 0x17]
            }],
            memory: Default::default(),
        }
    );
    let text = crate::render::render(&ir, &[], &Default::default(), &[]);
    let mut previous = 0;
    for expected in [
        "call_values[0] = left;",
        "call_values[1] = right;",
        "sub_1000(left, right);",
        "right = call_values[0];",
        "left = call_values[1];",
    ] {
        let at = text
            .find(expected)
            .unwrap_or_else(|| panic!("{expected}: {text}"));
        assert!(at >= previous, "{text}");
        previous = at;
    }
    assert_eq!(text.matches("sub_1000(left, right)").count(), 1, "{text}");
}

#[test]
fn a_float_register_holds_the_call_value_only_when_the_callee_is_known_to_return_a_float() {
    let double = || CType::Named("double".to_owned());
    let unresolved = "/* unresolved call signature */ ((double (*)())strtod)()";
    let v1_strtod = format!("v1 = {unresolved}");
    let v2_strtod = format!("v2 = {unresolved};");
    for (name, callee, integer_output, recorded, analysed, expected, absent) in [
        (
            "a recorded return type picks the float output over the integer one",
            "strtod",
            true,
            true,
            false,
            vec![v2_strtod.as_str()],
            vec![v1_strtod.as_str()],
        ),
        (
            "a library name alone does not",
            "strtod",
            true,
            false,
            false,
            vec!["also returned by the call", "#include <stdlib.h>"],
            vec![v2_strtod.as_str(), "uint64_t strtod();"],
        ),
        (
            "nothing is known about the callee",
            "twice",
            false,
            false,
            false,
            vec!["also returned by the call"],
            vec![],
        ),
        (
            "an analysis found that the callee returns a float",
            "twice",
            false,
            false,
            true,
            vec!["double twice();", "double v1 = twice();"],
            vec!["also returned by the call"],
        ),
    ] {
        let float = VARIABLE_BASE + u16::from(integer_output);
        let mut call = call(0x1000, vec![]);
        if let StmtKind::Call(Call { outputs, .. }) = &mut call.kind {
            *outputs = vec![output(vlk_arch::arch::x86::XMM0, float, 64)];
            if integer_output {
                outputs.insert(0, output(0, VARIABLE_BASE, 64));
            }
        }
        let mut ir =
            FunctionIr::single_block(Isa::X86_64, vec![call, Stmt::ret(Expr::reg(float, 64))]);
        ir.declaration.ret_type = double();
        if analysed {
            ir.callee_mut(0x1000).float_return = Some(double());
        }
        let mut symbols = crate::render::Symbols {
            functions: FxHashMap::from_iter([(0x1000, callee.to_owned())]),
            ..Default::default()
        };
        if recorded {
            symbols.function_returns = FxHashMap::from_iter([(0x1000, double())]);
        }
        let text = crate::render::render(&ir, &[], &symbols, &[]);
        for expected in expected {
            assert!(text.contains(expected), "{name}: {expected}: {text}");
        }
        for absent in absent {
            assert!(!text.contains(absent), "{name}: {absent}: {text}");
        }
    }
}

#[test]
fn trailing_arguments_the_caller_left_unset_are_not_passed() {
    let unset = || Expr::Apply {
        op: vlk_ir::ir::Operation::Undefined,
        args: Vec::new(),
    };
    let render = |args: Vec<Expr>| {
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![call(0x1000, args), Stmt::ret(Expr::number(0))],
        );
        crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
    };
    let text = render(vec![Expr::number(7), unset(), unset()]);
    assert!(text.contains("sub_1000(7);"), "{text}");
    // One before a set argument holds its place.
    let text = render(vec![unset(), Expr::number(7)]);
    assert!(text.contains("sub_1000(0 /* undefined */, 7);"), "{text}");
}

#[test]
fn an_argument_nothing_declares_keeps_the_sign_the_machine_code_extends() {
    let render = |arg: Expr| {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![call(0x1000, vec![arg]), Stmt::ret(Expr::number(0))],
        );
        ir.declaration.params = vec![Param {
            index: 7,
            name: "a0".to_owned(),
            ty: CType::I32,
        }];
        crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
    };
    let low = || Expr::reg(7, 32);
    let text = render(Expr::SignExtend {
        value: Box::new(low()),
        width: 4,
    });
    assert!(text.contains("sub_1000((int64_t)a0);"), "{text}");
    // A constant without a sign needs no more bits than it has.
    let text = render(Expr::number(7));
    assert!(text.contains("sub_1000(7);"), "{text}");
}

#[test]
fn a_parameter_named_after_a_register_the_call_writes_keeps_its_own_value() {
    use vlk_arch::arch::x86::XMM0;
    for (name, parameter, register, argument, outputs, preserved, returned, expected, absent) in [
        (
            "the source of a preserved output",
            "rdx",
            2,
            false,
            Some(vec![output(2, VARIABLE_BASE, 64)]),
            true,
            VARIABLE_BASE,
            &["uint64_t v2;", "v1 = v2;"][..],
            &["call_values[0] = rdx;"][..],
        ),
        (
            "a fresh physical destination",
            "xmm0",
            XMM0,
            true,
            Some(vec![output(XMM0, XMM0, 64)]),
            false,
            XMM0,
            &["uint64_t v1;", "sub_1000(xmm0);", "return v1;"],
            &["xmm0 =", "return xmm0;"],
        ),
        (
            "a canonical general register destination",
            "rdx",
            2,
            true,
            None,
            false,
            2,
            &["uint64_t v2;", "sub_1000(rdx);", "return v2;"],
            &["rdx =", "uint64_t rdx;"],
        ),
    ] {
        let args = if argument {
            vec![Expr::reg(7, 64)]
        } else {
            vec![]
        };
        let mut call = call(0x1000, args);
        if let StmtKind::Call(Call {
            outputs: written,
            clobbers,
            ..
        }) = &mut call.kind
        {
            if let Some(outputs) = outputs {
                *written = outputs;
            }
            if preserved {
                *clobbers = Some(vlk_types::types::Registers::default());
            }
        }
        assert!(
            call.call_outputs()
                .iter()
                .any(|output| output.register == register),
            "{name}"
        );
        let mut ir =
            FunctionIr::single_block(Isa::X86_64, vec![call, Stmt::ret(Expr::reg(returned, 64))]);
        ir.declaration.params = vec![Param {
            index: 7,
            name: parameter.to_owned(),
            ty: CType::U64,
        }];
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        for expected in expected {
            assert!(text.contains(expected), "{name}: {expected}: {text}");
        }
        for absent in absent {
            assert!(!text.contains(absent), "{name}: {absent}: {text}");
        }
    }
}

#[test]
fn narrow_call_outputs_keep_truncation_when_returned_as_u64() {
    let make = |width| {
        let mut call = call(0x1000, vec![]);
        if let StmtKind::Call(Call { outputs, .. }) = &mut call.kind {
            *outputs = vec![output(0, VARIABLE_BASE, width)];
        }
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![call, Stmt::ret(Expr::reg(VARIABLE_BASE, width))],
        );
        ir.declaration.ret_type = CType::U64;
        ir
    };
    let (narrow, wide) = (make(32), make(64));
    let mut observed_high = false;
    for seed in 0..4 {
        let setup = vlk_eval::eval::Setup {
            seed,
            convention: vlk_eval::eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[],
            memory: &[],
            step_limit: 100,
        };
        let vlk_eval::eval::Outcome::Return {
            value: narrow_value,
            ..
        } = vlk_eval::eval::run(&narrow, &setup)
        else {
            panic!("narrow call must return");
        };
        let vlk_eval::eval::Outcome::Return {
            value: wide_value, ..
        } = vlk_eval::eval::run(&wide, &setup)
        else {
            panic!("wide call must return");
        };
        observed_high |= wide_value > u64::from(u32::MAX);
        assert_eq!(narrow_value, wide_value & u64::from(u32::MAX));
    }
    assert!(observed_high);
    let text = crate::render::render(&narrow, &[], &Default::default(), &[]);
    assert!(text.contains("return (uint32_t)sub_1000();"), "{text}");
    assert!(!text.contains(" v1;"), "{text}");
    assert!(!text.contains("return sub_1000();"), "{text}");
}

#[test]
fn full_width_self_copies_disappear_but_narrow_copies_keep_their_effect() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE,
                    width: 64,
                },
                Expr::reg(7, 64),
            ),
            Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE,
                    width: 64,
                },
                Expr::reg(VARIABLE_BASE, 64),
            ),
            Stmt::assign(
                RegRef {
                    index: VARIABLE_BASE,
                    width: 32,
                },
                Expr::reg(VARIABLE_BASE, 32),
            ),
            Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
        ],
    );
    ir.declaration.params = vec![Param {
        index: 7,
        name: "input".to_owned(),
        ty: CType::U64,
    }];
    ir.declaration.ret_type = CType::U64;
    let result = vlk_eval::eval::run(
        &ir,
        &vlk_eval::eval::Setup {
            seed: 1,
            convention: vlk_eval::eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[(7, 0x1_0000_0005)],
            memory: &[],
            step_limit: 100,
        },
    );
    assert_eq!(
        result,
        vlk_eval::eval::Outcome::Return {
            value: 5,
            calls: vec![],
            memory: Default::default()
        }
    );
    let text = crate::render::render(&ir, &[], &Default::default(), &[]);
    assert!(!text.contains("result = result;"), "{text}");
    assert!(text.contains("result = (uint32_t)result;"), "{text}");
}

#[test]
fn copies_of_one_call_share_the_results_that_are_read() {
    for (at, argument, shared) in [(0x20, 1, false), (0x10, 2, true), (0x10, 1, true)] {
        let mut first = call(0x1000, vec![Expr::number(1)]);
        if let StmtKind::Call(Call { outputs, .. }) = &mut first.kind {
            *outputs = vec![output(2, 2, 64)];
        }
        first.at = Some(0x10);
        let mut second = first.clone().with_origin(Some(at));
        if let StmtKind::Call(Call { args, .. }) = &mut second.kind {
            *args = Some(vec![Expr::number(argument)]);
        }
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                first,
                Stmt::store(Expr::number(0x10000), Expr::reg(2, 64), 8),
                second,
                Stmt::ret(Expr::number(0)),
            ],
        );
        let outputs =
            super::Outputs::new(&ir, &[], None, &mut crate::render::names::Names::default());
        let first = &ir.code.blocks[0].stmts[0];
        let second = &ir.code.blocks[0].stmts[2];
        assert!(outputs.used(first, &first.call_outputs()[0]));
        assert_eq!(outputs.used(second, &second.call_outputs()[0]), shared);
        assert_eq!(first.call_outputs().len(), 1);
        assert_eq!(second.call_outputs().len(), 1);
    }
}

#[test]
fn a_call_that_stands_for_two_gives_only_the_results_that_are_read() {
    // if (a0) sub_3000(); then on either path *0x5000 = sub_1000(); return 0;
    let ends = |at| {
        let mut call = call(0x1000, vec![]).with_origin(Some(at));
        if let StmtKind::Call(Call { outputs, .. }) = &mut call.kind {
            *outputs = vec![output(0, 0, 64), output(2, 2, 64), output(1, 1, 64)];
        }
        [
            call,
            Stmt::store(Expr::number(0x5000), Expr::reg(0, 64), 8).with_origin(Some(at + 1)),
            Stmt::ret(Expr::number(0)).with_origin(Some(at + 2)),
        ]
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::brif(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(7, 64),
                Expr::number(0),
                0x20,
            )
            .with_origin(Some(0)),
        ],
    );
    let mut taken = vec![call(0x3000, vec![]).with_origin(Some(0x10))];
    taken.extend(ends(0x11));
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x10,
        stmts: taken,
    });
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x20,
        stmts: ends(0x20).to_vec(),
    });
    let text = crate::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("= sub_1000();"), "{text}");
    assert!(!text.contains("also returned by the call"), "{text}");
}

#[test]
fn canonical_physical_outputs_keep_definitions_without_identity_moves() {
    for width in [32, 64] {
        let mut call = call(0x1000, vec![]);
        if let StmtKind::Call(Call { outputs, .. }) = &mut call.kind {
            *outputs = vec![output(2, 2, width)];
        }
        let ir = FunctionIr::single_block(Isa::X86_64, vec![call, Stmt::ret(Expr::reg(2, 64))]);
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        let body = crate::render::unit::body(&text);
        assert_eq!(body.matches("sub_1000()").count(), 1, "{text}");
        assert_eq!(text.contains("call_values"), width == 32, "{text}");
        if width == 32 {
            assert!(text.contains("v1 = (uint32_t)call_values[0];"), "{text}");
        }
        assert_eq!(
            ir.code.blocks[0].stmts[0].call_outputs(),
            &[output(2, 2, width)]
        );
    }
}

#[test]
fn projected_call_returns_keep_low_bits_and_natural_signed_return_widths() {
    for ty in [CType::I32, CType::U32, CType::I64, CType::U64] {
        let mut call = call(0x1000, vec![]);
        if let StmtKind::Call(Call { outputs, .. }) = &mut call.kind {
            *outputs = vec![output(0, VARIABLE_BASE, 32)];
        }
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![call, Stmt::ret(Expr::reg(VARIABLE_BASE, 32))],
        );
        ir.declaration.ret_type = ty.clone();
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        let narrow_return = ty.integer().unwrap().0 == 32;
        assert!(
            text.contains(if narrow_return {
                "return sub_1000();"
            } else {
                "return (uint32_t)sub_1000();"
            }),
            "{text}"
        );
        let mut wide = ir.clone();
        wide.code.blocks[0].stmts[0].call_outputs_mut()[0]
            .dest
            .width = 64;
        wide.code.blocks[0].stmts[1] = Stmt::ret(Expr::reg(VARIABLE_BASE, 64));
        let mut signs = [false; 2];
        for seed in 0..64 {
            let setup = vlk_eval::eval::Setup {
                seed,
                convention: vlk_eval::eval::Convention {
                    arguments: &[],
                    clobbered: &[],
                },
                registers: &[],
                memory: &[],
                step_limit: 100,
            };
            let vlk_eval::eval::Outcome::Return { value, .. } = vlk_eval::eval::run(&ir, &setup)
            else {
                panic!("projected call must return");
            };
            let vlk_eval::eval::Outcome::Return { value: raw, .. } =
                vlk_eval::eval::run(&wide, &setup)
            else {
                panic!("wide call must return");
            };
            signs[((raw as u32) >> 31) as usize] = true;
            assert_eq!(value, u64::from(raw as u32));
        }
        assert_eq!(signs, [true, true]);
        ir.code.blocks[0].stmts[1] = Stmt::ret(Expr::reg(VARIABLE_BASE, 64));
        ir.declaration.ret_type = CType::U64;
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        assert!(text.contains("return (uint32_t)sub_1000();"), "{text}");
        assert!(!text.contains("return sub_1000();"), "{text}");
    }
}

#[test]
fn a_callee_an_analysis_knows_returns_nothing_gives_no_result() {
    // return f(a0); where the definition of f returns nothing.
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call(0x1000, vec![Expr::reg(7, 64)]),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    let callee = ir.callee_mut(0x1000);
    callee.arguments = Some(vec![CType::U64]);
    callee.returns = Some(CType::Void);
    let text = crate::render::render(&ir, &[], &Default::default(), &[]);
    assert!(!text.contains("return sub_1000("), "{text}");
    assert!(text.contains("\n    sub_1000("), "{text}");
}

#[test]
fn a_narrow_call_result_returned_from_several_sites_is_returned_directly() {
    // if (a0) return sub_1000(); return sub_2000(); with each result
    // returned in the one variable, as an 8- or 16-bit integer.
    for bytes in [1, 2] {
        let mut first = call(0x1000, vec![]);
        let mut second = call(0x2000, vec![]);
        for call in [&mut first, &mut second] {
            if let StmtKind::Call(Call { outputs, .. }) = &mut call.kind {
                *outputs = vec![output(0, VARIABLE_BASE, 64)];
            }
        }
        let ret = || Stmt::ret(Expr::reg(VARIABLE_BASE, 64));
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::brif(
                vlk_ir::ir::Cond::Ne,
                Expr::reg(7, 64),
                Expr::number(0),
                0x20,
            )],
        );
        ir.code.blocks.push(vlk_ir::ir::Block {
            start: 0x10,
            stmts: vec![first, ret()],
        });
        ir.code.blocks.push(vlk_ir::ir::Block {
            start: 0x20,
            stmts: vec![second, ret()],
        });
        ir.declaration.ret_type = CType::int(bytes, false);
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        assert!(text.contains("return sub_1000();"), "{text}");
        assert!(text.contains("return sub_2000();"), "{text}");
    }
}

/// `if (sub_1000() == 0) return 1; return 0;` with the result kept in a
/// byte and tested only against zero.
fn byte_result_tested_against_zero(symbols: &crate::render::Symbols) -> String {
    let mut first = call(0x1000, vec![]);
    if let StmtKind::Call(Call { outputs, .. }) = &mut first.kind {
        *outputs = vec![output(0, VARIABLE_BASE, 64)];
    }
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            first,
            Stmt::brif(
                vlk_ir::ir::Cond::Eq,
                Expr::bin(
                    vlk_ir::ir::BinOp::And,
                    Expr::reg(VARIABLE_BASE, 64),
                    Expr::number(0xff),
                ),
                Expr::number(0),
                0x20,
            ),
        ],
    );
    let ret = |value| Stmt::ret(Expr::number(value));
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x10,
        stmts: vec![ret(0)],
    });
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 0x20,
        stmts: vec![ret(1)],
    });
    ir.declaration.ret_type = CType::I32;
    crate::render::render(&ir, &[], symbols, &[])
}

#[test]
fn a_byte_result_tested_against_zero_takes_no_cast() {
    let symbols = crate::render::Symbols {
        function_returns: FxHashMap::from_iter([(0x1000, CType::int(1, true))]),
        ..crate::render::Symbols::default()
    };
    let text = byte_result_tested_against_zero(&symbols);
    assert!(text.contains("if (sub_1000() == 0)"), "{text}");
}

#[test]
fn a_byte_result_of_a_wider_callee_keeps_its_variable() {
    let text = byte_result_tested_against_zero(&crate::render::Symbols::default());
    assert!(text.contains("uint8_t v1 = sub_1000();"), "{text}");
    assert!(!text.contains("(uint8_t)"), "{text}");
}

/// How many nodes are printed for `length` tests, each nested in the `else` of the one
/// before it, of the low byte of a call that has to stay a statement of its own.
fn nodes_printed_for_a_chain(length: u64) -> usize {
    use vlk_ir::ir::{BinOp, Block, Cond};
    let (missed, taken, end) = (length * 0x10, 0x1000, 0x2000);
    let mut blocks = Vec::new();
    for at in 0..length {
        let result = VARIABLE_BASE + at as u16;
        let mut first = call(0x3000, vec![]);
        if let StmtKind::Call(Call { outputs, .. }) = &mut first.kind {
            *outputs = vec![output(0, result, 64)];
        }
        let byte = Expr::bin(BinOp::And, Expr::reg(result, 64), Expr::number(0xff));
        let test = Stmt::brif(Cond::Eq, byte, Expr::number(0), taken + at * 0x10);
        blocks.push(Block {
            start: at * 0x10,
            stmts: vec![first, test],
        });
    }
    let store = |value| Stmt::store(Expr::address(0x8000), Expr::number(value), 4);
    blocks.push(Block {
        start: missed,
        stmts: vec![store(length), Stmt::branch(end)],
    });
    blocks.extend((0..length).map(|at| Block {
        start: taken + at * 0x10,
        stmts: vec![store(at), Stmt::branch(end)],
    }));
    // Too long to stand in each branch in place of a jump there.
    let mut after: Vec<Stmt> = (0..20).map(store).collect();
    after.push(Stmt::ret(Expr::number(0)));
    blocks.push(Block {
        start: end,
        stmts: after,
    });
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![]);
    ir.code.blocks = blocks;
    let printed = &crate::render::body::PRINTED;
    printed.set(0);
    let text = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
    assert_eq!(text.matches("} else {").count() as u64, length, "{text}");
    assert_eq!(
        text.matches("= sub_3000();").count() as u64,
        length,
        "{text}"
    );
    printed.get()
}

#[test]
fn a_call_refused_in_a_test_does_not_print_its_branches_twice() {
    let [ten, twenty, forty] = [10, 20, 40].map(nodes_printed_for_a_chain);
    assert_eq!(forty - twenty, 2 * (twenty - ten));
}

#[test]
fn a_value_a_format_reads_is_passed_as_the_type_of_its_conversion() {
    const FORMAT: u64 = 0x2000;
    let symbols = crate::render::Symbols {
        functions: FxHashMap::from_iter([(0x1000, "printf".to_owned())]),
        ..Default::default()
    };
    let render = |format: &str, arg: Expr| {
        let references = [Reference {
            addr: FORMAT,
            section: ".rodata".to_owned(),
            text: Some(format.to_owned()),
            pointer: None,
            guid: None,
        }];
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                call(0x1000, vec![Expr::address(FORMAT), arg]),
                Stmt::ret(Expr::number(0)),
            ],
        );
        let param = |index: u16, name: &str, ty: CType| Param {
            index,
            name: name.to_owned(),
            ty,
        };
        ir.declaration.params = vec![param(7, "a0", CType::I32), param(6, "a1", CType::I64)];
        crate::render::render(&ir, &references, &symbols, &[])
    };
    let extended = || Expr::SignExtend {
        value: Box::new(Expr::reg(7, 32)),
        width: 4,
    };
    let wide = || Expr::reg(6, 64);
    for (format, arg, printed) in [
        ("%ld", extended(), "(long)a0"),
        ("%llx", extended(), "(unsigned long long)a0"),
        ("%zd", extended(), "(int64_t)a0"),
        ("%d", extended(), "a0"),
        ("%d", wide(), "(int32_t)a1"),
        ("%ld", wide(), "a1"),
        ("%p", wide(), "(void *)a1"),
        ("%s", wide(), "(const char *)a1"),
    ] {
        let text = render(format, arg);
        let expected = format!("printf(\"{format}\", {printed});");
        assert!(text.contains(&expected), "{expected} in {text}");
    }
}

#[test]
fn an_unsigned_argument_a_callee_reads_whole_is_passed_whole() {
    let render_param = |ty: CType, wide: bool, arg: Expr| {
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![call(0x1000, vec![arg]), Stmt::ret(Expr::number(0))],
        );
        ir.declaration.params = vec![Param {
            index: 0,
            name: "a0".to_owned(),
            ty,
        }];
        if wide {
            ir.callee_mut(0x1000).wide.insert(0);
        }
        crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
    };
    let render = |wide, arg| render_param(CType::U32, wide, arg);
    let low = || {
        Expr::bin(
            vlk_ir::ir::BinOp::And,
            Expr::reg(0, 64),
            Expr::number(0xffff_ffff),
        )
    };
    let text = render(true, low());
    assert!(text.contains("sub_1000((uint64_t)a0);"), "{text}");
    for (ty, arg, expected) in [
        (CType::U32, low(), "sub_1000(a0);"),
        (CType::I32, low(), "sub_1000(a0);"),
        (CType::I32, Expr::reg(0, 32), "sub_1000(a0);"),
        (CType::I64, low(), "sub_1000(a0 & 0xffffffff);"),
    ] {
        let text = render_param(ty, false, arg);
        assert!(text.contains(expected), "{text}");
    }
    let text = render(true, Expr::number(7));
    assert!(text.contains("sub_1000(7);"), "{text}");
}

#[test]
fn an_argument_is_computed_in_the_width_its_recovered_parameter_holds() {
    let less = Expr::bin(vlk_ir::ir::BinOp::Sub, Expr::reg(0, 32), Expr::number(1));
    for (ty, expected) in [
        (CType::I32, "sub_1000((uint32_t)a0 - 1);"),
        (CType::I64, "sub_1000((uint64_t)(uint32_t)a0 - 1);"),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![call(0x1000, vec![less.clone()]), Stmt::ret(Expr::number(0))],
        );
        ir.declaration.params = vec![Param {
            index: 0,
            name: "a0".to_owned(),
            ty: CType::I32,
        }];
        ir.callee_mut(0x1000).arguments = Some(vec![ty]);
        let text = crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[]);
        assert!(text.contains(expected), "{text}");
    }
}

#[test]
fn an_undeclared_callee_returns_one_register_unless_a_call_takes_two_as_one_value() {
    for (isa, convention, width, expected) in [
        (Isa::Arm32, Convention::Aapcs32, 32, "uint32_t sub_1000("),
        (Isa::Arm32, Convention::Aapcs32, 64, "uint64_t sub_1000("),
        (Isa::Mips32, Convention::O32, 32, "uint32_t sub_1000("),
        (Isa::I386, Convention::Cdecl, 32, "uint32_t sub_1000("),
        (Isa::X86_64, Convention::SysV, 32, "uint64_t sub_1000("),
        (Isa::X86_64, Convention::SysV, 64, "uint64_t sub_1000("),
    ] {
        let mut call = call(0x1000, vec![]);
        if let StmtKind::Call(Call {
            outputs,
            convention: called,
            ..
        }) = &mut call.kind
        {
            *outputs = vec![output(0, VARIABLE_BASE, width)];
            *called = convention;
        }
        let result = Stmt::ret(Expr::reg(VARIABLE_BASE, width));
        let mut ir = FunctionIr::single_block(isa, vec![call, result]);
        ir.declaration.convention = convention;
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        assert!(text.contains(expected), "{isa} {width}: {text}");
    }
}

#[test]
fn a_callee_that_returns_the_bits_of_a_float_is_declared_to_return_it() {
    let mut call = call(0x1000, vec![]);
    if let StmtKind::Call(Call {
        outputs,
        convention,
        ..
    }) = &mut call.kind
    {
        *outputs = vec![output(0, VARIABLE_BASE, 64)];
        *convention = Convention::Aapcs32;
    }
    let result = Stmt::ret(Expr::reg(VARIABLE_BASE, 64));
    let mut ir = FunctionIr::single_block(Isa::Arm32, vec![call, result]);
    ir.declaration.convention = Convention::Aapcs32;
    ir.callee_mut(0x1000).float_bits = Some(vlk_ir::ir::FloatBits {
        arguments: Vec::new(),
        result: Some(vlk_types::types::Precision::Double),
    });
    let text = crate::render::render(&ir, &[], &Default::default(), &[]);
    assert!(text.contains("double sub_1000("), "{text}");
    assert!(text.contains(".value = sub_1000()"), "{text}");
}

#[test]
fn a_selector_is_noted_only_where_the_register_holds_no_parameter() {
    let send = || call(0x1000, vec![Expr::reg(0, 64), Expr::reg(1, 64)]);
    let selector = Expr::Load {
        addr: Box::new(Expr::number(0x4000)),
        width: 8,
        signed: false,
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            send(),
            Stmt::assign(
                RegRef {
                    index: 1,
                    width: 64,
                },
                selector,
            ),
            send(),
            Stmt::ret(Expr::number(0)),
        ],
    );
    ir.declaration.params = [0, 1]
        .map(|index| Param {
            index,
            name: format!("a{index}"),
            ty: CType::U64,
        })
        .to_vec();
    let symbols = crate::render::Symbols {
        functions: FxHashMap::from_iter([(0x1000, "objc_msgSend".to_owned())]),
        objc_selectors: FxHashMap::from_iter([(0x4000, "count".to_owned())]),
        ..Default::default()
    };
    let text = crate::render::render(&ir, &[], &symbols, &[]);
    assert!(text.contains("objc_msgSend(a0, a1);"), "{text}");
    assert!(
        text.contains("objc_msgSend(a0, v1 /* @selector(count) */);"),
        "{text}"
    );
}

#[test]
fn a_call_of_a_function_that_returns_a_word_has_zeros_above_it() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![call(0x1000, vec![]), Stmt::ret(Expr::reg(0, 64))],
    );
    ir.declaration.ret_type = CType::U64;
    for (word, returned) in [
        (false, "return sub_1000();"),
        (true, "return (uint32_t)sub_1000();"),
    ] {
        ir.callee_mut(0x1000).word = word;
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        assert!(text.contains(returned), "{text}");
    }
}
