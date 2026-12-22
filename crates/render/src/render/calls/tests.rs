use rustc_hash::FxHashMap;

use vlk_analysis::analysis::refs::Reference;
use vlk_base::target::Isa;
use vlk_ir::ir::{Expr, FunctionIr, RegRef, Stmt, VARIABLE_BASE};
use vlk_types::types::{CType, Convention, Param};

#[test]
fn void_call_outputs_keep_identity_values_and_define_other_destinations() {
    for dest in [VARIABLE_BASE, 0] {
        for width in [32, 64] {
            for preserved in [false, true] {
                let mut call = call(0x1000, vec![]);
                if let Stmt::Call {
                    outputs, clobbers, ..
                } = &mut call
                {
                    *outputs = vec![output(0, dest, width)];
                    if preserved {
                        *clobbers = Some(vlk_types::types::Registers::default());
                    }
                }
                let ir = FunctionIr::single_block(
                    Isa::X86_64,
                    vec![
                        call,
                        Stmt::Ret {
                            value: Expr::reg(dest, width),
                            at: None,
                        },
                    ],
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

#[test]
fn shared_snapshot_declaration_uses_only_final_blocks() {
    let outputs = super::Outputs {
        temporary: "call_values".into(),
        snapshot_sizes: std::cell::RefCell::new([2, 3, 9].into_iter().collect()),
        ..Default::default()
    };
    let single = "    {\n        uint64_t call_values[2];\n        call_values[0] = left;\n    }\n";
    let mut body = single.to_owned();
    assert_eq!(outputs.shared_declaration(&mut body), None);
    assert_eq!(body, single);
    body.push_str(
        "    {\n        uint64_t call_values[3];\n        right = call_values[2];\n    }\n",
    );
    assert_eq!(
        outputs.shared_declaration(&mut body).as_deref(),
        Some("uint64_t call_values[3];\n")
    );
    assert_eq!(
        body,
        "    {\n        call_values[0] = left;\n    }\n    {\n        right = call_values[2];\n    }\n"
    );
}

fn call(target: u64, args: Vec<Expr>) -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(target),
        through: None,
        convention: Convention::SysV,
        args: Some(args),
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::SysV,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    }
}

/// `v1 = f(a0);` then `reader` reading `v1` once, in a function returning `ret`.
fn read_once_by(reader: Stmt, ret: CType) -> String {
    let mut stmts = vec![
        call(0x1000, vec![Expr::reg(7, 64)]),
        Stmt::Assign {
            dest: RegRef {
                index: VARIABLE_BASE,
                width: 64,
            },
            value: Expr::reg(0, 64),
            at: None,
        },
        reader,
    ];
    if !matches!(stmts[2], Stmt::Ret { .. }) {
        stmts.push(Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        });
    }
    let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
    ir.ret_type = ret;
    ir.params = vec![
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
    vlk_analysis::ssa::take_results_directly(&mut ir);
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
            call(0x2000, vec![variable(), Expr::Const(1)]),
            CType::U64,
            "sub_2000(((int64_t)(sub_1000(a0))), 1);",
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
            Stmt::Store {
                addr: Expr::reg(6, 64),
                value: variable(),
                width: 4,
                at: None,
            },
            CType::I64,
            " = sub_1000(a0);",
            None,
        ),
        (
            "a return of the low half, which converts it",
            Stmt::Ret {
                value: Expr::bin(vlk_ir::ir::BinOp::And, variable(), Expr::Const(0xffff_ffff)),
                at: None,
            },
            CType::I32,
            "return sub_1000(a0);",
            None,
        ),
        (
            "a shift, which computes at the type of its operand",
            Stmt::Ret {
                value: Expr::bin(vlk_ir::ir::BinOp::Sar, variable(), Expr::Const(3)),
                at: None,
            },
            CType::I64,
            "(int64_t)(sub_1000(a0))",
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
    if let Stmt::Call { outputs, .. } = &mut call {
        *outputs = vec![output(2, second, 32), output(0, first, 64)];
    }
    let ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call,
            Stmt::Ret {
                value: Expr::bin(
                    vlk_ir::ir::BinOp::Add,
                    Expr::reg(first, 64),
                    Expr::reg(second, 64),
                ),
                at: None,
            },
        ],
    );
    let text = crate::render::render(&ir, &[], &Default::default(), &[]);
    for expected in [
        " v1 =",
        "uint64_t v3;",
        "v1 = sub_1000();",
        "v2 = (uint32_t)(v3); /* also returned by the call */",
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
    assert!(!text.contains("return sub_1000()"), "{text}");
    let body = crate::render::Prelude::default().extract(&text);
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
    wide.blocks[0].stmts[0].call_outputs_mut()[0].dest.width = 64;
    let wide_state = vlk_eval::eval::registers_after(&wide, &setup).expect("wide call must return");
    assert!(wide_state[&second] > u64::from(u32::MAX));
    assert_eq!(state[&second], wide_state[&second] & u64::from(u32::MAX));
    assert_eq!(state[&first], wide_state[&first]);
}

#[test]
fn preserved_output_swaps_snapshot_every_source_before_destination_writes() {
    let mut call = call(0x1000, vec![Expr::reg(7, 64), Expr::reg(6, 64)]);
    if let Stmt::Call {
        outputs, clobbers, ..
    } = &mut call
    {
        *outputs = vec![output(7, 6, 64), output(6, 7, 64)];
        *clobbers = Some(vlk_types::types::Registers::default());
    }
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call,
            Stmt::Ret {
                value: Expr::bin(vlk_ir::ir::BinOp::Sub, Expr::reg(7, 64), Expr::reg(6, 64)),
                at: None,
            },
        ],
    );
    ir.params = [(7, "left"), (6, "right")]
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
        if let Stmt::Call { outputs, .. } = &mut call {
            *outputs = vec![output(vlk_arch::arch::x86::XMM0, float, 64)];
            if integer_output {
                outputs.insert(0, output(0, VARIABLE_BASE, 64));
            }
        }
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                call,
                Stmt::Ret {
                    value: Expr::reg(float, 64),
                    at: None,
                },
            ],
        );
        ir.ret_type = double();
        if analysed {
            ir.callee_float_returns.insert(0x1000, double());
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
            vec![
                call(0x1000, args),
                Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                },
            ],
        );
        crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
    };
    let text = render(vec![Expr::Const(7), unset(), unset()]);
    assert!(text.contains("sub_1000(7);"), "{text}");
    // One before a set argument holds its place.
    let text = render(vec![unset(), Expr::Const(7)]);
    assert!(text.contains("sub_1000(0 /* undefined */, 7);"), "{text}");
}

#[test]
fn an_argument_nothing_declares_keeps_the_sign_the_machine_code_extends() {
    let render = |arg: Expr| {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                call(0x1000, vec![arg]),
                Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                },
            ],
        );
        ir.params = vec![Param {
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
    let text = render(Expr::Const(7));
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
        if let Stmt::Call {
            outputs: written,
            clobbers,
            ..
        } = &mut call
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
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                call,
                Stmt::Ret {
                    value: Expr::reg(returned, 64),
                    at: None,
                },
            ],
        );
        ir.params = vec![Param {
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
        if let Stmt::Call { outputs, .. } = &mut call {
            *outputs = vec![output(0, VARIABLE_BASE, width)];
        }
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                call,
                Stmt::Ret {
                    value: Expr::reg(VARIABLE_BASE, width),
                    at: None,
                },
            ],
        );
        ir.ret_type = CType::U64;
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
    assert!(text.contains("return (uint32_t)(sub_1000());"), "{text}");
    assert!(!text.contains(" v1;"), "{text}");
    assert!(!text.contains("return sub_1000();"), "{text}");
}

#[test]
fn full_width_self_copies_disappear_but_narrow_copies_keep_their_effect() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Assign {
                dest: RegRef {
                    index: VARIABLE_BASE,
                    width: 64,
                },
                value: Expr::reg(7, 64),
                at: None,
            },
            Stmt::Assign {
                dest: RegRef {
                    index: VARIABLE_BASE,
                    width: 64,
                },
                value: Expr::reg(VARIABLE_BASE, 64),
                at: None,
            },
            Stmt::Assign {
                dest: RegRef {
                    index: VARIABLE_BASE,
                    width: 32,
                },
                value: Expr::reg(VARIABLE_BASE, 32),
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(VARIABLE_BASE, 64),
                at: None,
            },
        ],
    );
    ir.params = vec![Param {
        index: 7,
        name: "input".to_owned(),
        ty: CType::U64,
    }];
    ir.ret_type = CType::U64;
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
fn distinct_call_contents_do_not_share_live_outputs() {
    for (target, argument, shared) in [(0x2000, 1, false), (0x1000, 2, false), (0x1000, 1, true)] {
        let mut first = call(0x1000, vec![Expr::Const(1)]);
        if let Stmt::Call { outputs, .. } = &mut first {
            *outputs = vec![output(2, 2, 64)];
        }
        let mut second = first.clone();
        if let Stmt::Call {
            target: called,
            args,
            ..
        } = &mut second
        {
            *called = Some(target);
            *args = Some(vec![Expr::Const(argument)]);
        }
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                first,
                Stmt::Store {
                    addr: Expr::Const(0x10000),
                    value: Expr::reg(2, 64),
                    width: 8,
                    at: None,
                },
                second,
                Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                },
            ],
        );
        let outputs = super::Outputs::new(&ir, &[], &mut crate::render::names::Names::default());
        let first = &ir.blocks[0].stmts[0];
        let second = &ir.blocks[0].stmts[2];
        assert!(outputs.used(first, &first.call_outputs()[0]));
        assert_eq!(outputs.used(second, &second.call_outputs()[0]), shared);
        assert_eq!(first.call_outputs().len(), 1);
        assert_eq!(second.call_outputs().len(), 1);
    }
}

#[test]
fn canonical_physical_outputs_keep_definitions_without_identity_moves() {
    for width in [32, 64] {
        let mut call = call(0x1000, vec![]);
        if let Stmt::Call { outputs, .. } = &mut call {
            *outputs = vec![output(2, 2, width)];
        }
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                call,
                Stmt::Ret {
                    value: Expr::reg(2, 64),
                    at: None,
                },
            ],
        );
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        let body = crate::render::Prelude::default().extract(&text);
        assert_eq!(body.matches("sub_1000()").count(), 1, "{text}");
        assert_eq!(text.contains("call_values"), width == 32, "{text}");
        if width == 32 {
            assert!(text.contains("v1 = (uint32_t)(call_values[0]);"), "{text}");
        }
        assert_eq!(ir.blocks[0].stmts[0].call_outputs(), &[output(2, 2, width)]);
    }
}

#[test]
fn projected_call_returns_keep_low_bits_and_natural_signed_return_widths() {
    for ty in [CType::I32, CType::U32, CType::I64, CType::U64] {
        let mut call = call(0x1000, vec![]);
        if let Stmt::Call { outputs, .. } = &mut call {
            *outputs = vec![output(0, VARIABLE_BASE, 32)];
        }
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                call,
                Stmt::Ret {
                    value: Expr::reg(VARIABLE_BASE, 32),
                    at: None,
                },
            ],
        );
        ir.ret_type = ty.clone();
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        let narrow_return = ty.integer().unwrap().0 == 32;
        assert!(
            text.contains(if narrow_return {
                "return sub_1000();"
            } else {
                "return (uint32_t)(sub_1000());"
            }),
            "{text}"
        );
        let mut wide = ir.clone();
        wide.blocks[0].stmts[0].call_outputs_mut()[0].dest.width = 64;
        wide.blocks[0].stmts[1] = Stmt::Ret {
            value: Expr::reg(VARIABLE_BASE, 64),
            at: None,
        };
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
        ir.blocks[0].stmts[1] = Stmt::Ret {
            value: Expr::reg(VARIABLE_BASE, 64),
            at: None,
        };
        ir.ret_type = CType::U64;
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        assert!(text.contains("return ((uint32_t)(sub_1000()));"), "{text}");
        assert!(!text.contains("return sub_1000();"), "{text}");
    }
}

#[test]
fn a_callee_an_analysis_knows_returns_nothing_gives_no_result() {
    // return f(a0); where the definition of f returns nothing.
    let ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            call(0x1000, vec![Expr::reg(7, 64)]),
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ],
    );
    let analysis = vlk_analysis::analysis::Analysis {
        import_parameters: Default::default(),
        unused_parameters: Default::default(),
        callee_parameters: [(0x1000, vec![CType::U64])].into(),
        callee_orders: Default::default(),
        callee_returns: [(0x1000, CType::Void)].into(),
        simplification: Default::default(),
        ir: ir.clone(),
        references: Vec::new(),
    };
    let symbols = crate::render::Symbols::default();
    let text = crate::render::function::render_with_symbols(
        &ir,
        &[],
        &crate::render::FunctionSymbols::new_with_analysis(&symbols, &analysis),
        &[],
    )
    .code;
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
            if let Stmt::Call { outputs, .. } = call {
                *outputs = vec![output(0, VARIABLE_BASE, 64)];
            }
        }
        let ret = || Stmt::Ret {
            value: Expr::reg(VARIABLE_BASE, 64),
            at: None,
        };
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::Brif {
                cond: vlk_ir::ir::Cond::Ne,
                lhs: Expr::reg(7, 64),
                rhs: Expr::Const(0),
                target: 0x20,
                at: None,
            }],
        );
        ir.blocks.push(vlk_ir::ir::Block {
            start: 0x10,
            stmts: vec![first, ret()],
        });
        ir.blocks.push(vlk_ir::ir::Block {
            start: 0x20,
            stmts: vec![second, ret()],
        });
        ir.ret_type = CType::int(bytes, false);
        let text = crate::render::render(&ir, &[], &Default::default(), &[]);
        assert!(text.contains("return sub_1000();"), "{text}");
        assert!(text.contains("return sub_2000();"), "{text}");
    }
}

/// `if (sub_1000() == 0) return 1; return 0;` with the result kept in a
/// byte and tested only against zero.
fn byte_result_tested_against_zero(symbols: &crate::render::Symbols) -> String {
    let mut first = call(0x1000, vec![]);
    if let Stmt::Call { outputs, .. } = &mut first {
        *outputs = vec![output(0, VARIABLE_BASE, 64)];
    }
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            first,
            Stmt::Brif {
                cond: vlk_ir::ir::Cond::Eq,
                lhs: Expr::bin(
                    vlk_ir::ir::BinOp::And,
                    Expr::reg(VARIABLE_BASE, 64),
                    Expr::Const(0xff),
                ),
                rhs: Expr::Const(0),
                target: 0x20,
                at: None,
            },
        ],
    );
    let ret = |value| Stmt::Ret {
        value: Expr::Const(value),
        at: None,
    };
    ir.blocks.push(vlk_ir::ir::Block {
        start: 0x10,
        stmts: vec![ret(0)],
    });
    ir.blocks.push(vlk_ir::ir::Block {
        start: 0x20,
        stmts: vec![ret(1)],
    });
    ir.ret_type = CType::I32;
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
                call(0x1000, vec![Expr::Const(FORMAT), arg]),
                Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                },
            ],
        );
        let param = |index: u16, name: &str, ty: CType| Param {
            index,
            name: name.to_owned(),
            ty,
        };
        ir.params = vec![param(7, "a0", CType::I32), param(6, "a1", CType::I64)];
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
    let render = |wide: bool, arg: Expr| {
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                call(0x1000, vec![arg]),
                Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                },
            ],
        );
        ir.params = vec![Param {
            index: 0,
            name: "a0".to_owned(),
            ty: CType::U32,
        }];
        if wide {
            ir.wide_parameters.insert((0x1000, 0));
        }
        crate::render::render(&ir, &[], &crate::render::Symbols::default(), &[])
    };
    let low = || {
        Expr::bin(
            vlk_ir::ir::BinOp::And,
            Expr::reg(0, 64),
            Expr::Const(0xffff_ffff),
        )
    };
    let text = render(true, low());
    assert!(text.contains("sub_1000((uint64_t)a0);"), "{text}");
    let text = render(false, low());
    assert!(text.contains("sub_1000(a0);"), "{text}");
    let text = render(true, Expr::Const(7));
    assert!(text.contains("sub_1000(7);"), "{text}");
}
