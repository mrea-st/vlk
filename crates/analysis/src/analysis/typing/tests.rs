use super::{apply_partial_return, apply_void_return, apply_width_types};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
use vlk_types::types::CType;

fn call_width_case() -> FunctionIr {
    let mut outputs =
        vlk_ir::ir::fallback_call_outputs(vlk_types::types::Convention::Aapcs64, None);
    outputs[0].dest.index = vlk_ir::ir::VARIABLE_BASE;
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention: vlk_types::types::Convention::Aapcs64,
                args: Some(vec![Expr::bin(
                    BinOp::And,
                    Expr::reg(1, 64),
                    Expr::Const(0xffff_ffff),
                )]),
                floats_named: true,
                abi: None,
                outputs,
                clobbers: None,
                via: None,
                at: None,
            },
            Stmt::Ret {
                value: Expr::bin(
                    BinOp::And,
                    Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64),
                    Expr::Const(0xffff_ffff),
                ),
                at: None,
            },
        ],
    );
    ir.params = vec![vlk_types::types::Param {
        index: 1,
        name: "a1".to_owned(),
        ty: CType::U64,
    }];
    ir
}

fn check_call_width(mut ir: FunctionIr, expected: CType) -> FunctionIr {
    use vlk_eval::eval::{self, Setup};
    let original = ir.clone();
    let blocks = format!("{:?}", ir.blocks);
    apply_width_types(&mut ir, &Default::default());
    assert_eq!(
        ir.params.iter().find(|param| param.index == 1).unwrap().ty,
        expected
    );
    assert_eq!(format!("{:?}", ir.blocks), blocks);
    for (seed, value) in [(0, 0), (1, 0x8123_4567_89ab_cdef), (0x1234_5678, u64::MAX)] {
        let setup = Setup {
            seed,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[(1, value), (2, 1)],
            memory: &[],
            step_limit: 100,
        };
        assert_eq!(eval::run(&ir, &setup), eval::run(&original, &setup));
    }
    ir
}

#[test]
fn call_output_width_ignores_only_unused_secondary_writes() {
    let ir = call_width_case();
    let live = super::live_call_outputs(&ir).unwrap();
    assert!(live.contains(&(0, 0, vlk_ir::ir::VARIABLE_BASE)));
    assert!(!live.contains(&(0, 0, 1)));
    let outputs = ir.blocks[0].stmts[0].call_outputs().to_vec();
    let narrowed = check_call_width(ir, CType::I32);
    assert_eq!(narrowed.blocks[0].stmts[0].call_outputs(), outputs);
}

#[test]
fn call_output_width_keeps_a_live_wide_store_and_unnamed_argument() {
    use vlk_eval::eval::{self, Outcome, Setup};
    let mut stored = call_width_case();
    stored.blocks[0].stmts.insert(
        1,
        Stmt::Store {
            addr: Expr::Const(0x4000_0000),
            value: Expr::reg(1, 64),
            width: 8,
            at: None,
        },
    );
    let stored = check_call_width(stored, CType::I64);
    let mut unnamed = call_width_case();
    unnamed.blocks[0].stmts.insert(
        1,
        Stmt::Call {
            kind: vlk_types::types::CallKind::Invoke,
            target: Some(0x2000),
            through: None,
            convention: vlk_types::types::Convention::Aapcs64,
            args: None,
            floats_named: true,
            abi: None,
            outputs: Vec::new(),
            clobbers: Some(Default::default()),
            via: None,
            at: None,
        },
    );
    let unnamed = check_call_width(unnamed, CType::I64);
    for seed in [0, 1, 0x1234_5678] {
        let setup = Setup {
            seed,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[(1, 7)],
            memory: &[],
            step_limit: 100,
        };
        let expected = eval::hash(seed ^ 1, 0x2_0001);
        assert_ne!(expected >> 32, 0);
        let Outcome::Return { memory, .. } = eval::run(&stored, &setup) else {
            unreachable!()
        };
        assert_eq!(
            u64::from_le_bytes(std::array::from_fn(
                |byte| memory[&(0x4000_0000 + byte as u64)]
            )),
            expected
        );
        let Outcome::Return { calls, .. } = eval::run(&unnamed, &setup) else {
            unreachable!()
        };
        assert_eq!(calls[1].arguments[1], expected);
    }
}

#[test]
fn call_output_width_handles_successor_joins_and_loop_uses() {
    use vlk_ir::ir::Block;
    let mut joined = call_width_case();
    let returned = joined.blocks[0].stmts.pop().unwrap();
    joined.blocks[0].stmts.push(Stmt::Brif {
        cond: vlk_ir::ir::Cond::Eq,
        lhs: Expr::reg(2, 64),
        rhs: Expr::Const(0),
        target: 20,
        at: None,
    });
    joined.blocks.extend([
        Block {
            start: 10,
            stmts: vec![Stmt::Br {
                target: Some(30),
                at: None,
            }],
        },
        Block {
            start: 20,
            stmts: vec![Stmt::Br {
                target: Some(30),
                at: None,
            }],
        },
        Block {
            start: 30,
            stmts: vec![
                Stmt::Store {
                    addr: Expr::Const(0x4000_0000),
                    value: Expr::reg(1, 64),
                    width: 8,
                    at: None,
                },
                returned.clone(),
            ],
        },
    ]);
    assert!(
        super::live_call_outputs(&joined)
            .unwrap()
            .contains(&(0, 0, 1))
    );
    check_call_width(joined, CType::I64);
    let mut looping = call_width_case();
    looping.blocks[0].stmts.pop();
    looping.blocks[0].stmts.push(Stmt::Br {
        target: Some(10),
        at: None,
    });
    looping.blocks.extend([
        Block {
            start: 10,
            stmts: vec![
                Stmt::Store {
                    addr: Expr::Const(0x4000_0000),
                    value: Expr::reg(1, 64),
                    width: 8,
                    at: None,
                },
                Stmt::Assign {
                    dest: vlk_ir::ir::RegRef {
                        index: 2,
                        width: 64,
                    },
                    value: Expr::bin(BinOp::Sub, Expr::reg(2, 64), Expr::Const(1)),
                    at: None,
                },
                Stmt::Brif {
                    cond: vlk_ir::ir::Cond::Eq,
                    lhs: Expr::reg(2, 64),
                    rhs: Expr::Const(0),
                    target: 10,
                    at: None,
                },
            ],
        },
        Block {
            start: 20,
            stmts: vec![returned],
        },
    ]);
    assert!(
        super::live_call_outputs(&looping)
            .unwrap()
            .contains(&(0, 0, 1))
    );
    check_call_width(looping, CType::I64);
}

#[test]
fn call_output_width_distinguishes_overwrites_and_pre_call_sources() {
    let mut overwritten = call_width_case();
    overwritten.blocks[0].stmts.insert(
        1,
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: 1,
                width: 32,
            },
            value: Expr::Const(7),
            at: None,
        },
    );
    overwritten.blocks[0].stmts.insert(
        2,
        Stmt::Store {
            addr: Expr::Const(0x4000_0000),
            value: Expr::reg(1, 64),
            width: 8,
            at: None,
        },
    );
    assert!(
        !super::live_call_outputs(&overwritten)
            .unwrap()
            .contains(&(0, 0, 1))
    );
    let live = super::live_call_outputs(&overwritten);
    assert_eq!(
        super::call_output_entry_demands(&overwritten, &live).unwrap()[&1],
        0xffff_ffff
    );
    check_call_width(overwritten, CType::I32);
    let mut preserved = call_width_case();
    let Stmt::Call { clobbers, .. } = &mut preserved.blocks[0].stmts[0] else {
        unreachable!()
    };
    *clobbers = Some([0].into_iter().collect());
    assert!(
        !super::live_call_outputs(&preserved)
            .unwrap()
            .contains(&(0, 0, 1))
    );
    check_call_width(preserved.clone(), CType::I32);
    preserved.blocks[0].stmts.insert(
        1,
        Stmt::Store {
            addr: Expr::Const(0x4000_0000),
            value: Expr::reg(1, 64),
            width: 8,
            at: None,
        },
    );
    check_call_width(preserved, CType::I64);
}

#[test]
fn call_output_width_retains_entry_high_bits_before_a_later_narrow_write() {
    let mut ir = call_width_case();
    ir.blocks[0].stmts.insert(
        0,
        Stmt::Store {
            addr: Expr::Const(0x4000_0000),
            value: Expr::reg(1, 64),
            width: 8,
            at: None,
        },
    );
    ir.blocks[0].stmts.insert(
        2,
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: 1,
                width: 32,
            },
            value: Expr::Const(7),
            at: None,
        },
    );
    ir.blocks[0].stmts.insert(
        3,
        Stmt::Store {
            addr: Expr::Const(0x4000_0008),
            value: Expr::reg(1, 64),
            width: 8,
            at: None,
        },
    );
    let live = super::live_call_outputs(&ir);
    assert!(!live.as_ref().unwrap().contains(&(0, 1, 1)));
    assert_eq!(
        super::call_output_entry_demands(&ir, &live).unwrap()[&1],
        u64::MAX
    );
    check_call_width(ir, CType::I64);
}

#[test]
fn call_output_width_entry_proof_includes_unnamed_bare_and_preserved_call_reads() {
    for args in [None, Some(vec![Expr::reg(1, 64)])] {
        let mut ir = call_width_case();
        ir.blocks[0].stmts.insert(
            0,
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x2000),
                through: None,
                convention: vlk_types::types::Convention::Aapcs64,
                args,
                floats_named: true,
                abi: None,
                outputs: Vec::new(),
                clobbers: Some(Default::default()),
                via: None,
                at: None,
            },
        );
        ir.blocks[0].stmts.insert(
            2,
            Stmt::Assign {
                dest: vlk_ir::ir::RegRef {
                    index: 1,
                    width: 32,
                },
                value: Expr::Const(7),
                at: None,
            },
        );
        let live = super::live_call_outputs(&ir);
        assert_eq!(
            super::call_output_entry_demands(&ir, &live).unwrap()[&1],
            u64::MAX
        );
        check_call_width(ir, CType::I64);
    }
    let saved = vlk_ir::ir::VARIABLE_BASE + 1;
    let mut ir = call_width_case();
    ir.blocks[0].stmts.insert(
        0,
        Stmt::Call {
            kind: vlk_types::types::CallKind::Invoke,
            target: Some(0x2000),
            through: None,
            convention: vlk_types::types::Convention::Aapcs64,
            args: Some(Vec::new()),
            floats_named: true,
            abi: None,
            outputs: vec![vlk_ir::ir::CallOutput {
                register: 1,
                dest: vlk_ir::ir::RegRef {
                    index: saved,
                    width: 64,
                },
            }],
            clobbers: Some(Default::default()),
            via: None,
            at: None,
        },
    );
    ir.blocks[0].stmts.insert(
        2,
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: 1,
                width: 32,
            },
            value: Expr::Const(7),
            at: None,
        },
    );
    ir.blocks[0].stmts.insert(
        3,
        Stmt::Store {
            addr: Expr::Const(0x4000_0000),
            value: Expr::reg(saved, 64),
            width: 8,
            at: None,
        },
    );
    let live = super::live_call_outputs(&ir);
    assert_eq!(
        super::call_output_entry_demands(&ir, &live).unwrap()[&1],
        u64::MAX
    );
    check_call_width(ir, CType::I64);
}

#[test]
fn call_output_width_avoids_entry_solves_without_dead_wide_outputs() {
    let mut ordinary = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::Assign {
                dest: vlk_ir::ir::RegRef {
                    index: 1,
                    width: 32,
                },
                value: Expr::Const(7),
                at: None,
            },
            Stmt::Store {
                addr: Expr::Const(0x4000_0000),
                value: Expr::reg(1, 64),
                width: 8,
                at: None,
            },
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ],
    );
    ordinary.params = vec![vlk_types::types::Param {
        index: 1,
        name: "a1".to_owned(),
        ty: CType::U64,
    }];
    let live = super::live_call_outputs(&ordinary);
    assert!(super::call_output_entry_demands(&ordinary, &live).is_none());
    check_call_width(ordinary, CType::I32);
    let mut used = call_width_case();
    let Stmt::Call { outputs, .. } = &mut used.blocks[0].stmts[0] else {
        unreachable!()
    };
    outputs.retain(|output| output.register == 1);
    used.blocks[0].stmts[1] = Stmt::Ret {
        value: Expr::reg(1, 64),
        at: None,
    };
    let live = super::live_call_outputs(&used);
    assert!(super::call_output_entry_demands(&used, &live).is_none());
    check_call_width(used, CType::I64);
}

#[test]
fn call_output_width_uses_all_live_fallback_for_unresolved_control() {
    use vlk_ir::ir::Block;
    let mut controls = Vec::new();
    let mut opaque = call_width_case();
    opaque.blocks[0].stmts.insert(
        1,
        Stmt::Unsupported {
            at: None,
            text: "unknown".to_owned(),
            writes: Some(vec![1]),
        },
    );
    controls.push(opaque);
    let mut external = call_width_case();
    external.blocks[0].stmts[1] = Stmt::Br {
        target: Some(0xffff),
        at: None,
    };
    controls.push(external);
    let mut indirect = call_width_case();
    indirect.blocks[0].stmts[1] = Stmt::BrIndirect {
        target: Expr::reg(2, 64),
        at: None,
    };
    controls.push(indirect);
    let mut switched = call_width_case();
    switched.blocks[0].stmts[1] = Stmt::Switch {
        index: Expr::reg(2, 64),
        cases: Vec::new(),
        default: None,
        at: None,
    };
    controls.push(switched);
    let mut exceptional = call_width_case();
    exceptional.landing_pads.push((10, vec![(0, 1)]));
    exceptional.blocks.push(Block {
        start: 10,
        stmts: vec![Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        }],
    });
    controls.push(exceptional);
    for ir in controls {
        assert!(super::live_call_outputs(&ir).is_none());
        check_call_width(ir, CType::I64);
    }
}

#[test]
fn call_output_width_shares_live_output_facts_with_return_widths() {
    let mut wide = call_width_case();
    wide.ret_type = CType::U32;
    wide.blocks[0].stmts[1] = Stmt::Ret {
        value: Expr::reg(1, 64),
        at: None,
    };
    wide.blocks[0].stmts.insert(
        1,
        Stmt::Store {
            addr: Expr::Const(0x4000_0000),
            value: Expr::Const(0),
            width: 8,
            at: None,
        },
    );
    let live = super::live_call_outputs(&wide);
    assert!(super::returns_wide(
        &wide,
        &live,
        super::call_output_entry_demands(&wide, &live).as_ref(),
        &Default::default()
    ));
    let wide = check_call_width(wide, CType::I64);
    assert_eq!(wide.ret_type, CType::I64);
    let mut narrow = call_width_case();
    narrow.blocks[0].stmts[1] = Stmt::Ret {
        value: Expr::reg(1, 64),
        at: None,
    };
    narrow.blocks[0].stmts.insert(
        1,
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: 1,
                width: 32,
            },
            value: Expr::Const(7),
            at: None,
        },
    );
    let live = super::live_call_outputs(&narrow);
    assert!(!super::returns_wide(
        &narrow,
        &live,
        super::call_output_entry_demands(&narrow, &live).as_ref(),
        &Default::default()
    ));
    let narrow = check_call_width(narrow, CType::I32);
    assert_eq!(narrow.ret_type, CType::I32);
}

#[test]
fn call_output_width_restores_narrow_inputs_in_the_actual_call_fixture() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/calls_a64.o");
    let program = vlk_program::program::Program::new(crate::lift::load(&path).unwrap());
    for name in ["apply_table", "apply_pointer"] {
        let function = program
            .image
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(name))
            .unwrap();
        let analysis = crate::analysis::analyze(&program, function, None).unwrap();
        assert_eq!(
            analysis
                .ir
                .params
                .iter()
                .find(|param| param.index == 1)
                .unwrap()
                .ty,
            CType::I32
        );
        assert!(
            analysis
                .ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .flat_map(Stmt::call_outputs)
                .any(|output| output.register == 1)
        );
    }
}

fn pointer_case(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.ret_type = CType::I64;
    ir.params = vec![
        vlk_types::types::Param {
            index: 0,
            name: "dst".to_owned(),
            ty: CType::pointer_to(CType::Void),
        },
        vlk_types::types::Param {
            index: 1,
            name: "src".to_owned(),
            ty: CType::pointer_to(CType::Void),
        },
        vlk_types::types::Param {
            index: 2,
            name: "n".to_owned(),
            ty: CType::U64,
        },
        vlk_types::types::Param {
            index: 3,
            name: "count".to_owned(),
            ty: CType::pointer_to(CType::U64),
        },
    ];
    ir
}

fn pointer_copy(dest: u16, index: u16) -> Stmt {
    Stmt::Assign {
        dest: vlk_ir::ir::RegRef {
            index: dest,
            width: 64,
        },
        value: Expr::reg(index, 64),
        at: None,
    }
}

fn pointer_import(dest: u16) -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: None,
        through: Some(Expr::Load {
            addr: Box::new(Expr::Const(0x1000)),
            width: 8,
            signed: false,
        }),
        convention: vlk_types::types::Convention::Aapcs64,
        args: Some(vec![Expr::reg(0, 64), Expr::reg(1, 64), Expr::reg(2, 64)]),
        floats_named: true,
        abi: None,
        outputs: vec![vlk_ir::ir::CallOutput {
            register: 0,
            dest: vlk_ir::ir::RegRef {
                index: dest,
                width: 64,
            },
        }],
        clobbers: Some([0].into_iter().collect()),
        via: None,
        at: None,
    }
}

fn check_pointer_return(mut ir: FunctionIr, expected: CType) -> FunctionIr {
    use vlk_eval::eval::{self, Setup};
    let mut image = vlk_loader::loader::Image::from_code(Isa::AArch64, 0, Vec::new());
    image.imports.insert(0x1000, "memcpy".to_owned());
    let before = ir.clone();
    super::apply_pointer_return_with(&mut ir, &|stmt| {
        vlk_prototypes::prototypes::called(&image, stmt)
    });
    assert_eq!(ir.ret_type, expected);
    let mut restored = ir.clone();
    restored.ret_type = before.ret_type.clone();
    assert_eq!(format!("{restored:?}"), format!("{before:?}"));
    for seed in [0, 1, 0x8123_4567_89ab_cdef] {
        let setup = Setup {
            seed,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[
                (0, 0x4000_0000),
                (1, 0x4000_1000),
                (2, seed & 1),
                (3, 0x4000_2000),
            ],
            memory: &[(0x1000, 0x2000)],
            step_limit: 100,
        };
        assert_eq!(eval::run(&ir, &setup), eval::run(&before, &setup));
    }
    ir
}

#[test]
fn pointer_returns_follow_parameter_copies_and_same_type_selects() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let ir = pointer_case(vec![
        pointer_copy(variable, 0),
        Stmt::Store {
            addr: Expr::reg(3, 64),
            value: Expr::reg(2, 64),
            width: 8,
            at: None,
        },
        Stmt::Ret {
            value: Expr::reg(variable, 64),
            at: None,
        },
    ]);
    let inferred = check_pointer_return(ir, CType::pointer_to(CType::Void));
    assert!(inferred.value_types.is_empty());
    let selected = Expr::Select {
        cond: vlk_ir::ir::Cond::Eq,
        lhs: Box::new(Expr::reg(2, 64)),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(Expr::reg(0, 64)),
        els: Box::new(Expr::reg(1, 64)),
    };
    check_pointer_return(
        pointer_case(vec![Stmt::Ret {
            value: selected,
            at: None,
        }]),
        CType::pointer_to(CType::Void),
    );
}

#[test]
fn renderer_pointer_inference_keeps_its_existing_bare_parameter_scope() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let mut copied = pointer_case(vec![
        pointer_copy(variable, 0),
        Stmt::Ret {
            value: Expr::reg(variable, 64),
            at: None,
        },
    ]);
    super::apply_pointer_return(&mut copied);
    assert_eq!(copied.ret_type, CType::I64);
    let mut bare = pointer_case(vec![Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    }]);
    super::apply_pointer_return(&mut bare);
    assert_eq!(bare.ret_type, CType::pointer_to(CType::Void));
}

fn pointer_join(second: CType) -> FunctionIr {
    use vlk_ir::ir::Block;
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let mut ir = pointer_case(Vec::new());
    ir.params[0].ty = CType::pointer_to(CType::I32);
    ir.params[1].ty = second;
    ir.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::Brif {
                cond: vlk_ir::ir::Cond::Eq,
                lhs: Expr::reg(2, 64),
                rhs: Expr::Const(0),
                target: 20,
                at: None,
            }],
        },
        Block {
            start: 10,
            stmts: vec![
                pointer_copy(variable, 0),
                Stmt::Br {
                    target: Some(30),
                    at: None,
                },
            ],
        },
        Block {
            start: 20,
            stmts: vec![
                pointer_copy(variable, 1),
                Stmt::Br {
                    target: Some(30),
                    at: None,
                },
            ],
        },
        Block {
            start: 30,
            stmts: vec![Stmt::Ret {
                value: Expr::reg(variable, 64),
                at: None,
            }],
        },
    ];
    ir
}

#[test]
fn pointer_return_phis_require_every_incoming_type_to_match() {
    check_pointer_return(
        pointer_join(CType::pointer_to(CType::I32)),
        CType::pointer_to(CType::I32),
    );
    check_pointer_return(pointer_join(CType::pointer_to(CType::U64)), CType::I64);
    check_pointer_return(pointer_join(CType::U64), CType::I64);
    check_pointer_return(pointer_join(CType::Array(Box::new(CType::I32))), CType::I64);
}

#[test]
fn pointer_returns_follow_an_import_result_across_a_store_and_another_call() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let saved = variable + 1;
    let mut other = pointer_import(variable + 2);
    let Stmt::Call {
        through,
        args,
        outputs,
        clobbers,
        ..
    } = &mut other
    else {
        unreachable!()
    };
    *through = None;
    *args = Some(Vec::new());
    outputs.clear();
    *clobbers = Some(Default::default());
    let ir = pointer_case(vec![
        pointer_import(variable),
        pointer_copy(saved, variable),
        other,
        Stmt::Store {
            addr: Expr::reg(3, 64),
            value: Expr::reg(2, 64),
            width: 8,
            at: None,
        },
        Stmt::Ret {
            value: Expr::reg(saved, 64),
            at: None,
        },
    ]);
    let inferred = check_pointer_return(ir, CType::pointer_to(CType::Void));
    assert!(inferred.value_types.is_empty());
}

#[test]
fn pointer_return_inference_does_not_reuse_an_overwritten_type() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let constant = |index| Stmt::Assign {
        dest: vlk_ir::ir::RegRef { index, width: 64 },
        value: Expr::Const(7),
        at: None,
    };
    check_pointer_return(
        pointer_case(vec![
            constant(0),
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ]),
        CType::I64,
    );
    let mut ir = pointer_case(vec![
        pointer_import(variable),
        constant(variable),
        Stmt::Ret {
            value: Expr::reg(variable, 64),
            at: None,
        },
    ]);
    ir.value_types
        .insert(variable, CType::pointer_to(CType::Void));
    check_pointer_return(ir, CType::I64);
    let mut unknown = pointer_import(variable);
    let Stmt::Call {
        through, target, ..
    } = &mut unknown
    else {
        unreachable!()
    };
    *through = None;
    *target = Some(0x3000);
    check_pointer_return(
        pointer_case(vec![
            unknown,
            Stmt::Ret {
                value: Expr::reg(variable, 64),
                at: None,
            },
        ]),
        CType::I64,
    );
}

#[test]
fn pointer_return_inference_rejects_truncation_arithmetic_and_missing_outputs() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    for (dest_width, read_width) in [(32, 64), (64, 32)] {
        check_pointer_return(
            pointer_case(vec![
                Stmt::Assign {
                    dest: vlk_ir::ir::RegRef {
                        index: variable,
                        width: dest_width,
                    },
                    value: Expr::reg(0, read_width),
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::reg(variable, 64),
                    at: None,
                },
            ]),
            CType::I64,
        );
    }
    check_pointer_return(
        pointer_case(vec![Stmt::Ret {
            value: Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::Const(1)),
            at: None,
        }]),
        CType::I64,
    );
    for missing in [false, true] {
        let mut call = pointer_import(variable);
        if missing {
            call.call_outputs_mut()[0].register = 1;
        } else {
            call.call_outputs_mut()[0].dest.width = 32;
        }
        check_pointer_return(
            pointer_case(vec![
                call,
                Stmt::Ret {
                    value: Expr::reg(variable, 64),
                    at: None,
                },
            ]),
            CType::I64,
        );
    }
}

#[test]
fn pointer_return_inference_respects_declarations_and_pointee_identity() {
    let returned = Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    };
    let mut declared = pointer_case(vec![returned.clone()]);
    declared.declared_signature = Some(vlk_types::types::DeclaredSignature {
        params: Vec::new(),
        ret: CType::U64,
        variadic: false,
        abi: Err(vlk_types::types::AbiIssue::UnknownLayout),
    });
    check_pointer_return(declared, CType::I64);
    let mut typed = pointer_case(vec![returned.clone()]);
    typed.ret_type = CType::pointer_to(CType::U64);
    check_pointer_return(typed, CType::pointer_to(CType::U64));
    let mut structure = pointer_case(vec![returned.clone()]);
    let pointer = CType::pointer_to(CType::Named("struct item".to_owned()));
    structure.params[0].ty = pointer.clone();
    check_pointer_return(structure, pointer);
    let mut pointer_to_array = pointer_case(vec![returned.clone()]);
    let pointer = CType::pointer_to(CType::Array(Box::new(CType::I32)));
    pointer_to_array.params[0].ty = pointer.clone();
    check_pointer_return(pointer_to_array, pointer);
    let mut array = pointer_case(vec![returned]);
    array.params[0].ty = CType::Array(Box::new(CType::I32));
    check_pointer_return(array, CType::I64);
}

#[test]
fn pointer_return_inference_refuses_unknown_exceptional_and_cyclic_edges() {
    use vlk_ir::ir::Block;
    let returned = Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    };
    check_pointer_return(
        pointer_case(vec![Stmt::unsupported("unknown"), returned.clone()]),
        CType::I64,
    );
    check_pointer_return(
        pointer_case(vec![
            Stmt::Brif {
                cond: vlk_ir::ir::Cond::Eq,
                lhs: Expr::reg(2, 64),
                rhs: Expr::Const(0),
                target: 0xffff,
                at: None,
            },
            returned.clone(),
        ]),
        CType::I64,
    );
    let mut exceptional = pointer_case(vec![
        pointer_import(vlk_ir::ir::VARIABLE_BASE),
        returned.clone(),
    ]);
    exceptional.landing_pads.push((10, vec![(0, 1)]));
    exceptional.blocks.push(Block {
        start: 10,
        stmts: vec![returned.clone()],
    });
    check_pointer_return(exceptional, CType::I64);
    let mut cyclic = pointer_case(Vec::new());
    cyclic.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::Brif {
                cond: vlk_ir::ir::Cond::Eq,
                lhs: Expr::reg(2, 64),
                rhs: Expr::Const(0),
                target: 20,
                at: None,
            }],
        },
        Block {
            start: 10,
            stmts: vec![Stmt::Br {
                target: Some(0),
                at: None,
            }],
        },
        Block {
            start: 20,
            stmts: vec![returned],
        },
    ];
    check_pointer_return(cyclic, CType::I64);
}

#[test]
fn inferred_pointer_returns_keep_local_pointer_types_in_generated_c() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let saved = variable + 1;
    let mut ir = pointer_case(vec![
        pointer_import(variable),
        pointer_copy(saved, variable),
        Stmt::Store {
            addr: Expr::reg(3, 64),
            value: Expr::reg(2, 64),
            width: 8,
            at: None,
        },
        Stmt::Ret {
            value: Expr::reg(saved, 64),
            at: None,
        },
    ]);
    ir.name = Some("copy_and_note".to_owned());
    let ir = check_pointer_return(ir, CType::pointer_to(CType::Void));
    let mut symbols = vlk_render::render::Symbols::default();
    symbols.import_slots.insert(0x1000, "memcpy".to_owned());
    symbols
        .import_returns
        .insert(0x1000, CType::pointer_to(CType::Void));
    let rendered = vlk_render::render::render(&ir, &[], &symbols, &[]);
    assert!(rendered.contains("void *copy_and_note("), "{rendered}");
    assert!(
        rendered.lines().any(|line| line.trim() == "return v1;"),
        "{rendered}"
    );
    assert!(!rendered.contains("return (void *)"), "{rendered}");
    assert!(ir.value_types.is_empty());
}

fn parameter_through(op: BinOp) -> CType {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Ret {
            value: Expr::bin(op, Expr::reg(7, 32), Expr::Const(3)),
            at: None,
        }],
    );
    ir.params = vec![vlk_types::types::Param {
        index: 7,
        name: "a0".to_owned(),
        ty: CType::U32,
    }];
    apply_width_types(&mut ir, &Default::default());
    ir.params[0].ty.clone()
}

#[test]
fn wrapping_parameters_are_unsigned_unless_signed_operations_read_them() {
    assert_eq!(parameter_through(BinOp::Add), CType::U32);
    assert_eq!(parameter_through(BinOp::DivU), CType::U32);
    assert_eq!(parameter_through(BinOp::Shr), CType::U32);
    assert_eq!(parameter_through(BinOp::DivS), CType::I32);
}

fn returns_register(isa: Isa) -> CType {
    let mut ir = FunctionIr::single_block(
        isa,
        vec![Stmt::Ret {
            value: Expr::reg(0, 64),
            at: None,
        }],
    );
    apply_void_return(&mut ir);
    ir.ret_type
}

#[test]
fn a_return_of_only_the_low_byte_is_a_byte() {
    // sete al; ret: the rest of rax is whatever the caller left.
    let flag = Expr::Select {
        cond: vlk_ir::ir::Cond::Eq,
        lhs: Box::new(Expr::reg(7, 32)),
        rhs: Box::new(Expr::Const(4)),
        then: Box::new(Expr::Const(1)),
        els: Box::new(Expr::Const(0)),
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Ret {
            value: Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::Const(!0xff)),
                flag.clone(),
            ),
            at: None,
        }],
    );
    apply_partial_return(&mut ir);
    assert_eq!(ir.ret_type, CType::int(1, false));
    assert!(matches!(
        &ir.blocks[0].stmts[0],
        Stmt::Ret { value, .. } if *value == Expr::bin(BinOp::And, flag, Expr::Const(0xff))
    ));
}

fn returns_r15(whole: bool) -> FunctionIr {
    const R15: u16 = 15;
    let one = if whole {
        Expr::Const(0x100)
    } else {
        Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, Expr::reg(R15, 64), Expr::Const(!0xff)),
            Expr::Const(1),
        )
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Assign {
                dest: vlk_ir::ir::RegRef {
                    index: R15,
                    width: 64,
                },
                value: one,
                at: None,
            },
            Stmt::Assign {
                dest: vlk_ir::ir::RegRef {
                    index: 0,
                    width: 64,
                },
                value: Expr::bin(BinOp::And, Expr::reg(R15, 64), Expr::Const(0xffff_ffff)),
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ],
    );
    ir.ret_type = CType::U32;
    apply_partial_return(&mut ir);
    ir
}

#[test]
fn a_return_copied_from_a_byte_of_another_register_is_a_byte() {
    let ir = returns_r15(false);
    assert_eq!(ir.ret_type, CType::int(1, false));
    assert!(matches!(
        &ir.blocks[0].stmts[2],
        Stmt::Ret { value, .. } if *value == Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::Const(0xff))
    ));
    assert_eq!(returns_r15(true).ret_type, CType::U32);
}

#[test]
fn a_return_register_nothing_writes_holds_no_result() {
    assert_eq!(returns_register(Isa::X86_64), CType::Void);
}

#[test]
fn a_risc_v_function_with_effects_may_return_its_first_argument_at_either_width() {
    for isa in [Isa::RiscV64, Isa::RiscV32] {
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::Store {
                    addr: Expr::reg(11, 64),
                    value: Expr::Const(1),
                    width: 4,
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::reg(0, 64),
                    at: None,
                },
            ],
        );
        apply_void_return(&mut ir);
        assert_ne!(ir.ret_type, CType::Void, "{isa:?}");
    }
}

#[test]
fn a_return_register_that_carries_the_first_argument_may_return_it() {
    // AArch64 `int id(int x) { return x; }` is a bare `ret`.
    assert_ne!(returns_register(Isa::AArch64), CType::Void);
}

#[test]
fn scalar_float_prototypes_type_only_the_matching_fp_output() {
    use vlk_ir::ir::VARIABLE_BASE;
    use vlk_types::types::Convention;
    for (isa, convention, output_register) in [
        (Isa::X86_64, Convention::SysV, vlk_arch::arch::x86::XMM0),
        (Isa::X86_64, Convention::Win64, vlk_arch::arch::x86::XMM0),
        (
            Isa::AArch64,
            Convention::Aapcs64,
            vlk_arch::arch::aarch64::V0,
        ),
    ] {
        for (name, ret) in [("strtof", "float"), ("strtod", "double")] {
            for present in [false, true] {
                let mut image = vlk_loader::loader::Image::from_code(isa, 0, Vec::new());
                image.imports.insert(0x1000, name.to_owned());
                let mut outputs = vlk_ir::ir::fallback_call_outputs(convention, None);
                outputs.retain(|output| present || output.register != output_register);
                outputs.reverse();
                for output in &mut outputs {
                    output.dest.index = VARIABLE_BASE + output.register;
                }
                let mut ir = FunctionIr::single_block(
                    isa,
                    vec![Stmt::Call {
                        kind: vlk_types::types::CallKind::Invoke,
                        target: None,
                        through: Some(Expr::Load {
                            addr: Box::new(Expr::Const(0x1000)),
                            width: 8,
                            signed: false,
                        }),
                        convention,
                        args: Some(Vec::new()),
                        floats_named: true,
                        abi: None,
                        outputs,
                        clobbers: None,
                        via: None,
                        at: None,
                    }],
                );
                super::apply_prototypes(&mut ir, &image);
                assert_eq!(
                    ir.value_types.get(&(VARIABLE_BASE + output_register)),
                    present.then(|| CType::Named(ret.to_owned())).as_ref()
                );
                assert!(!ir.value_types.contains_key(&VARIABLE_BASE));
                assert_eq!(ir.value_types.len(), usize::from(present));
            }
        }
    }
}

#[test]
fn a_defined_call_output_keeps_an_integer_return_nonvoid() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention: vlk_types::types::Convention::SysV,
                args: Some(Vec::new()),
                floats_named: true,
                abi: None,
                outputs: vlk_ir::ir::fallback_call_outputs(
                    vlk_types::types::Convention::SysV,
                    Some([0].into_iter().collect()),
                ),
                clobbers: Some([0].into_iter().collect()),
                via: None,
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ],
    );
    ir.ret_type = CType::U64;
    apply_void_return(&mut ir);
    assert_eq!(ir.ret_type, CType::U64);
}

#[test]
fn a_register_reads_as_signed_unless_more_unsigned_operations_read_it() {
    use vlk_ir::ir::Cond;
    let compare = |cond: Cond| Stmt::Brif {
        cond,
        lhs: Expr::reg(7, 64),
        rhs: Expr::Const(0),
        target: 0,
        at: None,
    };
    let evidence = |conds: &[Cond]| {
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            conds.iter().map(|cond| compare(*cond)).collect(),
        );
        super::SignEvidence::of(&ir).mostly_signed(7)
    };
    assert!(evidence(&[]));
    assert!(evidence(&[Cond::Lt, Cond::Cc]));
    assert!(!evidence(&[Cond::Lt, Cond::Cc, Cond::Hi]));
}

#[test]
fn wrapping_parameters_use_unsigned_types_without_signed_evidence() {
    use vlk_ir::ir::{RegRef, VARIABLE_BASE};

    for (isa, width) in [(Isa::I386, 32), (Isa::X86_64, 64)] {
        let ty = CType::int((width / 8) as u8, true);
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::Assign {
                    dest: RegRef {
                        index: VARIABLE_BASE,
                        width: width as u8,
                    },
                    value: Expr::bin(BinOp::Add, Expr::reg(7, width as u8), Expr::Const(1)),
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::reg(VARIABLE_BASE, width as u8),
                    at: None,
                },
            ],
        );
        ir.params.push(vlk_types::types::Param {
            index: 7,
            name: "input".to_owned(),
            ty: ty.clone(),
        });
        ir.ret_type = ty;

        super::apply_width_types(&mut ir, &Default::default());

        assert_eq!(ir.params[0].ty, CType::int((width / 8) as u8, false));
    }
}

#[test]
fn wrapping_parameters_keep_signed_types_when_signed_operations_read_them() {
    use vlk_ir::ir::{RegRef, VARIABLE_BASE};

    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Assign {
                dest: RegRef {
                    index: VARIABLE_BASE,
                    width: 64,
                },
                value: Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(1)),
                at: None,
            },
            Stmt::Ret {
                value: Expr::bin(BinOp::DivS, Expr::reg(7, 64), Expr::Const(2)),
                at: None,
            },
        ],
    );
    ir.params.push(vlk_types::types::Param {
        index: 7,
        name: "input".to_owned(),
        ty: CType::I64,
    });
    ir.ret_type = CType::I64;

    super::apply_width_types(&mut ir, &Default::default());

    assert_eq!(ir.params[0].ty, CType::I64);

    ir.params[0].ty = CType::I64;
    ir.signed_params.insert(7);
    ir.blocks[0].stmts = vec![
        Stmt::Assign {
            dest: RegRef {
                index: VARIABLE_BASE,
                width: 64,
            },
            value: Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(1)),
            at: None,
        },
        Stmt::Ret {
            value: Expr::reg(VARIABLE_BASE, 64),
            at: None,
        },
    ];

    super::apply_width_types(&mut ir, &Default::default());

    assert_eq!(ir.params[0].ty, CType::I64);
}

#[test]
fn unsigned_parameter_arithmetic_matches_machine_bits_smt() {
    use vlk_smt::smt::{self, Proofs};

    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [32, 64] {
        for operator in ["bvadd", "bvsub", "bvmul"] {
            let left = format!("((_ extract {} 0) r0)", bits - 1);
            let right = format!("((_ extract {} 0) r1)", bits - 1);
            let mut c_result = format!("({operator} {left} {right})");
            if bits == 32 {
                c_result = format!("((_ zero_extend 32) {c_result})");
            }
            let machine_result = smt::low(&format!("({operator} r0 r1)"), bits);
            proofs.predicate(
                format!("unsigned parameter arithmetic/{bits}/{operator}"),
                &machine_result,
                &c_result,
            );
        }
        let left = format!("((_ extract {} 0) r0)", bits - 1);
        let mut c_result = format!("(bvshl {left} (_ bv7 {bits}))");
        if bits == 32 {
            c_result = format!("((_ zero_extend 32) {c_result})");
        }
        let machine_result = smt::low("(bvshl r0 (_ bv7 64))", bits);
        proofs.predicate(
            format!("unsigned parameter arithmetic/{bits}/bvshl"),
            &machine_result,
            &c_result,
        );
    }
    proofs.check();
}

#[test]
fn declared_calls_do_not_offer_positional_library_argument_types() {
    use vlk_ir::ir::VARIABLE_BASE;
    use vlk_types::types::Convention;
    let mut image = vlk_loader::loader::Image::from_code(Isa::AArch64, 0, Vec::new());
    image.imports.insert(0x1000, "free".to_owned());
    for attached in [false, true] {
        let mut call = crate::lift::call_through(
            vlk_types::types::CallKind::Invoke,
            &image,
            Expr::Load {
                addr: Box::new(Expr::Const(0x1000)),
                width: 8,
                signed: false,
            },
        );
        let Stmt::Call { args, abi, .. } = &mut call else {
            unreachable!()
        };
        *args = Some(vec![Expr::reg(VARIABLE_BASE, 64)]);
        *abi = attached.then(|| crate::passes::test_call_abi(vec![0], false));
        let mut ir = FunctionIr::single_block(Isa::AArch64, vec![call]);
        ir.convention = Convention::Aapcs64;
        let before = format!("{:?}", ir.blocks);
        super::apply_prototypes(&mut ir, &image);
        assert_eq!(
            ir.value_types.get(&VARIABLE_BASE),
            (!attached).then(|| CType::pointer_to(CType::Void)).as_ref()
        );
        assert_eq!(format!("{:?}", ir.blocks), before);
    }
}

#[test]
fn format_argument_written_by_body_is_mutable() {
    let mut image = vlk_loader::loader::Image::from_code(Isa::X86_64, 0x2000, b"%s\0".to_vec());
    image.imports.insert(0x1000, "printf".into());
    for writes in [false, true] {
        let mut call = crate::lift::call_through(
            vlk_types::types::CallKind::Invoke,
            &image,
            Expr::Load {
                addr: Box::new(Expr::Const(0x1000)),
                width: 8,
                signed: false,
            },
        );
        if let Stmt::Call { args, .. } = &mut call {
            *args = Some(vec![Expr::Const(0x2000), Expr::reg(7, 64)]);
        }
        let mut statements = vec![call];
        if writes {
            statements.push(Stmt::Store {
                addr: Expr::reg(7, 64),
                value: Expr::Const(65),
                width: 1,
                at: None,
            });
        }
        let mut ir = FunctionIr::single_block(Isa::X86_64, statements);
        ir.params.push(vlk_types::types::Param {
            index: 7,
            name: "a0".into(),
            ty: CType::U64,
        });
        super::apply_prototypes(&mut ir, &image);
        let expected = if writes { "char" } else { "const char" };
        assert_eq!(
            ir.params[0].ty,
            CType::pointer_to(CType::Named(expected.into()))
        );
        let text = vlk_render::render::render(&ir, &[], &Default::default(), &[]);
        assert!(text.contains(&format!("{expected} *a0")), "{text}");
    }
}

#[test]
fn a_constant_return_does_not_narrow_another_returning_a_wide_load() {
    // if (rdi == 0) return 0; return *(uint64_t *)rsi;
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Brif {
            cond: vlk_ir::ir::Cond::Eq,
            lhs: Expr::reg(7, 64),
            rhs: Expr::Const(0),
            target: 2,
            at: None,
        }],
    );
    ir.blocks.push(vlk_ir::ir::Block {
        start: 1,
        stmts: vec![Stmt::Ret {
            value: Expr::Load {
                addr: Box::new(Expr::reg(6, 64)),
                width: 8,
                signed: false,
            },
            at: None,
        }],
    });
    ir.blocks.push(vlk_ir::ir::Block {
        start: 2,
        stmts: vec![Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        }],
    });
    ir.ret_type = CType::U64;
    apply_width_types(&mut ir, &Default::default());
    assert_eq!(ir.ret_type.integer().map(|(bits, _)| bits), Some(64));
}

fn wide_return(stmts: Vec<Stmt>) -> bool {
    let ir = FunctionIr::single_block(Isa::AArch64, stmts);
    let live = super::live_call_outputs(&ir);
    super::returns_wide(&ir, &live, None, &Default::default())
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: vlk_ir::ir::RegRef { index, width: 64 },
        value,
        at: None,
    }
}

/// Registers 1 and 2 each hold a 32-bit load, then `value` is returned.
fn of_words(value: Expr) -> Vec<Stmt> {
    let word = |address| Expr::Load {
        addr: Box::new(Expr::Const(address)),
        width: 4,
        signed: false,
    };
    vec![
        assign(1, word(0x1000)),
        assign(2, word(0x1004)),
        assign(9, value),
        Stmt::Ret {
            value: Expr::reg(9, 64),
            at: None,
        },
    ]
}

#[test]
fn a_sum_of_two_words_at_64_bits_is_wide_and_a_masked_one_is_not() {
    let (a, b) = (Expr::reg(1, 64), Expr::reg(2, 64));
    let sum = Expr::bin(BinOp::Add, a.clone(), b.clone());
    assert!(wide_return(of_words(sum.clone())));
    assert!(wide_return(of_words(Expr::bin(BinOp::Sub, a.clone(), b))));
    assert!(!wide_return(of_words(Expr::bin(
        BinOp::And,
        sum,
        Expr::Const(0xffff_ffff)
    ))));
    // What the shift right leaves fits whatever the shift left carried.
    assert!(!wide_return(of_words(Expr::bin(
        BinOp::Shr,
        Expr::bin(BinOp::Shl, a.clone(), Expr::Const(60)),
        Expr::Const(61)
    ))));
    assert!(!wide_return(of_words(Expr::bin(
        BinOp::Add,
        Expr::bin(BinOp::And, a, Expr::Const(0xff)),
        Expr::Const(1)
    ))));
}

#[test]
fn a_wide_assignment_before_a_narrow_one_still_makes_the_return_wide() {
    let long = Expr::Load {
        addr: Box::new(Expr::Const(0x1000)),
        width: 8,
        signed: false,
    };
    let stmts = |first, second| {
        vec![
            assign(9, first),
            assign(9, second),
            Stmt::Ret {
                value: Expr::reg(9, 64),
                at: None,
            },
        ]
    };
    assert!(wide_return(stmts(
        Expr::bin(BinOp::Add, long, Expr::reg(9, 64)),
        Expr::Const(0)
    )));
    assert!(!wide_return(stmts(
        Expr::Load {
            addr: Box::new(Expr::Const(0x1000)),
            width: 4,
            signed: false,
        },
        Expr::Const(0)
    )));
}

#[test]
fn a_counter_returned_beside_a_negative_word_is_narrow() {
    let step = Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::Const(1));
    let stmts = |other| {
        vec![
            assign(9, Expr::Const(0)),
            assign(9, step.clone()),
            assign(9, other),
            Stmt::Ret {
                value: Expr::reg(9, 64),
                at: None,
            },
        ]
    };
    assert!(!wide_return(stmts(Expr::Const(0xffff_ffff))));
    // Nothing says the count stays below bit 32.
    assert!(wide_return(stmts(Expr::Const(0))));
    // An accumulation of words is no counter.
    assert!(wide_return(vec![
        assign(9, Expr::Const(0xffff_ffff)),
        assign(9, Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::reg(1, 64))),
        Stmt::Ret {
            value: Expr::reg(9, 64),
            at: None,
        },
    ]));
}

#[test]
fn a_32_bit_function_returns_a_pointer_of_its_own_width() {
    let word = |stmts: Vec<Stmt>| {
        let mut ir = pointer_case(stmts);
        ir.isa = Isa::Arm32;
        ir.ret_type = CType::I32;
        ir
    };
    let mut bare = word(vec![Stmt::Ret {
        value: Expr::reg(0, 32),
        at: None,
    }]);
    super::apply_pointer_return(&mut bare);
    assert_eq!(bare.ret_type, CType::pointer_to(CType::Void));
    // A 32-bit machine's pointer is no 64-bit integer, nor the other way.
    let mut wide = word(vec![Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    }]);
    super::apply_pointer_return(&mut wide);
    assert_eq!(wide.ret_type, CType::I32);
    let mut long = pointer_case(vec![Stmt::Ret {
        value: Expr::reg(0, 32),
        at: None,
    }]);
    super::apply_pointer_return(&mut long);
    assert_eq!(long.ret_type, CType::I64);
}

/// What the statements say of the sign of register 7: whether something
/// reads it as unsigned, and whether wrapping arithmetic carries it.
fn sign_of_seven(stmts: Vec<Stmt>) -> (bool, bool) {
    let ir = FunctionIr::single_block(Isa::Arm32, stmts);
    let evidence = super::SignEvidence::of(&ir);
    (
        evidence.unsigned.contains(&7),
        evidence.wrapping.contains(&7),
    )
}

fn returned(value: Expr) -> Vec<Stmt> {
    vec![Stmt::Ret { value, at: None }]
}

fn stored(value: Expr, width: u8) -> Vec<Stmt> {
    vec![Stmt::Store {
        addr: Expr::reg(1, 32),
        value,
        width,
        at: None,
    }]
}

#[test]
fn a_field_shifted_down_from_the_top_of_a_word_says_nothing_of_its_sign() {
    let word = || Expr::reg(7, 32);
    let shifted = |count| Expr::bin(BinOp::Shr, word(), Expr::Const(count));
    // The top byte or halfword, as a big-endian word holds a structure's
    // first member, is the same whether the shift is arithmetic or not.
    assert_eq!(
        sign_of_seven(stored(
            Expr::bin(BinOp::And, shifted(24), Expr::Const(0xff)),
            1
        )),
        (false, false)
    );
    assert_eq!(sign_of_seven(stored(shifted(24), 1)), (false, false));
    assert_eq!(
        sign_of_seven(returned(Expr::SignExtend {
            value: Box::new(shifted(16)),
            width: 2,
        })),
        (false, false)
    );
    // Moved up again past the top of the word, where C shifts it unsigned.
    assert_eq!(
        sign_of_seven(returned(Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Shl, shifted(24), Expr::Const(24)),
            Expr::Const(0xffff_ffff),
        ))),
        (false, true)
    );
    // Where the bits shifted in are used, the shift is a logical one.
    assert_eq!(sign_of_seven(returned(shifted(24))), (true, false));
    assert_eq!(
        sign_of_seven(stored(
            Expr::bin(BinOp::And, shifted(4), Expr::Const(0xffff_ffff)),
            4
        )),
        (true, false)
    );
}

#[test]
fn a_rotation_says_nothing_of_the_sign_of_what_it_turns() {
    let word = || Expr::reg(7, 32);
    let rotated = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::Shr, word(), Expr::Const(16)),
        Expr::bin(BinOp::Shl, word(), Expr::Const(16)),
    );
    assert_eq!(
        sign_of_seven(returned(Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, Expr::Const(0x10000), rotated),
            Expr::Const(0xffff_ffff),
        ))),
        (false, true)
    );
    // Shifts by counts that do not make a whole turn are no rotation.
    let partial = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::Shr, word(), Expr::Const(16)),
        Expr::bin(BinOp::Shl, word(), Expr::Const(8)),
    );
    assert_eq!(sign_of_seven(returned(partial)), (true, true));
}

#[test]
fn arithmetic_wraps_a_register_unless_a_narrow_mask_takes_its_bits() {
    let sum = || Expr::bin(BinOp::Add, Expr::reg(7, 32), Expr::reg(8, 32));
    // C computes the sum unsigned however few of its bits are used.
    for value in [
        Expr::bin(BinOp::And, sum(), Expr::Const(0xffff_ffff)),
        Expr::bin(BinOp::And, sum(), Expr::Const(0xff)),
        Expr::bin(BinOp::Shl, Expr::reg(7, 32), Expr::Const(1)),
    ] {
        assert_eq!(sign_of_seven(returned(value)), (false, true));
    }
    assert_eq!(sign_of_seven(stored(sum(), 2)), (false, true));
    // A byte taken from the register is the same whatever its sign.
    let byte = Expr::bin(BinOp::And, Expr::reg(7, 32), Expr::Const(0xff));
    assert_eq!(
        sign_of_seven(returned(Expr::bin(BinOp::Add, byte, Expr::reg(8, 32)))),
        (false, false)
    );
    // A shift right takes bits C shifts in unsigned.
    let high = Expr::bin(BinOp::Shr, Expr::reg(7, 32), Expr::Const(24));
    assert_eq!(
        sign_of_seven(returned(Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Add, high, Expr::reg(8, 32)),
            Expr::Const(0xff),
        ))),
        (false, true)
    );
}
