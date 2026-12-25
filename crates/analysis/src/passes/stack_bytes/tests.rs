use super::*;
use crate::testing::assign;
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{BinOp, Block};
use vlk_types::types::{Convention, StackParam};

fn at(register: u16, offset: i64) -> Expr {
    address(register, offset)
}

fn load(offset: i64, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(at(31, offset)),
        width,
        signed: false,
    }
}

fn function(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.declaration.convention = Convention::Aapcs64;
    ir.declaration.stack_params = (0..3)
        .map(|slot| StackParam {
            offset: slot * 8,
            size: 8,
            name: format!("a{slot}"),
            ty: if slot == 1 { CType::I64 } else { CType::U64 },
            position: slot as usize,
        })
        .collect();
    ir
}

fn outcome(ir: &FunctionIr, root: u16) -> eval::Outcome {
    eval::run(
        ir,
        &eval::Setup {
            seed: 13,
            convention: eval::Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[(root, eval::STACK_TOP)],
            memory: &[
                (eval::STACK_TOP, 0x7766_5544_3322_1100),
                (eval::STACK_TOP + 8, 0xffee_ddcc_bbaa_9988),
                (eval::STACK_TOP + 16, 0x0123_4567_89ab_cdef),
            ],
            step_limit: 1000,
        },
    )
}

#[test]
fn held_parameter_addresses_keep_reads_before_writes_without_an_array() {
    let held = vlk_ir::ir::VARIABLE_BASE;
    let saved = held + 1;
    let indirect = || Expr::Load {
        addr: Box::new(Expr::reg(held, 64)),
        width: 8,
        signed: false,
    };
    let written = 0x0123_4567_89ab_cdef;
    let original = function(vec![
        assign(held, at(31, 8)),
        assign(saved, indirect()),
        Stmt::store(Expr::reg(held, 64), Expr::number(written), 8),
        Stmt::store(Expr::number(0x1000), indirect(), 8),
        Stmt::ret(Expr::reg(saved, 64)),
    ]);
    let expected = eval::Outcome::Return {
        value: 0xffee_ddcc_bbaa_9988,
        calls: Vec::new(),
        memory: written
            .to_le_bytes()
            .into_iter()
            .enumerate()
            .map(|(byte, value)| (0x1000 + byte as u64, value))
            .collect(),
    };
    assert_eq!(outcome(&original, u16::MAX), expected);
    let mut normalized = original.clone();
    assert!(prepare(&mut normalized).is_none());
    assert_eq!(outcome(&normalized, u16::MAX), expected);
    assert_eq!(
        normalized.declaration.stack_params,
        original.declaration.stack_params
    );
    assert!(
        !normalized.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == held))
    );
}

#[test]
fn held_scalar_parts_preserve_signed_extension_without_an_array() {
    let held = vlk_ir::ir::VARIABLE_BASE;
    for signed in [false, true] {
        let original = function(vec![
            assign(held, at(31, 8)),
            Stmt::ret(Expr::Load {
                addr: Box::new(at(held, 4)),
                width: 4,
                signed,
            }),
        ]);
        let expected = eval::Outcome::Return {
            value: if signed {
                (0xffee_ddccu32 as i32) as i64 as u64
            } else {
                0xffee_ddcc
            },
            calls: Vec::new(),
            memory: Default::default(),
        };
        assert_eq!(outcome(&original, u16::MAX), expected);
        let mut normalized = original;
        assert!(prepare(&mut normalized).is_none());
        assert_eq!(outcome(&normalized, u16::MAX), expected);
    }
}

#[test]
fn held_and_current_frame_addresses_keep_distinct_offsets_without_an_array() {
    let held = vlk_ir::ir::VARIABLE_BASE;
    let original = function(vec![
        assign(held, at(31, 8)),
        assign(31, at(31, 8)),
        Stmt::ret(Expr::bin(
            BinOp::Xor,
            Expr::Load {
                addr: Box::new(Expr::reg(held, 64)),
                width: 8,
                signed: false,
            },
            load(8, 8),
        )),
    ]);
    let expected = eval::Outcome::Return {
        value: 0xffee_ddcc_bbaa_9988 ^ 0x0123_4567_89ab_cdef,
        calls: Vec::new(),
        memory: Default::default(),
    };
    assert_eq!(outcome(&original, u16::MAX), expected);
    let mut normalized = original;
    assert!(prepare(&mut normalized).is_none());
    assert_eq!(outcome(&normalized, u16::MAX), expected);
    assert_eq!(normalized.code.blocks[0].stmts.len(), 1);
}

#[test]
fn unbound_wide_or_escaping_held_accesses_do_not_commit() {
    let held = vlk_ir::ir::VARIABLE_BASE;
    let indirect = |width| Expr::Load {
        addr: Box::new(Expr::reg(held, 64)),
        width,
        signed: false,
    };
    for stmts in [
        vec![assign(held, at(31, 24)), Stmt::ret(indirect(8))],
        vec![
            assign(held, at(31, 24)),
            Stmt::store(Expr::reg(held, 64), Expr::number(17), 8),
            Stmt::ret(indirect(8)),
        ],
        vec![assign(held, at(31, 0)), Stmt::ret(indirect(16))],
        vec![assign(held, at(31, 0)), Stmt::ret(Expr::reg(held, 64))],
    ] {
        let mut ir = function(stmts);
        let before = format!("{ir:?}");
        assert!(prepare(&mut ir).is_none());
        assert_eq!(format!("{ir:?}"), before);
    }
}

#[test]
fn crossing_reads_and_overlapping_writes_preserve_all_words() {
    for width in [2, 4, 8] {
        let original = function(vec![
            Stmt::store(at(31, 7), load(4, width), width),
            Stmt::store(Expr::number(0x1000), load(0, 8), 8),
            Stmt::store(Expr::number(0x1008), load(8, 8), 8),
            Stmt::store(Expr::number(0x1010), load(16, 8), 8),
            Stmt::ret(load(4, 8)),
        ]);
        let mut rewritten = original.clone();
        let plan = prepare(&mut rewritten).expect("complete raw words");
        assert_eq!(
            outcome(&original, plan.register),
            outcome(&rewritten, plan.register)
        );
        assert_eq!(
            rewritten.declaration.stack_params,
            original.declaration.stack_params
        );
        assert!(rewritten.declaration.signature.is_none());
    }
}

#[test]
fn frame_and_held_addresses_are_normalized_at_their_uses() {
    let held = vlk_ir::ir::VARIABLE_BASE;
    let original = function(vec![
        assign(
            31,
            Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::number(32)),
        ),
        assign(29, Expr::reg(31, 64)),
        assign(held, at(29, 36)),
        assign(31, at(31, 16)),
        Stmt::ret(Expr::Load {
            addr: Box::new(Expr::reg(held, 64)),
            width: 8,
            signed: false,
        }),
    ]);
    let mut rewritten = original.clone();
    let plan = prepare(&mut rewritten).unwrap();
    assert_eq!(
        outcome(&original, plan.register),
        outcome(&rewritten, plan.register)
    );
    // The area's start is set first, then only the return is left.
    assert_eq!(rewritten.code.blocks[0].stmts.len(), 2);
    assert!(
        matches!(&rewritten.code.blocks[0].stmts[0].kind, StmtKind::Assign { dest, .. } if dest.index == plan.register)
    );
}

#[test]
fn the_same_address_text_at_different_frame_heights_is_not_conflated() {
    let original = function(vec![
        assign(vlk_ir::ir::VARIABLE_BASE, load(4, 8)),
        assign(31, at(31, 8)),
        Stmt::ret(Expr::bin(
            BinOp::Xor,
            Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64),
            load(4, 8),
        )),
    ]);
    let mut rewritten = original.clone();
    let plan = prepare(&mut rewritten).unwrap();
    assert!(plan.accesses.contains(&(4, 8)));
    assert!(plan.accesses.contains(&(12, 8)));
    assert_eq!(
        outcome(&original, plan.register),
        outcome(&rewritten, plan.register)
    );
}

fn diamond(write_right: bool) -> FunctionIr {
    let store = || Stmt::store(at(31, 8), Expr::number(17), 8);
    let mut ir = function(Vec::new());
    ir.declaration.stack_params.truncate(1);
    ir.code.blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::brif(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(0, 64),
                Expr::number(0),
                20,
            )],
        },
        Block {
            start: 10,
            stmts: vec![store(), Stmt::branch(30)],
        },
        Block {
            start: 20,
            stmts: if write_right {
                vec![store(), Stmt::branch(30)]
            } else {
                vec![Stmt::branch(30)]
            },
        },
        Block {
            start: 30,
            stmts: vec![Stmt::ret(load(4, 8))],
        },
    ];
    ir
}

#[test]
fn unseeded_bytes_require_initialization_on_every_path() {
    assert!(prepare(&mut diamond(true)).is_some());
    let mut partial = diamond(false);
    let before = format!("{partial:?}");
    assert!(prepare(&mut partial).is_none());
    assert_eq!(format!("{partial:?}"), before);
    let mut stored = function(vec![
        Stmt::store(at(31, 4), Expr::number(0x8877_6655_4433_2211), 8),
        Stmt::ret(load(4, 8)),
    ]);
    stored.declaration.stack_params.clear();
    let original = stored.clone();
    let plan = prepare(&mut stored).unwrap();
    assert!(plan.parameters.is_empty());
    assert_eq!(
        outcome(&original, plan.register),
        outcome(&stored, plan.register)
    );
}

#[test]
fn held_origins_merge_only_when_their_offsets_agree() {
    let held = vlk_ir::ir::VARIABLE_BASE;
    for right in [4, 12] {
        let mut ir = function(Vec::new());
        ir.code.blocks = vec![
            Block {
                start: 0,
                stmts: vec![Stmt::brif(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(0, 64),
                    Expr::number(0),
                    20,
                )],
            },
            Block {
                start: 10,
                stmts: vec![assign(held, at(31, 4)), Stmt::branch(30)],
            },
            Block {
                start: 20,
                stmts: vec![assign(held, at(31, right)), Stmt::branch(30)],
            },
            Block {
                start: 30,
                stmts: vec![Stmt::ret(Expr::Load {
                    addr: Box::new(Expr::reg(held, 64)),
                    width: 8,
                    signed: false,
                })],
            },
        ];
        assert_eq!(prepare(&mut ir).is_some(), right == 4);
    }
}

#[test]
fn invalid_storage_bounds_and_address_uses_leave_the_ir_unchanged() {
    let cases = [
        vec![Stmt::ret(load(-1, 8))],
        vec![Stmt::ret(load(508, 8))],
        vec![Stmt::ret(load(4, 3))],
        vec![
            Stmt::store(Expr::number(0x1000), at(31, 4), 8),
            Stmt::ret(load(4, 8)),
        ],
        vec![
            assign(
                31,
                Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::reg(0, 64)),
            ),
            Stmt::ret(load(4, 8)),
        ],
        vec![
            assign(vlk_ir::ir::VARIABLE_BASE, Expr::reg(31, 32)),
            Stmt::ret(load(4, 8)),
        ],
    ];
    for stmts in cases {
        let mut ir = function(stmts);
        let before = format!("{ir:?}");
        assert!(prepare(&mut ir).is_none());
        assert_eq!(format!("{ir:?}"), before);
    }
    for ty in [CType::U32, CType::Named("unknown".to_owned())] {
        let mut ir = function(vec![Stmt::ret(load(4, 8))]);
        ir.declaration.stack_params[1].ty = ty;
        assert!(prepare(&mut ir).is_none());
    }
}

#[test]
fn calls_take_values_and_addresses_of_the_arguments() {
    let call = |argument| Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x4000),
            args: Some(vec![argument]),
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::Aapcs64,
                vlk_base::target::Isa::AArch64,
                None,
            ),
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs64)
        }),
    };
    let original = function(vec![call(load(4, 8)), Stmt::ret(load(8, 8))]);
    let mut rewritten = original.clone();
    let plan = prepare(&mut rewritten).unwrap();
    assert_eq!(
        outcome(&original, plan.register),
        outcome(&rewritten, plan.register)
    );
    assert!(matches!(
        &rewritten.code.blocks[0].stmts[1].kind,
        StmtKind::Call(_)
    ));
    // The callee reads and writes the arguments in the array.
    let handed_on = function(vec![
        Stmt::store(at(31, -16), at(31, 4), 8),
        call(at(31, 4)),
        Stmt::ret(load(4, 8)),
    ]);
    let mut rewritten = handed_on.clone();
    let plan = prepare(&mut rewritten).unwrap();
    let held: Vec<usize> = plan.parameters.iter().map(|held| held.offset).collect();
    assert_eq!(held, [0, 8, 16]);
    assert_eq!(
        rewritten.code.blocks[0].stmts[1..],
        [
            Stmt::store(at(31, -16), at(plan.register, 4), 8),
            call(at(plan.register, 4)),
            Stmt::ret(Expr::Load {
                addr: Box::new(at(plan.register, 4)),
                width: 8,
                signed: false,
            }),
        ]
    );
    // A pointer is wider in the printed code than in the bytes of a 32-bit target, and an
    // address alone asks for no array.
    let mut pointer = handed_on;
    pointer.declaration.stack_params[2].ty = CType::pointer_to(CType::U64);
    assert!(prepare(&mut pointer).is_none());
    let mut alone = function(vec![call(at(31, 8)), Stmt::ret(load(8, 8))]);
    assert!(prepare(&mut alone).is_none());
    // A callee that was given no frame address leaves none in the registers it changes, and
    // the others hold what they held.
    for kept in [false, true] {
        let mut callee = call(Expr::number(7));
        if kept && let StmtKind::Call(call) = &mut callee.kind {
            call.clobbers = Some(vlk_types::types::Registers::default());
            call.outputs.clear();
        }
        let through = |addr| {
            Stmt::ret(Expr::Load {
                addr: Box::new(addr),
                width: 8,
                signed: false,
            })
        };
        let mut ir = function(vec![
            assign(10, at(31, 4)),
            callee,
            assign(vlk_ir::ir::VARIABLE_BASE, load(4, 8)),
            through(Expr::reg(10, 64)),
        ]);
        let plan = prepare(&mut ir).unwrap();
        let read = if kept {
            at(plan.register, 4)
        } else {
            Expr::reg(10, 64)
        };
        assert_eq!(
            ir.code.blocks[0].stmts.last(),
            Some(&through(read)),
            "{kept}"
        );
    }
    // One that may have been told the address may leave it there.
    for told in [
        call(at(31, 4)),
        Stmt::store(Expr::number(0x1000), at(31, 4), 8),
    ] {
        let mut ir = function(vec![
            told,
            call(Expr::number(7)),
            assign(vlk_ir::ir::VARIABLE_BASE, load(4, 8)),
            Stmt::ret(Expr::Load {
                addr: Box::new(Expr::reg(10, 64)),
                width: 8,
                signed: false,
            }),
        ]);
        assert!(prepare(&mut ir).is_none());
    }
}

#[test]
fn hidden_call_reads_reject_frame_addresses_and_unknown_origins() {
    let call = |floats_named| Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x4000),
            args: Some(vec![]),
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::Aapcs64,
                vlk_base::target::Isa::AArch64,
                None,
            ),
            floats_named,
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs64)
        }),
    };
    let variable = vlk_ir::ir::VARIABLE_BASE;
    for mapped in [false, true] {
        let holder = |physical| if mapped { variable } else { physical };
        let build = |stmts, physical| {
            let mut ir = function(stmts);
            if mapped {
                ir.code.variable_registers.insert(variable, physical);
            }
            ir
        };
        for (physical, floats_named) in [(8, true), (32, false)] {
            for overwritten in [false, true] {
                let mut stmts = vec![assign(holder(physical), at(31, 4))];
                if overwritten {
                    stmts.push(assign(holder(physical), Expr::number(0x1000)));
                }
                stmts.extend([call(floats_named), Stmt::ret(load(4, 8))]);
                let mut ir = build(stmts, physical);
                let before = format!("{ir:?}");
                let case = format!("mapped {mapped}, r{physical}, overwritten {overwritten}");
                assert_eq!(prepare(&mut ir).is_some(), overwritten, "{case}");
                if !overwritten {
                    assert_eq!(format!("{ir:?}"), before, "{case}");
                }
            }
        }
        let mut ir = build(Vec::new(), 8);
        ir.code.blocks = vec![
            Block {
                start: 0,
                stmts: vec![Stmt::brif(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(0, 64),
                    Expr::number(0),
                    20,
                )],
            },
            Block {
                start: 10,
                stmts: vec![assign(holder(8), at(31, 4)), Stmt::branch(30)],
            },
            Block {
                start: 20,
                stmts: vec![assign(holder(8), at(31, 12)), Stmt::branch(30)],
            },
            Block {
                start: 30,
                stmts: vec![call(true), Stmt::ret(load(4, 8))],
            },
        ];
        let before = format!("{ir:?}");
        assert!(prepare(&mut ir).is_none(), "mapped {mapped}, diamond");
        assert_eq!(format!("{ir:?}"), before, "mapped {mapped}, diamond");
    }
    let mut old_alias = function(vec![
        assign(variable, at(31, 4)),
        assign(8, Expr::number(0x1000)),
        call(true),
        Stmt::ret(load(4, 8)),
    ]);
    old_alias.code.variable_registers.insert(variable, 8);
    assert!(prepare(&mut old_alias).is_none());
}

#[test]
fn an_access_across_two_words_of_a_32_bit_stack_reads_the_array() {
    let load = |offset: i64, width| Expr::Load {
        addr: Box::new(at(vlk_arch::arch::stack_pointer(Isa::I386), offset)),
        width,
        signed: false,
    };
    let prepared = |sizes: &[u8], read: Expr| {
        let mut ir = FunctionIr::single_block(
            Isa::I386,
            vec![Stmt {
                at: None,
                kind: StmtKind::Ret {
                    instruction: None,
                    value: read,
                },
            }],
        );
        ir.declaration.convention = Convention::Cdecl;
        let mut offset = 4;
        for (position, &bytes) in sizes.iter().enumerate() {
            ir.declaration.stack_params.push(StackParam {
                offset,
                size: bytes.into(),
                name: format!("a{position}"),
                ty: CType::int(bytes, false),
                position,
            });
            offset += i64::from(bytes);
        }
        let plan = prepare(&mut ir);
        (plan, ir)
    };
    let (plan, ir) = prepared(&[4, 4], load(6, 4));
    let plan = plan.expect("an array of both words");
    assert_eq!(plan.size, 8);
    assert_eq!(plan.accesses, BTreeSet::from([(2, 4)]));
    assert_eq!(
        plan.parameters
            .iter()
            .map(|parameter| (parameter.offset, parameter.bytes))
            .collect::<Vec<_>>(),
        [(0, 4), (4, 4)]
    );
    assert_eq!(ir.code.blocks[0].stmts.len(), 2);
    for (sizes, read) in [(&[4, 4][..], load(8, 4)), (&[4, 8], load(8, 8))] {
        let (plan, ir) = prepared(sizes, read.clone());
        assert!(plan.is_none(), "inside one parameter");
        assert_eq!(
            ir.code.blocks[0].stmts[0].kind,
            StmtKind::Ret {
                instruction: None,
                value: read
            },
            "{sizes:?}"
        );
    }
}

#[test]
fn a_store_past_the_parameters_that_nothing_reads_stays_in_the_callers_memory() {
    let sp = vlk_arch::arch::stack_pointer(Isa::I386);
    for parameters in [0, 1] {
        let offset = 4 + 4 * parameters;
        let mut ir = FunctionIr::single_block(
            Isa::I386,
            vec![
                Stmt::store(at(sp, offset), Expr::reg(0, 64), 8),
                Stmt::ret(Expr::number(0)),
            ],
        );
        ir.declaration.convention = Convention::Cdecl;
        ir.declaration.stack_params = (0..parameters)
            .map(|_| StackParam {
                offset: 4,
                size: 4,
                name: "a0".to_owned(),
                ty: CType::U32,
                position: 0,
            })
            .collect();
        let before = format!("{ir:?}");
        assert!(prepare(&mut ir).is_none());
        assert_eq!(format!("{ir:?}"), before);
    }
}

/// A pointer and a float read whole stay parameters beside the array, and a float read in
/// part is taken into it.
#[test]
fn a_pointer_or_float_read_alone_stays_outside_the_array() {
    let sp = vlk_arch::arch::stack_pointer(Isa::I386);
    let double = || CType::Named("double".to_owned());
    let prepared = |reads: &[(i64, u8)]| {
        let mut stmts: Vec<Stmt> = reads
            .iter()
            .map(|&(offset, width)| {
                Stmt::store(
                    Expr::number(0x1000),
                    Expr::load(at(sp, offset), width),
                    width,
                )
            })
            .collect();
        stmts.push(Stmt::ret(Expr::number(0)));
        let mut ir = FunctionIr::single_block(Isa::I386, stmts);
        ir.declaration.convention = Convention::Cdecl;
        let types = [
            CType::pointer_to(CType::U32),
            CType::U32,
            CType::U32,
            double(),
        ];
        ir.declaration.stack_params = types
            .into_iter()
            .zip([(4, 4), (8, 4), (12, 4), (16, 8)])
            .enumerate()
            .map(|(position, (ty, (offset, size)))| StackParam {
                offset,
                size,
                name: format!("a{position}"),
                ty,
                position,
            })
            .collect();
        prepare(&mut ir).map(|plan| (plan, ir))
    };
    let positions = |plan: &Incoming| -> Vec<usize> {
        let parameters = plan.parameters.iter();
        parameters.map(|parameter| parameter.position).collect()
    };
    let (plan, ir) = prepared(&[(4, 4), (8, 8), (16, 8)]).unwrap();
    assert_eq!(positions(&plan), [1, 2]);
    assert_eq!(plan.accesses, BTreeSet::from([(4, 8)]));
    let read = |statement: usize| match &ir.code.blocks[0].stmts[statement].kind {
        StmtKind::Store { value, .. } => value.clone(),
        other => panic!("{other:?}"),
    };
    assert_eq!(read(1), Expr::load(at(sp, 4), 4));
    assert_eq!(read(2), Expr::load(at(plan.register, 4), 8));
    assert_eq!(read(3), Expr::load(at(sp, 16), 8));
    let (plan, _) = prepared(&[(4, 4), (12, 8)]).unwrap();
    assert_eq!(positions(&plan), [1, 2, 3]);
    assert!(prepared(&[(6, 4)]).is_none());
}

#[test]
fn a_read_across_two_of_many_parameters_makes_an_array_of_all() {
    let sp = vlk_arch::arch::stack_pointer(Isa::I386);
    let mut ir = FunctionIr::single_block(
        Isa::I386,
        vec![Stmt::ret(Expr::load(at(sp, 4 + 4 * 190 + 2), 4))],
    );
    ir.declaration.convention = Convention::Cdecl;
    ir.declaration.stack_params = (0..200)
        .map(|position| StackParam {
            offset: 4 + 4 * position as i64,
            size: 4,
            name: format!("a{position}"),
            ty: CType::U32,
            position,
        })
        .collect();
    let plan = prepare(&mut ir).expect("an array");
    assert_eq!(plan.size, 800);
    assert_eq!(plan.accesses, BTreeSet::from([(762, 4)]));
}

/// A pointer that may point to either of two objects of the frame hides what is written
/// through it, so there is no array; a read across two parameters is one of each.
#[test]
fn a_read_across_two_parameters_reads_both_where_there_is_no_array() {
    let sp = vlk_arch::arch::stack_pointer(Isa::I386);
    let word = |offset| Expr::Load {
        addr: Box::new(at(sp, offset)),
        width: 4,
        signed: false,
    };
    let pointer = Expr::choice(
        vlk_ir::ir::Cond::Eq,
        Expr::reg(0, 32),
        Expr::number(0),
        at(sp, -16),
        at(sp, -8),
    );
    let held = vlk_ir::ir::VARIABLE_BASE;
    let double = Expr::Load {
        addr: Box::new(at(sp, 4)),
        width: 8,
        signed: false,
    };
    for (big_endian, [low, high]) in [(false, [4, 8]), (true, [8, 4])] {
        let mut ir = FunctionIr::single_block(
            Isa::I386,
            vec![
                Stmt::store(at(sp, -16), double.clone(), 8),
                assign(held, pointer.clone()),
                Stmt::ret(Expr::number(0)),
            ],
        );
        ir.declaration.convention = Convention::Cdecl;
        ir.big_endian = big_endian;
        ir.declaration.stack_params = (0..2)
            .map(|position| StackParam {
                offset: 4 + 4 * position,
                size: 4,
                name: format!("a{position}"),
                ty: CType::U32,
                position: position as usize,
            })
            .collect();
        assert!(prepare(&mut ir).is_none());
        let joined = crate::conventions::words::join(word(low), word(high));
        let stored = Stmt::store(at(sp, -16), joined, 8);
        assert_eq!(ir.code.blocks[0].stmts[0].kind, stored.kind, "{big_endian}");
    }
}
