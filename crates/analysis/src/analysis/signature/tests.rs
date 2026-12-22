use super::recover;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::{BinOp, Block, Expr, RegRef, Stmt};
use vlk_types::types::Convention;

#[test]
fn argument_reads_after_internal_calls_follow_the_callee_clobbers() {
    for (isa, convention) in [
        (Isa::X86_64, Convention::SysV),
        (Isa::X86_64, Convention::Win64),
        (Isa::AArch64, Convention::Aapcs64),
        (Isa::Arm32, Convention::Aapcs32),
        (Isa::I386, Convention::Fastcall),
    ] {
        let register = convention.arguments()[1];
        for preserved in [false, true] {
            let clobbers = preserved.then_some(vlk_types::types::Registers::default());
            let blocks = [Block {
                start: 0,
                stmts: vec![
                    Stmt::Call {
                        kind: vlk_types::types::CallKind::Invoke,
                        target: Some(0x1000),
                        through: None,
                        convention,
                        args: Some(Vec::new()),
                        floats_named: true,
                        clobbers,
                        outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, clobbers),
                        via: None,
                        pushed_args: 0,
                        stack_depth: 0,
                        argument_bytes: None,
                        at: None,
                    },
                    Stmt::Store {
                        addr: Expr::Const(0x2000),
                        value: Expr::reg(register, 32),
                        width: 4,
                        at: None,
                    },
                    Stmt::Ret {
                        value: Expr::Const(0),
                        at: None,
                    },
                ],
            }];
            let signature = recover(&blocks, isa, convention, false);
            assert_eq!(
                signature.params.len(),
                if preserved && convention != Convention::Aapcs64 {
                    2
                } else {
                    0
                }
            );
        }
    }
}

#[test]
fn a_trap_does_not_reach_the_block_after_it() {
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::Brif {
                cond: vlk_ir::ir::Cond::Eq,
                lhs: Expr::reg(0, 64),
                rhs: Expr::Const(0),
                target: 8,
                at: None,
            }],
        },
        Block {
            start: 4,
            stmts: vec![
                Stmt::Assign {
                    dest: RegRef {
                        index: 1,
                        width: 64,
                    },
                    value: Expr::Const(7),
                    at: None,
                },
                Stmt::Br {
                    target: Some(12),
                    at: None,
                },
            ],
        },
        Block {
            start: 8,
            stmts: vec![Stmt::Trap { at: None }],
        },
        Block {
            start: 12,
            stmts: vec![Stmt::Ret {
                value: Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::reg(1, 64)),
                at: None,
            }],
        },
    ];

    let signature = recover(
        &blocks,
        Isa::AArch64,
        Convention::of(Isa::AArch64, Format::Elf, false),
        false,
    );

    let params: Vec<u16> = signature.params.iter().map(|param| param.index).collect();
    assert_eq!(params, vec![0]);
}

#[test]
fn an_argument_kept_in_a_stack_slot_is_typed_by_its_loads() {
    // `str x0, [sp, #8]`, then x8 holds a count before it holds the
    // argument again and a load goes through it.
    let slot = Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(31, 64), Expr::Const(8));
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let load = |addr: Expr, width| Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    };
    let blocks = vec![Block {
        start: 0,
        stmts: vec![
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(0, 64),
                width: 8,
                at: None,
            },
            assign(8, Expr::reg(1, 64)),
            assign(
                9,
                Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(8, 64), Expr::Const(1)),
            ),
            assign(8, load(slot, 8)),
            assign(10, load(Expr::reg(8, 64), 4)),
            Stmt::Ret {
                value: Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(9, 64), Expr::reg(10, 64)),
                at: None,
            },
        ],
    }];
    let signature = recover(
        &blocks,
        Isa::AArch64,
        Convention::of(Isa::AArch64, Format::Elf, false),
        false,
    );
    let types: Vec<String> = signature
        .params
        .iter()
        .map(|param| param.ty.to_string())
        .collect();
    assert_eq!(types, vec!["uint32_t *", "uint64_t"]);
}

#[test]
fn go_assembly_results_follow_the_arguments_read() {
    // The stack pointer kept in r12 across a move to another stack, two
    // arguments read through it, the second a byte, then a result
    // stored and the address of the next handed to a call.
    let load = |base: u16, offset: u64, width: u8| Expr::Load {
        addr: Box::new(Expr::bin(
            vlk_ir::ir::BinOp::Add,
            Expr::reg(base, 64),
            Expr::Const(offset),
        )),
        width,
        signed: false,
    };
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let blocks = vec![Block {
        start: 0,
        stmts: vec![
            assign(12, Expr::reg(4, 64)),
            assign(4, load(0, 0x38, 8)),
            assign(0, load(12, 8, 8)),
            assign(3, load(12, 0x10, 1)),
            assign(4, Expr::reg(12, 64)),
            Stmt::Store {
                addr: Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(4, 64), Expr::Const(0x18)),
                value: Expr::reg(0, 64),
                width: 4,
                at: None,
            },
            assign(
                8,
                Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(4, 64), Expr::Const(0x20)),
            ),
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x2000),
                through: None,
                convention: Convention::GoAmd64,
                args: Some(vec![Expr::reg(3, 64), Expr::reg(8, 64)]),
                floats_named: false,
                clobbers: None,
                outputs: vlk_ir::ir::fallback_call_outputs(
                    Convention::GoAmd64,
                    vlk_base::target::Isa::X86_64,
                    None,
                ),
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ],
    }];
    let signature = recover(&blocks, Isa::X86_64, Convention::GoAbi0, true);
    assert_eq!(signature.stack, vec![8, 0x10]);
    assert_eq!(signature.stack_widths, vec![8, 1]);
    assert_eq!(signature.stack_results, vec![(0x18, 4), (0x20, 8)]);
}

fn params_of(stmts: Vec<Stmt>, isa: Isa) -> Vec<u16> {
    let blocks = vec![Block { start: 0, stmts }];
    recover(&blocks, isa, Convention::of(isa, Format::Elf, false), false)
        .params
        .iter()
        .map(|param| param.index)
        .collect()
}

#[test]
fn an_argument_register_of_a_32_bit_machine_holds_a_word() {
    // r1 is a parameter only because r2, after it, is read.
    for (isa, expected) in [
        (Isa::Arm32, vlk_types::types::CType::U32),
        (Isa::RiscV32, vlk_types::types::CType::U32),
        (Isa::AArch64, vlk_types::types::CType::U64),
    ] {
        let convention = Convention::of(isa, Format::Elf, false);
        let blocks = vec![Block {
            start: 0,
            stmts: vec![Stmt::Ret {
                value: Expr::reg(convention.arguments()[2], 32),
                at: None,
            }],
        }];
        let signature = recover(&blocks, isa, convention, false);
        assert_eq!(signature.params.len(), 3, "{isa:?}");
        assert_eq!(signature.params[1].ty, expected, "{isa:?}");
    }
}

#[test]
fn incoming_reads_follow_live_values_across_blocks() {
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                stack_assign(10, Expr::reg(7, 64)),
                stack_assign(11, Expr::reg(1, 64)),
                Stmt::Br {
                    target: Some(16),
                    at: None,
                },
            ],
        },
        Block {
            start: 16,
            stmts: vec![Stmt::Ret {
                value: Expr::reg(10, 64),
                at: None,
            }],
        },
    ];
    let signature = recover(&blocks, Isa::X86_64, Convention::SysV, false);
    assert_eq!(
        signature
            .params
            .iter()
            .map(|param| param.index)
            .collect::<Vec<_>>(),
        vec![7]
    );
    let mut expected: vlk_types::types::Registers =
        Convention::SysV.results().iter().copied().collect();
    expected.insert(7);
    assert_eq!(signature.inputs, Some(expected));
    let mut unknown = blocks;
    unknown[1].stmts = vec![Stmt::BrIndirect {
        target: Expr::reg(10, 64),
        at: None,
    }];
    assert!(
        recover(&unknown, Isa::X86_64, Convention::SysV, false)
            .inputs
            .is_none()
    );
    unknown[1].stmts = vec![Stmt::Br {
        target: Some(32),
        at: None,
    }];
    assert!(
        recover(&unknown, Isa::X86_64, Convention::SysV, false)
            .inputs
            .is_none()
    );
}

#[test]
fn floating_results_and_unchanged_secondary_results_keep_their_inputs() {
    for (isa, convention, dest, source) in [
        (Isa::X86_64, Convention::SysV, 18, 20),
        (Isa::X86_64, Convention::SysV, 10, 20),
        (Isa::AArch64, Convention::Aapcs64, 36, 38),
        (Isa::AArch64, Convention::Aapcs64, 38, 40),
    ] {
        let signature = recover(
            &[Block {
                start: 0,
                stmts: vec![
                    stack_assign(dest, Expr::reg(source, 64)),
                    Stmt::Ret {
                        value: Expr::reg(0, 64),
                        at: None,
                    },
                ],
            }],
            isa,
            convention,
            false,
        );
        assert!(signature.params.iter().any(|param| param.index == source));
        let inputs = signature.inputs.unwrap();
        assert!(inputs.contains(source));
        assert!(inputs.contains(if isa == Isa::X86_64 { 2 } else { 1 }));
    }
}

#[test]
fn go_runtime_result_registers_keep_input_reads() {
    let signature = recover(
        &[Block {
            start: 0,
            stmts: vec![
                stack_assign(2, Expr::reg(3, 64)),
                Stmt::Ret {
                    value: Expr::reg(0, 64),
                    at: None,
                },
            ],
        }],
        Isa::AArch64,
        Convention::Aapcs64,
        true,
    );
    assert!(signature.params.iter().any(|param| param.index == 3));
    assert!(signature.inputs.is_none());
}

#[test]
fn preserved_tail_call_outputs_are_inputs_only_when_read() {
    use vlk_ir::ir::CallOutput;
    use vlk_types::types::{CallKind, Registers};
    for read in [None, Some(3)] {
        let mut stmts = vec![
            Stmt::Call {
                kind: if read.is_some() {
                    CallKind::Invoke
                } else {
                    CallKind::Tail
                },
                target: Some(0x1000),
                through: None,
                convention: Convention::Aapcs64,
                args: Some(vec![Expr::reg(0, 64)]),
                floats_named: true,
                clobbers: Some(Registers::from_low(1)),
                outputs: (0..4)
                    .map(|index| CallOutput {
                        register: index,
                        dest: RegRef { index, width: 64 },
                    })
                    .collect(),
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ];
        if let Some(index) = read {
            stmts.insert(
                1,
                Stmt::Store {
                    addr: Expr::Const(0x2000),
                    value: Expr::reg(index, 64),
                    width: 8,
                    at: None,
                },
            );
        }
        assert_eq!(
            params_of(stmts, Isa::AArch64),
            if read.is_some() {
                vec![0, 1, 2, 3]
            } else {
                vec![0]
            }
        );
    }
}

#[test]
fn the_kept_bits_of_a_partial_write_are_no_argument() {
    // cl = dil: rcx keeps its upper bits, which the body never uses.
    let stmts = vec![
        Stmt::Assign {
            dest: RegRef {
                index: 1,
                width: 64,
            },
            value: Expr::bin(
                vlk_ir::ir::BinOp::Or,
                Expr::bin(vlk_ir::ir::BinOp::And, Expr::reg(1, 64), Expr::Const(!0xff)),
                Expr::bin(vlk_ir::ir::BinOp::And, Expr::reg(7, 64), Expr::Const(0xff)),
            ),
            at: None,
        },
        Stmt::Ret {
            value: Expr::bin(vlk_ir::ir::BinOp::And, Expr::reg(1, 64), Expr::Const(0xff)),
            at: None,
        },
    ];
    assert_eq!(params_of(stmts, Isa::X86_64), vec![7]);
}

fn stack_address(base: u16, offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::Const(offset as u64))
}

fn stack_load(base: u16, offset: i64, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(stack_address(base, offset)),
        width,
        signed: false,
    }
}

fn stack_assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn stack_store(base: u16, offset: i64, width: u8) -> Stmt {
    Stmt::Store {
        addr: stack_address(base, offset),
        value: Expr::Const(7),
        width,
        at: None,
    }
}

fn recover_aapcs_stack(stmts: Vec<Stmt>) -> super::Signature {
    recover(
        &[Block { start: 0, stmts }],
        Isa::AArch64,
        Convention::Aapcs64,
        false,
    )
}

#[test]
fn go_stack_arguments_exclude_register_spills() {
    let signature = recover(
        &[Block {
            start: 0,
            stmts: vec![
                stack_store(4, 16, 8),
                stack_assign(
                    12,
                    Expr::bin(
                        BinOp::Add,
                        Expr::reg(0, 64),
                        Expr::bin(BinOp::Add, stack_load(4, 8, 8), stack_load(4, 16, 8)),
                    ),
                ),
                Stmt::Ret {
                    value: Expr::reg(12, 64),
                    at: None,
                },
            ],
        }],
        Isa::X86_64,
        Convention::GoAmd64,
        true,
    );
    assert_eq!(signature.stack, vec![8]);
    assert!(signature.stack_results.is_empty());
    assert!(signature.params.iter().any(|param| param.index == 0));
}

#[test]
fn incoming_stack_arguments_do_not_require_every_integer_register() {
    let registers = (0..7)
        .map(|index| Expr::reg(index, 64))
        .reduce(|lhs, rhs| Expr::bin(BinOp::Add, lhs, rhs))
        .unwrap();
    for framed in [false, true] {
        let mut stmts = Vec::new();
        let (base, displacement) = if framed {
            stmts.extend([
                stack_assign(
                    31,
                    Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::Const(48)),
                ),
                stack_store(31, 0, 8),
                stack_store(31, 8, 8),
                stack_assign(29, Expr::reg(31, 64)),
            ]);
            (29, 48)
        } else {
            (31, 0)
        };
        let value = [0, 8, 16]
            .into_iter()
            .fold(registers.clone(), |sum, offset| {
                Expr::bin(BinOp::Add, sum, stack_load(base, displacement + offset, 8))
            });
        stmts.push(stack_assign(12, value));
        stmts.push(Stmt::Ret {
            value: Expr::reg(12, 64),
            at: None,
        });
        let mut signature = recover_aapcs_stack(stmts);
        super::declare_registers_before_stack(&mut signature, Isa::AArch64, Convention::Aapcs64);
        assert_eq!(
            signature
                .params
                .iter()
                .map(|param| param.index)
                .collect::<Vec<_>>(),
            // Only x7 is free: the first two stack words are one argument
            // of 16 bytes that did not fit in it.
            vec![0, 1, 2, 3, 4, 5, 6]
        );
        assert!(signature.stack_pair);
        assert_eq!(signature.stack, vec![0, 8, 16]);
        assert_eq!(signature.stack_widths, vec![8, 8, 8]);
        assert!(!signature.aggregate);
    }
}

#[test]
fn a_stack_argument_follows_every_general_argument_register() {
    let read_on_stack = |isa: Isa, convention: Convention, reads: Vec<Expr>| {
        let sp = vlk_arch::arch::stack_pointer(isa);
        let value = reads.into_iter().fold(stack_load(sp, 0, 4), |sum, read| {
            Expr::bin(BinOp::Add, sum, read)
        });
        let mut signature = recover(
            &[Block {
                start: 0,
                stmts: vec![Stmt::Ret { value, at: None }],
            }],
            isa,
            convention,
            false,
        );
        super::declare_registers_before_stack(&mut signature, isa, convention);
        (
            signature
                .params
                .iter()
                .map(|param| (param.index, param.name.clone()))
                .collect::<Vec<_>>(),
            signature.stack,
        )
    };
    let named = |indices: &[u16]| {
        indices
            .iter()
            .enumerate()
            .map(|(position, index)| (*index, format!("a{position}")))
            .collect::<Vec<_>>()
    };
    // The fifth word of an ARM call is on the stack: r0 to r3 come first.
    assert_eq!(
        read_on_stack(Isa::Arm32, Convention::Aapcs32, Vec::new()),
        (named(&[0, 1, 2, 3]), vec![0])
    );
    assert_eq!(
        read_on_stack(Isa::Arm32, Convention::Aapcs32, vec![Expr::reg(1, 64)]),
        (named(&[0, 1, 2, 3]), vec![0])
    );
    assert_eq!(
        read_on_stack(Isa::Mips64, Convention::N64, vec![Expr::reg(4, 64)]),
        (named(Convention::N64.arguments()), vec![0])
    );
    // With more than x7 free, no argument of two doublewords explains the
    // stack argument.
    let (params, _) = read_on_stack(
        Isa::AArch64,
        Convention::Aapcs64,
        (0..5).map(|index| Expr::reg(index, 64)).collect(),
    );
    assert_eq!(params, named(&[0, 1, 2, 3, 4, 5, 6, 7]));
    // Where every floating-point argument register is read, the stack
    // argument may be a floating-point one: the general registers stay as
    // they are read.
    let floats: Vec<Expr> = Convention::Aapcs64
        .float_arguments()
        .iter()
        .map(|register| Expr::reg(*register, 64))
        .collect();
    let (params, stack) = read_on_stack(Isa::AArch64, Convention::Aapcs64, floats);
    assert!(
        params
            .iter()
            .all(|(index, _)| !Convention::Aapcs64.arguments().contains(index)),
        "{params:?}"
    );
    assert_eq!(stack, vec![0]);
    // System V passes some arguments in memory with registers free.
    let (params, _) = read_on_stack(Isa::X86_64, Convention::SysV, Vec::new());
    assert!(params.is_empty(), "{params:?}");
}

#[test]
fn private_spills_saved_registers_and_return_addresses_are_not_arguments() {
    let signature = recover_aapcs_stack(vec![
        stack_assign(
            31,
            Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::Const(32)),
        ),
        Stmt::Store {
            addr: stack_address(31, 0),
            value: Expr::reg(29, 64),
            width: 8,
            at: None,
        },
        Stmt::Store {
            addr: stack_address(31, 8),
            value: Expr::reg(30, 64),
            width: 8,
            at: None,
        },
        Stmt::Store {
            addr: stack_address(31, 16),
            value: Expr::reg(0, 64),
            width: 8,
            at: None,
        },
        Stmt::Ret {
            value: Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, stack_load(31, 0, 8), stack_load(31, 8, 8)),
                stack_load(31, 16, 8),
            ),
            at: None,
        },
    ]);
    assert!(signature.stack.is_empty());
    assert_eq!(
        signature
            .params
            .iter()
            .map(|param| param.index)
            .collect::<Vec<_>>(),
        vec![0]
    );
    let signature = recover(
        &[Block {
            start: 0,
            stmts: vec![Stmt::Ret {
                value: stack_load(4, 0, 8),
                at: None,
            }],
        }],
        Isa::X86_64,
        Convention::SysV,
        false,
    );
    assert!(signature.stack.is_empty());
}

fn test_call() -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: Convention::Aapcs64,
        args: Some(Vec::new()),
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::Aapcs64,
            vlk_base::target::Isa::AArch64,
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

fn stack_argument_offsets(blocks: &[Block], pads: &[(u64, Vec<(u64, u64)>)]) -> Vec<i64> {
    super::stack_arguments(blocks, pads, Isa::AArch64, Convention::Aapcs64).offsets
}

#[test]
fn first_entry_reads_survive_unknown_backedges_without_adding_results() {
    for (isa, convention, sp, start) in [
        (Isa::AArch64, Convention::Aapcs64, 31, 0),
        (Isa::X86_64, Convention::GoAbi0, 4, 8),
    ] {
        for width in [1, 8] {
            let blocks = vec![
                Block {
                    start: 0,
                    stmts: vec![
                        stack_assign(sp, stack_address(sp, -16)),
                        stack_assign(12, stack_load(sp, start + 16, width)),
                        stack_store(sp, start + 16, 8),
                        stack_store(sp, start + 24, 8),
                        Stmt::Br {
                            target: Some(8),
                            at: None,
                        },
                    ],
                },
                Block {
                    start: 8,
                    stmts: vec![
                        stack_assign(sp, Expr::reg(0, 64)),
                        Stmt::BrIndirect {
                            target: Expr::reg(1, 64),
                            at: None,
                        },
                    ],
                },
            ];
            let frame = super::stack_arguments(&blocks, &[], isa, convention);
            assert_eq!(frame.offsets, vec![start]);
            assert_eq!(
                frame.widths,
                vec![if convention == Convention::GoAbi0 {
                    width
                } else {
                    8
                }]
            );
            assert!(frame.results.is_empty());
        }
    }
}

/// The incoming stack slots that one block of 64-bit Arm code reads as
/// arguments.
#[test]
fn stack_slot_reads() {
    let returning = |value| Stmt::Ret { value, at: None };
    let mut rows: Vec<(String, Vec<Stmt>, Vec<i64>)> = Vec::new();
    for width in [1, 4, 8] {
        rows.push((
            format!("a {width}-byte store before an 8-byte read"),
            vec![stack_store(31, 0, width), returning(stack_load(31, 0, 8))],
            if width == 8 { vec![] } else { vec![0] },
        ));
        rows.push((
            format!("a {width}-byte store before a read of its bytes"),
            vec![
                stack_store(31, 0, width),
                returning(stack_load(31, 0, width)),
            ],
            vec![],
        ));
    }
    rows.push((
        "a read before the store".to_owned(),
        vec![
            stack_assign(9, stack_load(31, 0, 8)),
            stack_store(31, 0, 8),
            returning(Expr::reg(9, 64)),
        ],
        vec![0],
    ));
    rows.push((
        "a store of the slot's own value".to_owned(),
        vec![
            Stmt::Store {
                addr: stack_address(31, 0),
                value: stack_load(31, 0, 8),
                width: 8,
                at: None,
            },
            returning(Expr::Const(0)),
        ],
        vec![0],
    ));
    // A 16-byte store, as of a vector register pair, proves no overwrite.
    rows.push((
        "a 16-byte store before a 2-byte read".to_owned(),
        vec![stack_store(31, 0, 16), returning(stack_load(31, 0, 2))],
        vec![0],
    ));
    let dynamic = || {
        stack_assign(
            31,
            Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::reg(0, 64)),
        )
    };
    rows.push((
        "a read after an unknown stack adjustment".to_owned(),
        vec![dynamic(), returning(stack_load(31, 16, 8))],
        vec![],
    ));
    rows.push((
        "a read through a frame pointer set before an unknown adjustment".to_owned(),
        vec![
            stack_assign(
                31,
                Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::Const(32)),
            ),
            stack_assign(29, Expr::reg(31, 64)),
            dynamic(),
            returning(stack_load(29, 32, 8)),
        ],
        vec![0],
    ));
    rows.push((
        "a read at an unknown index".to_owned(),
        vec![returning(Expr::Load {
            addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::reg(1, 64))),
            width: 8,
            signed: false,
        })],
        vec![],
    ));
    for (index, survives) in [(9, false), (19, true)] {
        rows.push((
            format!("a stack address held in x{index} across a call"),
            vec![
                stack_assign(index, stack_address(31, 0)),
                Stmt::Call {
                    kind: vlk_types::types::CallKind::Invoke,
                    target: Some(0x2000),
                    through: None,
                    convention: Convention::Aapcs64,
                    args: Some(vec![]),
                    floats_named: false,
                    clobbers: None,
                    outputs: vlk_ir::ir::fallback_call_outputs(
                        Convention::Aapcs64,
                        vlk_base::target::Isa::AArch64,
                        None,
                    ),
                    via: None,
                    pushed_args: 0,
                    stack_depth: 0,
                    argument_bytes: None,
                    at: None,
                },
                returning(stack_load(index, 0, 8)),
            ],
            if survives { vec![0] } else { vec![] },
        ));
    }
    for preserved in [false, true] {
        let destination = vlk_ir::ir::VARIABLE_BASE;
        let mut call = test_call();
        let Stmt::Call {
            outputs, clobbers, ..
        } = &mut call
        else {
            unreachable!()
        };
        *clobbers = Some(if preserved {
            Default::default()
        } else {
            [0].into_iter().collect()
        });
        *outputs = vec![vlk_ir::ir::CallOutput {
            register: 0,
            dest: RegRef {
                index: destination,
                width: 64,
            },
        }];
        rows.push((
            format!("a call output holding a stack address, preserved {preserved}"),
            vec![
                stack_assign(0, stack_address(31, 0)),
                call,
                returning(stack_load(destination, 0, 8)),
            ],
            if preserved { vec![0] } else { vec![] },
        ));
    }
    rows.push((
        "a read through a 32-bit copy of the stack pointer".to_owned(),
        vec![
            Stmt::Assign {
                dest: RegRef {
                    index: 29,
                    width: 32,
                },
                value: Expr::reg(31, 64),
                at: None,
            },
            returning(stack_load(29, 0, 8)),
        ],
        vec![],
    ));
    for (offset, width) in [(-8, 8), (512, 8), (511, 2), (504, 16), (0, 0)] {
        rows.push((
            format!("a {width}-byte read at {offset} outside the argument slots"),
            vec![returning(stack_load(31, offset, width))],
            vec![],
        ));
    }
    rows.push((
        "a read of the last argument slot".to_owned(),
        vec![returning(stack_load(31, 504, 8))],
        (0..=504).step_by(8).collect(),
    ));
    for (name, stmts, expected) in rows {
        assert_eq!(recover_aapcs_stack(stmts).stack, expected, "{name}");
    }
}

fn block(start: u64, stmts: Vec<Stmt>) -> Block {
    Block { start, stmts }
}

fn br(target: u64) -> Stmt {
    Stmt::Br {
        target: Some(target),
        at: None,
    }
}

fn brif(cond: vlk_ir::ir::Cond, target: u64) -> Stmt {
    Stmt::Brif {
        cond,
        lhs: Expr::reg(0, 64),
        rhs: Expr::Const(0),
        target,
        at: None,
    }
}

fn indirect() -> Stmt {
    Stmt::BrIndirect {
        target: Expr::reg(1, 64),
        at: None,
    }
}

fn opaque(writes: Vec<u16>) -> Stmt {
    Stmt::Unsupported {
        at: None,
        text: "opaque".to_owned(),
        writes: Some(writes),
    }
}

/// The return of the incoming stack slot at offset 0.
fn returns_slot() -> Stmt {
    Stmt::Ret {
        value: stack_load(31, 0, 8),
        at: None,
    }
}

fn written(write: bool, mut stmts: Vec<Stmt>) -> Vec<Stmt> {
    if write {
        stmts.insert(0, stack_store(31, 0, 8));
    }
    stmts
}

type Pads = Vec<(u64, Vec<(u64, u64)>)>;

/// Whether the incoming slot at offset 0 is still read as an argument
/// after the writes on the paths to its read.
#[test]
fn stack_slot_write_proofs() {
    use vlk_ir::ir::Cond;
    let mut rows: Vec<(String, Vec<Block>, Pads, Vec<i64>)> = Vec::new();
    for both in [false, true] {
        rows.push((
            format!("a store on both predecessors of the read: {both}"),
            vec![
                block(0, vec![brif(Cond::Eq, 16)]),
                block(8, written(both, vec![br(24)])),
                block(16, vec![stack_store(31, 0, 8), br(24)]),
                block(24, vec![returns_slot()]),
            ],
            Vec::new(),
            if both { vec![] } else { vec![0] },
        ));
    }
    for (name, branch) in [
        (
            "a switch default edge",
            Stmt::Switch {
                index: Expr::reg(0, 64),
                cases: vec![(0, 8)],
                default: Some(16),
                at: None,
            },
        ),
        (
            "a flag branch edge",
            Stmt::BrifFlags {
                cond: Cond::Eq,
                target: 16,
                at: None,
            },
        ),
    ] {
        rows.push((
            format!("{name} around the store"),
            vec![
                block(0, vec![branch]),
                block(8, vec![stack_store(31, 0, 8), br(24)]),
                block(16, vec![br(24)]),
                block(24, vec![returns_slot()]),
            ],
            Vec::new(),
            vec![0],
        ));
    }
    rows.push((
        "a branch to an unknown target before the read".to_owned(),
        vec![
            block(
                0,
                vec![Stmt::Br {
                    target: None,
                    at: None,
                }],
            ),
            block(8, vec![returns_slot()]),
        ],
        Vec::new(),
        vec![0],
    ));
    for (stored, loaded, needed) in [(8, 8, false), (4, 8, true), (1, 8, true), (8, 4, false)] {
        rows.push((
            format!("a {stored}-byte store before a {loaded}-byte read on entry"),
            vec![
                block(
                    0,
                    vec![
                        stack_store(31, 0, stored),
                        stack_assign(12, stack_load(31, 0, loaded)),
                        br(8),
                    ],
                ),
                block(8, vec![stack_assign(31, Expr::reg(0, 64)), indirect()]),
            ],
            Vec::new(),
            if needed { vec![0] } else { vec![] },
        ));
    }
    for early in [false, true] {
        let mut first = Vec::new();
        if early {
            first.push(stack_assign(12, stack_load(31, 0, 8)));
        }
        first.extend([
            opaque(vec![31]),
            stack_assign(13, stack_load(31, 16, 8)),
            br(8),
        ]);
        rows.push((
            format!("a read before an opaque stack pointer change: {early}"),
            vec![block(0, first), block(8, vec![indirect()])],
            Vec::new(),
            if early { vec![0] } else { vec![] },
        ));
    }
    for indirect_exit in [false, true] {
        for changed_sp in [false, true] {
            let mut unknown = Vec::new();
            if changed_sp {
                unknown.push(stack_assign(31, stack_address(31, 16)));
            }
            unknown.push(if indirect_exit {
                indirect()
            } else {
                Stmt::Br {
                    target: None,
                    at: None,
                }
            });
            rows.push((
                format!(
                    "an unknown predecessor, indirect {indirect_exit}, stack pointer changed {changed_sp}"
                ),
                vec![
                    block(0, vec![brif(Cond::Eq, 16)]),
                    block(8, vec![stack_store(31, 0, 8), br(24)]),
                    block(16, unknown),
                    block(24, vec![returns_slot()]),
                ],
                Vec::new(),
                if changed_sp { vec![] } else { vec![0] },
            ));
        }
    }
    for before in [false, true] {
        rows.push((
            format!("an indirect branch into the read, written before it: {before}"),
            vec![
                block(0, written(before, vec![indirect()])),
                block(8, vec![returns_slot()]),
            ],
            Vec::new(),
            if before { vec![] } else { vec![0] },
        ));
    }
    for both in [false, true] {
        rows.push((
            format!("the normal and the exception path both store: {both}"),
            vec![
                block(0, vec![test_call()]),
                block(4, vec![stack_store(31, 0, 8), br(12)]),
                block(8, written(both, vec![br(12)])),
                block(12, vec![returns_slot()]),
            ],
            vec![(8, vec![(0, 4)])],
            if both { vec![] } else { vec![0] },
        ));
    }
    for before in [false, true] {
        for second_call in [false, true] {
            let mut first = written(before, vec![test_call(), stack_store(31, 0, 8)]);
            if second_call {
                first.push(test_call());
            }
            first.push(br(16));
            rows.push((
                format!(
                    "a landing pad meets the state at the call, stored before {before}, second call {second_call}"
                ),
                vec![
                    block(0, first),
                    block(8, vec![br(16)]),
                    block(16, vec![returns_slot()]),
                ],
                vec![(8, vec![(0, 8)])],
                if before { vec![] } else { vec![0] },
            ));
        }
    }
    for second_call in [false, true] {
        let mut first = vec![test_call(), stack_assign(31, stack_address(31, 16))];
        if second_call {
            first.push(test_call());
        }
        rows.push((
            format!("a landing pad takes the frame at its call, second call {second_call}"),
            vec![
                block(0, first),
                block(8, vec![stack_assign(31, stack_address(31, -16)), br(24)]),
                block(16, vec![br(24)]),
                block(24, vec![returns_slot()]),
            ],
            vec![(16, vec![(0, 8)])],
            if second_call { vec![] } else { vec![0] },
        ));
    }
    rows.push((
        "a landing pad outside the function".to_owned(),
        vec![
            block(0, vec![test_call(), stack_store(31, 0, 8)]),
            block(8, vec![returns_slot()]),
        ],
        vec![(0x100, vec![(0, 8)])],
        vec![0],
    ));
    for before in [false, true] {
        rows.push((
            format!("a loop that stores after its read, stored before it: {before}"),
            vec![
                block(0, written(before, vec![br(8)])),
                block(
                    8,
                    vec![
                        stack_assign(9, stack_load(31, 0, 8)),
                        stack_store(31, 0, 8),
                        brif(Cond::Ne, 8),
                    ],
                ),
                block(
                    16,
                    vec![Stmt::Ret {
                        value: Expr::reg(9, 64),
                        at: None,
                    }],
                ),
            ],
            Vec::new(),
            if before { vec![] } else { vec![0] },
        ));
    }
    for before in [false, true] {
        rows.push((
            format!("an exception range over two calls, stored before the first: {before}"),
            vec![
                block(0, written(before, vec![test_call()])),
                block(8, vec![stack_store(31, 0, 8)]),
                block(16, vec![test_call(), br(32)]),
                block(24, vec![br(32)]),
                block(32, vec![returns_slot()]),
            ],
            vec![(24, vec![(0, 24)])],
            if before { vec![] } else { vec![0] },
        ));
    }
    rows.push((
        "a loop back to the entry that stores after its read".to_owned(),
        vec![
            block(
                0,
                vec![
                    stack_assign(9, stack_load(31, 0, 8)),
                    stack_store(31, 0, 8),
                    brif(Cond::Ne, 0),
                ],
            ),
            block(
                8,
                vec![Stmt::Ret {
                    value: Expr::reg(9, 64),
                    at: None,
                }],
            ),
        ],
        Vec::new(),
        vec![0],
    ));
    for unknown in [false, true] {
        let mut first = vec![test_call()];
        if unknown {
            first.push(opaque(Vec::new()));
        }
        first.extend([stack_store(31, 0, 8), br(16)]);
        rows.push((
            format!("an opaque instruction between the call and the store: {unknown}"),
            vec![
                block(0, first),
                block(8, vec![returns_slot()]),
                block(16, vec![returns_slot()]),
            ],
            vec![(8, vec![(0, 8)])],
            if unknown { vec![] } else { vec![0] },
        ));
    }
    for (name, blocks, pads, expected) in rows {
        assert_eq!(stack_argument_offsets(&blocks, &pads), expected, "{name}");
    }
}

#[test]
fn a_bit_scan_does_not_read_the_register_it_leaves_unchanged() {
    // rdx = rsi == 0 ? rdx : scan(rsi), as `bsf rdx, rsi` leaves rdx
    // unchanged for a zero source; rdx is read only where it is not.
    let (rdi, rsi, rdx) = (7, 6, 2);
    let lowest = |source| {
        Expr::apply(
            vlk_ir::ir::Operation::CountTrailingZeros(64),
            vec![Expr::reg(source, 64)],
        )
    };
    let highest = Expr::bin(
        BinOp::Sub,
        Expr::Const(63),
        Expr::apply(
            vlk_ir::ir::Operation::CountLeadingZeros(64),
            vec![Expr::reg(rsi, 64)],
        ),
    );
    for (name, count, reads_rdx) in [
        ("the lowest set bit", lowest(rsi), false),
        ("the highest set bit", highest, false),
        ("a scan of another register", lowest(rdi), true),
        ("no scan", Expr::reg(rdi, 64), true),
    ] {
        let blocks = [Block {
            start: 0,
            stmts: vec![
                Stmt::Assign {
                    dest: RegRef {
                        index: rdx,
                        width: 64,
                    },
                    value: Expr::Select {
                        cond: vlk_ir::ir::Cond::Eq,
                        lhs: Box::new(Expr::reg(rsi, 64)),
                        rhs: Box::new(Expr::Const(0)),
                        then: Box::new(Expr::reg(rdx, 64)),
                        els: Box::new(count),
                    },
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::reg(rdx, 64),
                    at: None,
                },
            ],
        }];
        let signature = recover(&blocks, Isa::X86_64, Convention::SysV, false);
        assert_eq!(
            signature.params.iter().any(|param| param.index == rdx),
            reads_rdx,
            "{name}"
        );
    }
}

#[test]
fn a_system_call_reads_the_arguments_its_number_takes() {
    use vlk_ir::ir::{Expr, RegRef, Stmt};
    use vlk_types::types::{CallKind, Convention};
    let call = Stmt::Call {
        kind: CallKind::Syscall,
        target: None,
        through: None,
        convention: Convention::SyscallX86,
        args: None,
        floats_named: true,
        clobbers: None,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::SyscallX86,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    };
    let returns = Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    };
    let number = |value: Expr| Stmt::Assign {
        dest: RegRef {
            index: 0,
            width: 64,
        },
        value,
        at: None,
    };
    let parameters = |stmts: Vec<Stmt>| -> Vec<u16> {
        let blocks = [vlk_ir::ir::Block { start: 0, stmts }];
        super::recover(&blocks, Isa::X86_64, Convention::SysV, false)
            .params
            .iter()
            .map(|param| param.index)
            .collect()
    };
    // write takes three arguments: rdi, rsi and rdx.
    assert_eq!(
        parameters(vec![number(Expr::Const(1)), call.clone(), returns.clone()]),
        [7, 6, 2]
    );
    // getpid takes none, and a call whose number is not known is left
    // as it was.
    assert_eq!(
        parameters(vec![number(Expr::Const(39)), call.clone(), returns.clone()]),
        [0u16; 0]
    );
    assert_eq!(
        parameters(vec![
            number(Expr::Const(9999)),
            call.clone(),
            returns.clone()
        ]),
        [0u16; 0]
    );
    // A function that sets no number passes on its own: the kernel's
    // fourth argument, r10, is no parameter register, so the first three
    // and the last two are read.
    assert_eq!(parameters(vec![call, returns]), [7, 6, 2, 1, 8, 9]);
}

#[test]
fn registers_passed_on_to_a_call_of_unknown_arguments_are_parameters() {
    use vlk_ir::ir::{Expr, RegRef, Stmt};
    use vlk_types::types::{CallKind, Convention};
    let through = Expr::Load {
        addr: Box::new(Expr::Const(0x4000)),
        width: 8,
        signed: false,
    };
    let call = Stmt::Call {
        kind: CallKind::Invoke,
        target: None,
        through: Some(through),
        convention: Convention::SysV,
        args: None,
        floats_named: true,
        clobbers: None,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::SysV,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    };
    let set = |index: u16| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value: Expr::Const(3),
        at: None,
    };
    let returns = Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    };
    let parameters = |stmts: Vec<Stmt>| -> Vec<u16> {
        let blocks = [vlk_ir::ir::Block { start: 0, stmts }];
        super::recover(&blocks, Isa::X86_64, Convention::SysV, false)
            .params
            .iter()
            .map(|param| param.index)
            .collect()
    };
    // The block sets the third argument, rdx: the call takes the first
    // two, rdi and rsi, as the function got them.
    assert_eq!(
        parameters(vec![set(2), call.clone(), returns.clone()]),
        [7, 6]
    );
    assert_eq!(parameters(vec![call.clone(), returns.clone()]), [0u16; 0]);
    assert_eq!(
        parameters(vec![set(2), set(7), set(6), call.clone(), call, returns]),
        [0u16; 0]
    );
}

#[test]
fn a_result_address_read_on_entry_is_the_last_parameter_where_it_is_no_argument() {
    // [x8] = x0; ret x0
    let blocks = vec![Block {
        start: 0,
        stmts: vec![
            Stmt::Store {
                addr: Expr::reg(8, 64),
                value: Expr::reg(0, 64),
                width: 8,
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ],
    }];
    let params = |convention| {
        let signature = recover(&blocks, Isa::AArch64, convention, false);
        (
            signature
                .params
                .iter()
                .map(|param| param.index)
                .collect::<Vec<_>>(),
            signature.indirect_result,
        )
    };
    assert_eq!(params(Convention::Aapcs64), (vec![0, 8], true));
    // Go passes arguments in x8 too.
    assert!(!params(Convention::GoArm64).1);
}

#[test]
fn stack_arguments_read_through_are_pointers_to_what_is_read() {
    // cdecl: the first argument is loaded and indexed by a local count,
    // the second is only compared, the third is read through directly, and
    // the fourth and fifth are added to each other before a read.
    let mask = |value: Expr| Expr::bin(BinOp::And, value, Expr::Const(0xffff_ffff));
    let argument = |offset: i64| mask(stack_load(4, offset, 4));
    let byte = |addr: Expr| Expr::Load {
        addr: Box::new(mask(addr)),
        width: 1,
        signed: false,
    };
    let blocks = vec![Block {
        start: 0,
        stmts: vec![
            stack_assign(0, argument(4)),
            stack_assign(1, argument(-8)),
            stack_assign(
                2,
                byte(Expr::bin(
                    BinOp::Add,
                    mask(Expr::reg(0, 64)),
                    mask(Expr::reg(1, 64)),
                )),
            ),
            stack_assign(
                3,
                Expr::Select {
                    cond: vlk_ir::ir::Cond::Eq,
                    lhs: Box::new(argument(8)),
                    rhs: Box::new(Expr::Const(3)),
                    then: Box::new(Expr::Const(1)),
                    els: Box::new(Expr::Const(0)),
                },
            ),
            stack_assign(
                6,
                Expr::Load {
                    addr: Box::new(mask(Expr::bin(BinOp::Add, argument(12), Expr::Const(2)))),
                    width: 2,
                    signed: false,
                },
            ),
            stack_assign(7, byte(Expr::bin(BinOp::Add, argument(16), argument(20)))),
            Stmt::Ret {
                value: Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::reg(3, 64)),
                    Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::reg(7, 64)),
                ),
                at: None,
            },
        ],
    }];
    let signature = recover(&blocks, Isa::I386, Convention::Cdecl, false);
    assert_eq!(signature.stack, vec![4, 8, 12, 16, 20]);
    assert_eq!(
        signature.stack_pointees,
        vec![Some(1), None, Some(2), None, None]
    );
}

#[test]
fn a_parameter_handed_on_where_a_callee_takes_a_pointer_is_one() {
    // rdi goes to a callee directly, rsi through a spill slot, and rdx to
    // a position the callee does not take a pointer at.
    let convention = Convention::of(Isa::X86_64, Format::Elf, false);
    let slot = stack_address(4, -8);
    let blocks = vec![Block {
        start: 0,
        stmts: vec![
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(6, 64),
                width: 8,
                at: None,
            },
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention,
                args: Some(vec![
                    Expr::reg(7, 64),
                    Expr::Load {
                        addr: Box::new(slot),
                        width: 8,
                        signed: false,
                    },
                    Expr::reg(2, 64),
                ]),
                floats_named: false,
                outputs: vlk_ir::ir::fallback_call_outputs(convention, Isa::X86_64, None),
                clobbers: None,
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ],
    }];
    let mut signature = recover(&blocks, Isa::X86_64, convention, false);
    let types = |signature: &super::Signature| -> Vec<(u16, String)> {
        signature
            .params
            .iter()
            .map(|param| (param.index, param.ty.to_string()))
            .collect()
    };
    let before = types(&signature);
    super::hand_on_pointers(&blocks, Isa::X86_64, &mut signature.params, &|_| 0);
    assert_eq!(types(&signature), before);
    super::hand_on_pointers(&blocks, Isa::X86_64, &mut signature.params, &|target| {
        if target == 0x1000 { 0b011 } else { 0 }
    });
    assert_eq!(
        types(&signature),
        vec![
            (7, "void *".to_owned()),
            (6, "void *".to_owned()),
            (2, "uint64_t".to_owned())
        ]
    );
    // A pointer handed on where the callee reads a C string points at
    // characters; an integer does not become one.
    super::hand_on_strings(&blocks, Isa::X86_64, &mut signature.params, &|target| {
        if target == 0x1000 { 0b101 } else { 0 }
    });
    assert_eq!(
        types(&signature),
        vec![
            (7, "char *".to_owned()),
            (6, "void *".to_owned()),
            (2, "uint64_t".to_owned())
        ]
    );
}

#[test]
fn a_store_stored_over_before_any_read_reads_no_argument() {
    // push rdx (only to align the stack); rdx = 7; [rsp] = rdi; ret
    let rsp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = Expr::bin(BinOp::Sub, Expr::reg(rsp, 64), Expr::Const(8));
    let body = |overwrite: bool| {
        let mut stmts = vec![
            Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(2, 64),
                width: 8,
                at: None,
            },
            Stmt::Assign {
                dest: RegRef {
                    index: 2,
                    width: 64,
                },
                value: Expr::Const(7),
                at: None,
            },
        ];
        if overwrite {
            stmts.push(Stmt::Store {
                addr: slot.clone(),
                value: Expr::reg(7, 64),
                width: 8,
                at: None,
            });
        }
        stmts.push(Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        });
        recover(
            &[Block { start: 0, stmts }],
            Isa::X86_64,
            Convention::SysV,
            false,
        )
    };
    let params = |overwrite| {
        body(overwrite)
            .params
            .iter()
            .map(|param| param.index)
            .collect::<Vec<_>>()
    };
    assert_eq!(params(true), vec![7]);
    // Kept, the stored value may be read by whoever reads the slot.
    assert!(params(false).contains(&2));
}

#[test]
fn a_variadic_call_without_a_format_reads_its_fixed_arguments() {
    let image = vlk_loader::loader::Image::from_code(Isa::AArch64, 0, Vec::new());
    // A stub that jumps on to open(path, flags, ...) passes its own two.
    let call = crate::lift::call(
        vlk_types::types::CallKind::Tail,
        &image,
        &|_| Default::default(),
        Some(0x1000),
        0,
    );
    let params = |name: &'static str| {
        super::recover_with(
            &[Block {
                start: 0,
                stmts: vec![call.clone()],
            }],
            &[],
            Isa::AArch64,
            Convention::Aapcs64,
            false,
            &|_| vlk_prototypes::prototypes::of(name, false),
        )
        .params
        .iter()
        .map(|param| param.index)
        .collect::<Vec<_>>()
    };
    assert_eq!(params("open"), [0, 1]);
    assert_eq!(params("printf"), Vec::<u16>::new());
}

#[test]
fn a_spill_slot_holds_no_argument_past_an_instruction_that_writes_memory_unseen() {
    // [sp - 8] = x1; then dc zva or stxr through x2, either of which may
    // write the slot; then a call that takes a pointer from the slot.
    let isa = Isa::AArch64;
    let convention = Convention::Aapcs64;
    let slot = stack_address(vlk_arch::arch::stack_pointer(isa), -8);
    let unseen = [
        None,
        Some((vlk_ir::ir::MachineInstruction::ArmCacheZero, vec![])),
        Some((
            vlk_ir::ir::MachineInstruction::ArmExclusive {
                load: false,
                width: 8,
                pair: false,
                ordered: false,
            },
            vec![RegRef {
                index: 3,
                width: 32,
            }],
        )),
    ];
    for writer in unseen {
        let mut stmts = vec![Stmt::Store {
            addr: slot.clone(),
            value: Expr::reg(1, 64),
            width: 8,
            at: None,
        }];
        let written = writer.is_some();
        if let Some((instruction, outputs)) = writer {
            let mut inputs = vec![Expr::reg(2, 64)];
            if !outputs.is_empty() {
                inputs.push(Expr::reg(4, 64));
            }
            stmts.push(Stmt::Machine {
                at: None,
                instruction,
                inputs,
                outputs,
            });
        }
        stmts.extend([
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: Some(0x1000),
                through: None,
                convention,
                args: Some(vec![Expr::Load {
                    addr: Box::new(slot.clone()),
                    width: 8,
                    signed: false,
                }]),
                floats_named: false,
                outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, None),
                clobbers: None,
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            },
        ]);
        let blocks = vec![Block { start: 0, stmts }];
        let mut signature = recover(&blocks, isa, convention, false);
        super::hand_on_pointers(&blocks, isa, &mut signature.params, &|target| {
            u32::from(target == 0x1000)
        });
        let handed = signature
            .params
            .iter()
            .find(|param| param.index == 1)
            .is_some_and(|param| param.ty.is_pointer());
        assert_eq!(handed, !written, "{:?}", signature.params);
    }
}

#[test]
fn a_result_register_only_returned_is_no_register_parameter() {
    // A function known only from calls to it, which returns at once, takes
    // no rax; one that stores rax first, or returns a value computed from
    // it, takes it.
    let ret = Stmt::Ret {
        value: Expr::reg(0, 64),
        at: None,
    };
    let store = Stmt::Store {
        addr: Expr::reg(1, 64),
        value: Expr::reg(0, 64),
        width: 8,
        at: None,
    };
    let incremented = Stmt::Ret {
        value: Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(0, 64), Expr::Const(1)),
        at: None,
    };
    for (stmts, takes) in [
        (vec![ret.clone()], false),
        (vec![store, ret], true),
        (vec![incremented], true),
    ] {
        let blocks = vec![Block { start: 0, stmts }];
        let mut signature = recover(&blocks, Isa::X86_64, Convention::Win64, false);
        super::add_register_parameters(
            &mut signature,
            &blocks,
            &[],
            Isa::X86_64,
            Convention::Win64,
            &|_| None,
            super::Typing::Untyped,
        );
        let takes_rax = signature.params.iter().any(|param| param.index == 0);
        assert_eq!(takes_rax, takes);
    }
}

/// Under cdecl an eight-byte read of the caller's frame, as a vector move
/// copies two words with, reads the arguments of both slots.
#[test]
fn an_eight_byte_read_of_two_i386_slots_reads_both_arguments() {
    let esp = vlk_arch::arch::stack_pointer(Isa::I386);
    let blocks = vec![Block {
        start: 0,
        stmts: vec![
            stack_assign(0, stack_load(esp, 4, 8)),
            stack_assign(1, stack_load(esp, 12, 8)),
            Stmt::Ret {
                value: Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::reg(1, 64)),
                at: None,
            },
        ],
    }];
    let frame = super::stack_arguments(&blocks, &[], Isa::I386, Convention::Cdecl);
    assert_eq!(frame.offsets, vec![4, 8, 12, 16]);
}

#[test]
fn a_windows_stack_argument_follows_the_four_register_places() {
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let read = |offset| {
        let mut signature = recover(
            &[Block {
                start: 0,
                stmts: vec![Stmt::Ret {
                    value: Expr::bin(BinOp::Add, Expr::reg(1, 64), stack_load(sp, offset, 4)),
                    at: None,
                }],
            }],
            Isa::X86_64,
            Convention::Win64,
            false,
        );
        super::declare_registers_before_stack(&mut signature, Isa::X86_64, Convention::Win64);
        let registers: Vec<u16> = signature.params.iter().map(|param| param.index).collect();
        (registers, signature.stack)
    };
    assert_eq!(read(40), (Convention::Win64.arguments().to_vec(), vec![40]));
    // The space reserved for the register arguments holds none of the others.
    assert_eq!(read(16), (vec![1], Vec::new()));
}

#[test]
fn a_register_stored_whole_with_the_ones_before_it_is_no_argument() {
    let vector = |number: u16| vlk_arch::arch::aarch64::V0 + 2 * number;
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let set = |number: u16| {
        [0, 1].map(|half| Stmt::Assign {
            dest: RegRef {
                index: vector(number) + half,
                width: 64,
            },
            value: Expr::Const(1),
            at: Some(0),
        })
    };
    // st1 {v2.2d, v3.2d}, [sp]
    let store = |halves: &[(u16, u16)]| -> Vec<Stmt> {
        halves
            .iter()
            .enumerate()
            .map(|(place, (number, half))| Stmt::Store {
                addr: Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(8 * place as u64)),
                value: Expr::reg(vector(*number) + half, 64),
                width: 8,
                at: Some(4),
            })
            .collect()
    };
    let whole = store(&[(2, 0), (2, 1), (3, 0), (3, 1)]);
    let ret = |value| Stmt::Ret { value, at: None };
    let done = vec![ret(Expr::Const(0))];
    let params = |parts: &[&[Stmt]]| params_of(parts.concat(), Isa::AArch64);
    let all = [0, 1, 2, 3].map(vector).to_vec();
    assert!(params(&[&set(2), &whole, &done]).is_empty());
    let mut call = test_call();
    if let Stmt::Call { args, .. } = &mut call {
        *args = None;
    }
    assert!(params(&[&set(2), &whole, &[call], &done]).is_empty());
    // The register is used for something else later.
    let reused = [ret(Expr::reg(vector(3), 64))];
    assert!(params(&[&set(2), &whole, &set(3), &reused]).is_empty());
    // An argument is stored without the upper half of its register.
    let low = store(&[(2, 0), (2, 1), (3, 0)]);
    assert_eq!(params(&[&set(2), &low, &done]), all);
    // The register before it comes from the caller too.
    assert_eq!(params(&[&whole, &done]), all);
    // The value is used besides.
    let used = [ret(Expr::reg(vector(3), 64))];
    assert_eq!(params(&[&set(2), &whole, &used]), all);
}
