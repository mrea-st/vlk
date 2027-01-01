use super::{recover, recover_with};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::{BinOp, Block, Call, Expr, RegRef, Stmt, StmtKind};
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
                    Stmt::from(Call {
                        floats_named: true,
                        clobbers,
                        outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, clobbers),
                        ..Call::to(0x1000, convention).with_args(Vec::new())
                    }),
                    Stmt::store(Expr::number(0x2000), Expr::reg(register, 32), 4),
                    Stmt::ret(Expr::number(0)),
                ],
            }];
            let signature = recover(&blocks, isa, convention, false);
            assert_eq!(signature.params.len(), if preserved { 2 } else { 0 });
        }
    }
}

#[test]
fn a_temporary_holds_no_constant_after_an_unknown_value_replaces_it() {
    let temporary = RegRef::new(vlk_ir::ir::TEMP_BASE, 32);
    let load = Expr::load(Expr::number(0x2000), 4);
    let machine = vlk_ir::ir::MachineInstruction::Cpuid;
    for replaced in [
        Stmt::assign(temporary, load),
        Stmt::machine(machine, Vec::new(), vec![temporary]),
    ] {
        let blocks = [
            Block {
                start: 0,
                stmts: vec![
                    Stmt::assign(temporary, Expr::number(1)),
                    replaced,
                    Stmt::brif(
                        vlk_ir::ir::Cond::Eq,
                        Expr::reg(temporary.index, 32),
                        Expr::number(0),
                        8,
                    ),
                ],
            },
            Block {
                start: 4,
                stmts: vec![Stmt::assign(RegRef::new(7, 64), Expr::number(3))],
            },
            Block {
                start: 8,
                stmts: vec![
                    Stmt::store(Expr::number(0x2000), Expr::reg(7, 32), 4),
                    Stmt::ret(Expr::number(0)),
                ],
            },
        ];
        let signature = recover(&blocks, Isa::X86_64, Convention::SysV, false);
        assert_eq!(signature.params.len(), 1, "{:?}", blocks[0].stmts[1]);
    }
}

#[test]
fn a_trap_does_not_reach_the_block_after_it() {
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::brif(
                vlk_ir::ir::Cond::Eq,
                Expr::reg(0, 64),
                Expr::number(0),
                8,
            )],
        },
        Block {
            start: 4,
            stmts: vec![
                Stmt::assign(RegRef::new(1, 64), Expr::number(7)),
                Stmt::branch(12),
            ],
        },
        Block {
            start: 8,
            stmts: vec![Stmt::trap()],
        },
        Block {
            start: 12,
            stmts: vec![Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::reg(0, 64),
                Expr::reg(1, 64),
            ))],
        },
    ];

    let signature = recover(
        &blocks,
        Isa::AArch64,
        Convention::of(Isa::AArch64, Format::Elf, false),
        false,
    );

    let params: Vec<RegisterIndex> = signature.params.iter().map(|param| param.index).collect();
    assert_eq!(params, vec![0]);
}

#[test]
fn an_argument_kept_in_a_stack_slot_is_typed_by_its_loads() {
    // `str x0, [sp, #8]`, then x8 holds a count before it holds the
    // argument again and a load goes through it.
    let slot = Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(31, 64), Expr::number(8));
    let assign = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    let load = |addr: Expr, width| Expr::load(addr, width);
    let blocks = vec![Block {
        start: 0,
        stmts: vec![
            Stmt::store(slot.clone(), Expr::reg(0, 64), 8),
            assign(8, Expr::reg(1, 64)),
            assign(
                9,
                Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(8, 64), Expr::number(1)),
            ),
            assign(8, load(slot, 8)),
            assign(10, load(Expr::reg(8, 64), 4)),
            Stmt::ret(Expr::bin(
                vlk_ir::ir::BinOp::Add,
                Expr::reg(9, 64),
                Expr::reg(10, 64),
            )),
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
fn a_register_given_another_value_shows_no_fields_of_the_argument_it_held() {
    let register = |index| RegRef::new(index, 64);
    let [first, second] = [
        Convention::SysV.arguments()[0],
        Convention::SysV.arguments()[1],
    ];
    let blocks = [Block {
        start: 0,
        stmts: vec![
            Stmt::store(Expr::number(0x2000), Expr::reg(second, 32), 4),
            Stmt::assign(register(second), Expr::reg(first, 64)),
            Stmt::assign(register(0), stack_load(second, 0x1c, 4)),
            Stmt::assign(register(second), Expr::number(0x3000)),
            Stmt::assign(register(0), stack_load(second, 0x20, 4)),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    }];
    let signature = recover(&blocks, Isa::X86_64, Convention::SysV, false);
    let fields: Vec<_> = (signature.accesses.iter())
        .map(|access| {
            let offsets: Vec<_> = access.fields.iter().map(|(offset, _)| *offset).collect();
            (access.register, offsets)
        })
        .collect();
    assert_eq!(fields, [(first, vec![0x1c])]);
}

#[test]
fn fields_read_where_a_register_holds_the_argument_on_one_way_are_noted() {
    let argument = Convention::SysV.arguments()[0];
    let register = RegRef::new(argument, 64);
    let blocks = [
        block(0, vec![brif(vlk_ir::ir::Cond::Eq, 8)]),
        block(4, vec![Stmt::assign(register, Expr::number(0x3000))]),
        block(
            8,
            vec![
                Stmt::assign(RegRef::new(0, 64), stack_load(argument, 0x10, 8)),
                Stmt::ret(Expr::reg(0, 64)),
            ],
        ),
    ];
    let signature = recover(&blocks, Isa::X86_64, Convention::SysV, false);
    assert_eq!(signature.accesses.len(), 1);
    assert_eq!(signature.accesses[0].register, argument);
}

#[test]
fn an_argument_saved_and_loaded_anew_within_a_loop_stays_a_pointer() {
    // The loop saves the register that holds the argument, uses it for a count and loads
    // it again; the code after the loop stores through it.
    for kept in [true, false] {
        let slot = Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(31, 64), Expr::number(8));
        let assign = |index, value| Stmt::assign(RegRef::new(index, 64), value);
        let again = Expr::load(slot.clone(), 8);
        let mut body = vec![Stmt::store(slot.clone(), Expr::reg(19, 64), 8)];
        if !kept {
            body.push(Stmt::store(slot, Expr::number(1), 8));
        }
        body.extend([
            assign(19, Expr::number(3)),
            assign(1, Expr::reg(19, 64)),
            assign(19, again),
            Stmt::branch(0x10),
        ]);
        let zero = Expr::number(0);
        let ir = crate::testing::function(
            Isa::AArch64,
            vec![
                vec![assign(19, Expr::reg(0, 64))],
                vec![Stmt::brif(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(1, 64),
                    zero.clone(),
                    0x30,
                )],
                body,
                vec![
                    Stmt::store(Expr::reg(19, 64), zero.clone(), 4),
                    Stmt::ret(zero),
                ],
            ],
        );
        let signature = recover(
            &ir.code.blocks,
            Isa::AArch64,
            Convention::of(Isa::AArch64, Format::Elf, false),
            false,
        );
        assert_eq!(signature.params[0].index, 0);
        assert_eq!(signature.params[0].ty.is_pointer(), kept);
    }
}

#[test]
fn go_assembly_results_follow_the_arguments_read() {
    // The stack pointer kept in r12 across a move to another stack, two
    // arguments read through it, the second a byte, then a result
    // stored and the address of the next handed to a call.
    let load = |base: RegisterIndex, offset: u64, width: u8| {
        Expr::load(
            Expr::bin(
                vlk_ir::ir::BinOp::Add,
                Expr::reg(base, 64),
                Expr::number(offset),
            ),
            width,
        )
    };
    let assign = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    let blocks = vec![Block {
        start: 0,
        stmts: vec![
            assign(12, Expr::reg(4, 64)),
            assign(4, load(0, 0x38, 8)),
            assign(0, load(12, 8, 8)),
            assign(3, load(12, 0x10, 1)),
            assign(4, Expr::reg(12, 64)),
            Stmt::store(
                Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(4, 64), Expr::number(0x18)),
                Expr::reg(0, 64),
                4,
            ),
            assign(
                8,
                Expr::bin(vlk_ir::ir::BinOp::Add, Expr::reg(4, 64), Expr::number(0x20)),
            ),
            Stmt::from(Call {
                outputs: vlk_ir::ir::fallback_call_outputs(
                    Convention::GoAmd64,
                    vlk_base::target::Isa::X86_64,
                    None,
                ),
                ..Call::to(0x2000, Convention::GoAmd64)
                    .with_args(vec![Expr::reg(3, 64), Expr::reg(8, 64)])
            }),
            Stmt::ret(Expr::reg(0, 64)),
        ],
    }];
    let signature = recover(&blocks, Isa::X86_64, Convention::GoAbi0, true);
    assert_eq!(signature.stack, vec![8, 0x10]);
    assert_eq!(signature.stack_widths, vec![8, 1]);
    assert_eq!(signature.stack_results, vec![(0x18, 4), (0x20, 8)]);
}

fn params_of(stmts: Vec<Stmt>, isa: Isa) -> Vec<RegisterIndex> {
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
            stmts: vec![Stmt::ret(Expr::reg(convention.arguments()[2], 32))],
        }];
        let signature = recover(&blocks, isa, convention, false);
        assert_eq!(signature.params.len(), 3, "{isa:?}");
        assert_eq!(signature.params[1].ty, expected, "{isa:?}");
    }
}

/// A value kept over a call for a landing pad is read there; what a call may
/// change is no argument when the landing pad finds it.
#[test]
fn a_landing_pad_reads_what_the_call_keeps() {
    let convention = Convention::SysV;
    let returned = |value| Stmt::ret(value);
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                stack_assign(3, Expr::reg(7, 64)),
                Stmt {
                    at: Some(4),
                    kind: StmtKind::Call(Box::new(Call {
                        clobbers: Some(vlk_types::types::Registers::default()),
                        ..Call::to(0x1000, convention).with_args(Vec::new())
                    })),
                },
                stack_assign(3, Expr::number(0)),
            ],
        },
        Block {
            start: 8,
            stmts: vec![returned(Expr::number(0))],
        },
        Block {
            start: 16,
            stmts: vec![returned(Expr::bin(
                BinOp::Add,
                Expr::reg(3, 64),
                Expr::reg(6, 64),
            ))],
        },
    ];
    let recover = |pad| {
        recover_with(
            &blocks,
            &[(pad, vec![(4, 8)])],
            Isa::X86_64,
            convention,
            false,
            &|_| None,
        )
    };
    let signature = recover(16);
    let inputs = signature.inputs.expect("the landing pad is known");
    assert!(inputs.contains(7));
    assert!(!inputs.contains(3) && !inputs.contains(6), "{inputs:?}");
    assert_eq!(recover(32).inputs, None);
}

#[test]
fn incoming_reads_follow_live_values_across_blocks() {
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                stack_assign(10, Expr::reg(7, 64)),
                stack_assign(11, Expr::reg(1, 64)),
                Stmt::branch(16),
            ],
        },
        Block {
            start: 16,
            stmts: vec![Stmt::ret(Expr::reg(10, 64))],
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
    unknown[1].stmts = vec![Stmt::jump(Expr::reg(10, 64))];
    assert!(
        recover(&unknown, Isa::X86_64, Convention::SysV, false)
            .inputs
            .is_none()
    );
    unknown[1].stmts = vec![Stmt::branch(32)];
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
                    Stmt::ret(Expr::reg(0, 64)),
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
                Stmt::ret(Expr::reg(0, 64)),
            ],
        }],
        Isa::AArch64,
        Convention::GoArm64,
        true,
    );
    assert!(signature.params.iter().any(|param| param.index == 3));
    assert!(signature.inputs.is_some_and(|inputs| inputs.contains(3)));
}

#[test]
fn preserved_tail_call_outputs_are_inputs_only_when_read() {
    use vlk_ir::ir::CallOutput;
    use vlk_types::types::{CallKind, Registers};
    for read in [None, Some(3)] {
        let mut stmts = vec![
            Stmt::from(Call {
                target: Some(0x1000),
                args: Some(vec![Expr::reg(0, 64)]),
                floats_named: true,
                clobbers: Some(Registers::from_low(1)),
                outputs: (0..4)
                    .map(|index| CallOutput {
                        register: index,
                        dest: RegRef::new(index, 64),
                    })
                    .collect(),
                ..Call::new(
                    if read.is_some() {
                        CallKind::Invoke
                    } else {
                        CallKind::Tail
                    },
                    Convention::Aapcs64,
                )
            }),
            Stmt::ret(Expr::number(0)),
        ];
        if let Some(index) = read {
            stmts.insert(
                1,
                Stmt::store(Expr::number(0x2000), Expr::reg(index, 64), 8),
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
        Stmt::assign(
            RegRef::new(1, 64),
            Expr::bin(
                vlk_ir::ir::BinOp::Or,
                Expr::bin(
                    vlk_ir::ir::BinOp::And,
                    Expr::reg(1, 64),
                    Expr::number(!0xff),
                ),
                Expr::bin(vlk_ir::ir::BinOp::And, Expr::reg(7, 64), Expr::number(0xff)),
            ),
        ),
        Stmt::ret(Expr::bin(
            vlk_ir::ir::BinOp::And,
            Expr::reg(1, 64),
            Expr::number(0xff),
        )),
    ];
    assert_eq!(params_of(stmts, Isa::X86_64), vec![7]);
}

fn stack_address(base: RegisterIndex, offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(offset as u64))
}

fn stack_load(base: RegisterIndex, offset: i64, width: u8) -> Expr {
    Expr::load(stack_address(base, offset), width)
}

fn stack_assign(index: RegisterIndex, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(index, 64), value)
}

fn stack_store(base: RegisterIndex, offset: i64, width: u8) -> Stmt {
    Stmt::store(stack_address(base, offset), Expr::number(7), width)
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
fn a_read_past_the_slots_followed_leaves_the_arguments_unknown() {
    let read = |offset| {
        let signature = recover_aapcs_stack(vec![
            stack_assign(9, stack_load(31, 8, 8)),
            stack_assign(10, stack_load(31, offset, 8)),
            Stmt::ret(Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::reg(10, 64))),
        ]);
        (signature.stack.len(), signature.stack_unknown)
    };
    assert_eq!(read(0x1f8), (64, false));
    assert_eq!(read(0x200), (0, true));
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
                Stmt::ret(Expr::reg(12, 64)),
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
                    Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::number(48)),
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
        stmts.push(Stmt::ret(Expr::reg(12, 64)));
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
                stmts: vec![Stmt::ret(value)],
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
    let named = |indices: &[RegisterIndex]| {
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
            Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::number(32)),
        ),
        Stmt::store(stack_address(31, 0), Expr::reg(29, 64), 8),
        Stmt::store(stack_address(31, 8), Expr::reg(30, 64), 8),
        Stmt::store(stack_address(31, 16), Expr::reg(0, 64), 8),
        Stmt::ret(Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Add, stack_load(31, 0, 8), stack_load(31, 8, 8)),
            stack_load(31, 16, 8),
        )),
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
            stmts: vec![Stmt::ret(stack_load(4, 0, 8))],
        }],
        Isa::X86_64,
        Convention::SysV,
        false,
    );
    assert!(signature.stack.is_empty());
}

fn test_call() -> Stmt {
    Stmt::from(Call {
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::Aapcs64,
            vlk_base::target::Isa::AArch64,
            None,
        ),
        ..Call::to(0x1000, Convention::Aapcs64).with_args(Vec::new())
    })
}

fn stack_argument_offsets(blocks: &[Block], pads: &[(u64, Vec<(u64, u64)>)]) -> Vec<i64> {
    super::stack_arguments(blocks, pads, Isa::AArch64, Convention::Aapcs64).offsets
}

#[test]
fn a_bit_the_stack_alignment_leaves_clear_adds_to_the_place_of_an_argument() {
    // ldr x9, [sp]; add x8, sp, #0; orr x8, x8, #8; ldr x10, [x8]
    let place = Expr::bin(BinOp::Or, Expr::reg(8, 64), Expr::number(8));
    let blocks = [Block {
        start: 0,
        stmts: vec![
            stack_assign(9, stack_load(31, 0, 8)),
            stack_assign(8, Expr::reg(31, 64)),
            stack_assign(8, place),
            stack_assign(10, stack_load(8, 0, 8)),
            Stmt::ret(Expr::reg(10, 64)),
        ],
    }];
    assert_eq!(stack_argument_offsets(&blocks, &[]), [0, 8]);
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
                        Stmt::branch(8),
                    ],
                },
                Block {
                    start: 8,
                    stmts: vec![
                        stack_assign(sp, Expr::reg(0, 64)),
                        Stmt::jump(Expr::reg(1, 64)),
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

#[test]
fn go_assembly_shows_the_bytes_of_its_caller_it_uses_unless_a_place_is_lost() {
    use vlk_types::types::CallKind;
    let argument = stack_assign(12, stack_load(4, 8, 4));
    let result = stack_store(4, 16, 8);
    let call = |kind, value| {
        let mut call = Call::new(kind, Convention::GoAbi0);
        call.target = Some(0x100);
        call.args = Some(vec![value]);
        Stmt::from(call)
    };
    let rounded = Expr::bin(BinOp::And, Expr::reg(4, 64), Expr::number(!15));
    for (row, stmts, bytes) in [
        ("an argument", vec![argument.clone()], Some(4)),
        ("a result", vec![argument.clone(), result], Some(16)),
        (
            "its own frame below a rounded stack pointer",
            vec![
                argument.clone(),
                stack_assign(4, stack_address(4, -32)),
                stack_assign(4, rounded),
                stack_store(4, 8, 8),
            ],
            Some(4),
        ),
        (
            "a result past a stack pointer read back",
            vec![
                argument.clone(),
                stack_assign(3, Expr::reg(4, 64)),
                stack_assign(4, stack_load(3, -64, 8)),
                stack_store(4, 16, 8),
            ],
            Some(16),
        ),
        (
            "a store past another stack pointer",
            vec![
                argument.clone(),
                stack_assign(3, Expr::reg(4, 64)),
                stack_assign(4, stack_load(3, -64, 8)),
                stack_store(4, 16, 8),
                stack_assign(4, Expr::reg(3, 64)),
            ],
            None,
        ),
        (
            "a call of a value",
            vec![argument.clone(), call(CallKind::Invoke, Expr::number(1))],
            Some(4),
        ),
        (
            "the address of an argument handed on",
            vec![
                argument.clone(),
                call(CallKind::Invoke, stack_address(4, 8)),
            ],
            None,
        ),
        (
            "a jump to another function",
            vec![argument, call(CallKind::Tail, Expr::number(1))],
            None,
        ),
    ] {
        let mut stmts = stmts;
        stmts.push(Stmt::ret(Expr::reg(0, 64)));
        let blocks = [Block { start: 0, stmts }];
        let frame = super::stack_arguments(&blocks, &[], Isa::X86_64, Convention::GoAbi0);
        assert_eq!(frame.bytes, bytes, "{row}");
    }
}

/// A callee that runs on an aligned stack, where the caller keeps its own stack pointer.
#[test]
fn a_result_stored_after_the_stack_pointer_is_taken_back_is_found() {
    let sp = || Expr::reg(4, 64);
    let past = |by: i64| Expr::unfolded(BinOp::Add, sp(), Expr::number(by as u64));
    let set = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    let load = |addr| Expr::load(addr, 8);
    let frame = |popped: i64| {
        let aligned = Expr::unfolded(BinOp::And, sp(), Expr::number(!15));
        let stmts = vec![
            set(4, past(-24)),
            set(7, load(past(32))),
            set(3, sp()),
            set(4, aligned),
            Stmt::store(sp(), Expr::reg(3, 64), 8),
            Stmt::from(Call::new(
                vlk_types::types::CallKind::Invoke,
                Convention::SysV,
            )),
            set(4, load(sp())),
            Stmt::store(past(40), Expr::reg(0, 64), 8),
            set(4, past(popped)),
            Stmt::ret(Expr::reg(0, 64)),
        ];
        let blocks = [Block { start: 0, stmts }];
        super::stack_arguments(&blocks, &[], Isa::X86_64, Convention::GoAbi0)
    };
    let found = frame(24);
    assert_eq!((found.offsets, found.results), (vec![8], vec![(16, 8)]));
    // One that leaves the store below the caller's frame.
    assert_eq!(frame(48).results, vec![]);
}

/// The incoming stack slots that one block of 64-bit Arm code reads as
/// arguments.
#[test]
fn stack_slot_reads() {
    let returning = |value| Stmt::ret(value);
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
            Stmt::store(stack_address(31, 0), stack_load(31, 0, 8), 8),
            returning(Expr::number(0)),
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
                Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::number(32)),
            ),
            stack_assign(29, Expr::reg(31, 64)),
            dynamic(),
            returning(stack_load(29, 32, 8)),
        ],
        vec![0],
    ));
    rows.push((
        "a read at an unknown index".to_owned(),
        vec![returning(Expr::load(
            Expr::bin(BinOp::Add, Expr::reg(31, 64), Expr::reg(1, 64)),
            8,
        ))],
        vec![],
    ));
    for (index, survives) in [(9, false), (19, true)] {
        rows.push((
            format!("a stack address held in x{index} across a call"),
            vec![
                stack_assign(index, stack_address(31, 0)),
                Stmt::from(Call {
                    outputs: vlk_ir::ir::fallback_call_outputs(
                        Convention::Aapcs64,
                        vlk_base::target::Isa::AArch64,
                        None,
                    ),
                    ..Call::to(0x2000, Convention::Aapcs64).with_args(vec![])
                }),
                returning(stack_load(index, 0, 8)),
            ],
            if survives { vec![0] } else { vec![] },
        ));
    }
    for preserved in [false, true] {
        let destination = vlk_ir::ir::VARIABLE_BASE;
        let mut call = test_call();
        let Some(Call {
            outputs, clobbers, ..
        }) = call.call_mut()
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
            dest: RegRef::new(destination, 64),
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
            Stmt::assign(RegRef::new(29, 32), Expr::reg(31, 64)),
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
    Stmt::branch(target)
}

fn brif(cond: vlk_ir::ir::Cond, target: u64) -> Stmt {
    Stmt::brif(cond, Expr::reg(0, 64), Expr::number(0), target)
}

fn indirect() -> Stmt {
    Stmt::jump(Expr::reg(1, 64))
}

fn opaque(writes: Vec<RegisterIndex>) -> Stmt {
    Stmt::from(StmtKind::Unsupported {
        text: "opaque".to_owned(),
        writes: Some(writes),
        reads: None,
    })
}

/// The return of the incoming stack slot at offset 0.
fn returns_slot() -> Stmt {
    Stmt::ret(stack_load(31, 0, 8))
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
            Stmt::from(StmtKind::Switch {
                width: 64,
                index: Expr::reg(0, 64),
                cases: vec![(0, 8)],
                default: Some(16),
                open: false,
            }),
        ),
        ("a flag branch edge", Stmt::branch_on_flags(Cond::Eq, 16)),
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
    for around in [false, true] {
        let mut cases = vec![(0, 8)];
        if around {
            cases.push((1, 16));
        }
        let table = Stmt::from(StmtKind::Switch {
            width: 64,
            index: Expr::reg(0, 64),
            cases,
            default: None,
            open: true,
        });
        rows.push((
            format!("a switch with unknown cases, a known one around the store: {around}"),
            vec![
                block(0, vec![table]),
                block(8, vec![stack_store(31, 0, 8), br(16)]),
                block(16, vec![returns_slot()]),
            ],
            Vec::new(),
            if around { vec![0] } else { vec![] },
        ));
    }
    rows.push((
        "a branch to an unknown target before the read".to_owned(),
        vec![block(0, vec![indirect()]), block(8, vec![returns_slot()])],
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
    for changed_sp in [false, true] {
        let mut unknown = Vec::new();
        if changed_sp {
            unknown.push(stack_assign(31, stack_address(31, 16)));
        }
        unknown.push(indirect());
        rows.push((
            format!("an unknown predecessor, stack pointer changed {changed_sp}"),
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
                block(16, vec![Stmt::ret(Expr::reg(9, 64))]),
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
            block(8, vec![Stmt::ret(Expr::reg(9, 64))]),
        ],
        Vec::new(),
        vec![0],
    ));
    for writes in [None, Some(Vec::new()), Some(vec![31])] {
        let moved = writes.as_ref().is_some_and(|writes| !writes.is_empty());
        let mut first = vec![test_call()];
        first.extend(writes.clone().map(opaque));
        first.extend([stack_store(31, 0, 8), br(16)]);
        rows.push((
            format!("an opaque instruction between the call and the store: {writes:?}"),
            vec![
                block(0, first),
                block(8, vec![returns_slot()]),
                block(16, vec![returns_slot()]),
            ],
            vec![(8, vec![(0, 8)])],
            if moved { vec![] } else { vec![0] },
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
        Expr::number(63),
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
                Stmt::assign(
                    RegRef::new(rdx, 64),
                    Expr::choice(
                        vlk_ir::ir::Cond::Eq,
                        Expr::reg(rsi, 64),
                        Expr::number(0),
                        Expr::reg(rdx, 64),
                        count,
                    ),
                ),
                Stmt::ret(Expr::reg(rdx, 64)),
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
    use vlk_ir::ir::{Call, Expr, RegRef, Stmt};
    use vlk_types::types::{CallKind, Convention};
    let call = Stmt::from(Call {
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::SyscallX86,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        ..Call::new(CallKind::Syscall, Convention::SyscallX86)
    });
    let returns = Stmt::ret(Expr::reg(0, 64));
    let number = |value: Expr| Stmt::assign(RegRef::new(0, 64), value);
    let parameters = |stmts: Vec<Stmt>| -> Vec<RegisterIndex> {
        let blocks = [vlk_ir::ir::Block { start: 0, stmts }];
        super::recover(&blocks, Isa::X86_64, Convention::SysV, false)
            .params
            .iter()
            .map(|param| param.index)
            .collect()
    };
    // write takes three arguments: rdi, rsi and rdx.
    assert_eq!(
        parameters(vec![number(Expr::number(1)), call.clone(), returns.clone()]),
        [7, 6, 2]
    );
    // getpid takes none, and a call whose number is not known is left
    // as it was.
    assert_eq!(
        parameters(vec![
            number(Expr::number(39)),
            call.clone(),
            returns.clone()
        ]),
        [0; 0]
    );
    assert_eq!(
        parameters(vec![
            number(Expr::number(9999)),
            call.clone(),
            returns.clone()
        ]),
        [0; 0]
    );
    // A function that sets no number passes on its own: the kernel's
    // fourth argument, r10, is no parameter register, so the first three
    // and the last two are read.
    assert_eq!(parameters(vec![call, returns]), [7, 6, 2, 1, 8, 9]);
}

#[test]
fn registers_passed_on_to_a_call_of_unknown_arguments_are_parameters() {
    use vlk_ir::ir::{Call, Expr, RegRef, Stmt};
    use vlk_types::types::{CallKind, Convention};
    let through = Expr::load(Expr::number(0x4000), 8);
    let call = Stmt::from(Call {
        through: Some(through),
        floats_named: true,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::SysV,
            vlk_base::target::Isa::X86_64,
            None,
        ),
        ..Call::new(CallKind::Invoke, Convention::SysV)
    });
    let set = |index: RegisterIndex| Stmt::assign(RegRef::new(index, 64), Expr::number(3));
    let returns = Stmt::ret(Expr::reg(0, 64));
    let parameters = |stmts: Vec<Stmt>| -> Vec<RegisterIndex> {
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
    assert_eq!(parameters(vec![call.clone(), returns.clone()]), [0; 0]);
    assert_eq!(
        parameters(vec![set(2), set(7), set(6), call.clone(), call, returns]),
        [0; 0]
    );
}

#[test]
fn a_result_address_read_on_entry_is_the_last_parameter_where_it_is_no_argument() {
    // [x8] = x0; ret x0
    let blocks = vec![Block {
        start: 0,
        stmts: vec![
            Stmt::store(Expr::reg(8, 64), Expr::reg(0, 64), 8),
            Stmt::ret(Expr::reg(0, 64)),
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
    let mask = |value: Expr| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    let argument = |offset: i64| mask(stack_load(4, offset, 4));
    let byte = |addr: Expr| Expr::load(mask(addr), 1);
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
                Expr::choice(
                    vlk_ir::ir::Cond::Eq,
                    argument(8),
                    Expr::number(3),
                    Expr::number(1),
                    Expr::number(0),
                ),
            ),
            stack_assign(
                6,
                Expr::load(
                    mask(Expr::bin(BinOp::Add, argument(12), Expr::number(2))),
                    2,
                ),
            ),
            stack_assign(7, byte(Expr::bin(BinOp::Add, argument(16), argument(20)))),
            Stmt::ret(Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, Expr::reg(2, 64), Expr::reg(3, 64)),
                Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::reg(7, 64)),
            )),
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
fn an_argument_a_vector_operation_reads_memory_through_points_to_its_lanes() {
    let low = vlk_arch::arch::x86::vector_slot(0, 0).unwrap();
    let word = |offset| stack_load(7, offset, 8);
    let pack = vlk_ir::ir::Operation::Pack {
        from: 32,
        unsigned: true,
    };
    let shifted = Expr::apply(
        vlk_ir::ir::Operation::Lanes(vlk_ir::ir::LaneOp::ShiftRight, 32),
        vec![word(0), Expr::number(16)],
    );
    for value in [
        Expr::apply(pack, vec![word(0), word(8)]),
        Expr::apply(pack, vec![shifted, Expr::number(0)]),
    ] {
        let blocks = vec![Block {
            start: 0,
            stmts: vec![stack_assign(low, value), Stmt::ret(Expr::number(0))],
        }];
        let signature = recover(&blocks, Isa::X86_64, Convention::SysV, false);
        assert_eq!(signature.params.len(), 1);
        assert_eq!(
            signature.params[0].ty,
            vlk_types::types::CType::pointer_to(vlk_types::types::CType::int(4, false))
        );
    }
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
            Stmt::store(slot.clone(), Expr::reg(6, 64), 8),
            Stmt::from(Call {
                outputs: vlk_ir::ir::fallback_call_outputs(convention, Isa::X86_64, None),
                ..Call::to(0x1000, convention).with_args(vec![
                    Expr::reg(7, 64),
                    Expr::load(slot, 8),
                    Expr::reg(2, 64),
                ])
            }),
            Stmt::ret(Expr::number(0)),
        ],
    }];
    let mut signature = recover(&blocks, Isa::X86_64, convention, false);
    let types = |signature: &super::Signature| -> Vec<(RegisterIndex, String)> {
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
    let slot = Expr::bin(BinOp::Sub, Expr::reg(rsp, 64), Expr::number(8));
    let body = |overwrite: bool| {
        let mut stmts = vec![
            Stmt::store(slot.clone(), Expr::reg(2, 64), 8),
            Stmt::assign(RegRef::new(2, 64), Expr::number(7)),
        ];
        if overwrite {
            stmts.push(Stmt::store(slot.clone(), Expr::reg(7, 64), 8));
        }
        stmts.push(Stmt::ret(Expr::number(0)));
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
fn a_register_pushed_for_alignment_is_no_argument_beside_memory_of_a_computed_size() {
    let code = [
        // push {r3, r4, r7, lr}; add r7, sp, #0; bic r1, r1, #7; sub sp, sp, r1; mov r0, sp;
        // bl 0x100; mov sp, r7; pop {r3, r4, r7, pc}
        0xe92d_4098_u32,
        0xe28d_7000,
        0xe3c1_1007,
        0xe04d_d001,
        0xe1a0_000d,
        0xeb00_0039,
        0xe1a0_d007,
        0xe8bd_8098,
    ];
    let bytes: Vec<u8> = code.iter().flat_map(|word| word.to_le_bytes()).collect();
    let size = bytes.len() as u64;
    let image = vlk_loader::loader::Image::from_code(Isa::Arm32, 0, bytes);
    let program = vlk_program::program::Program::new(image);
    let summaries = |_| vlk_program::program::Summary::default();
    let blocks = crate::lift::lift_unpaired(&program, 0, size, &Default::default(), &summaries);
    let signature = super::recover(&blocks.unwrap(), Isa::Arm32, Convention::Aapcs32, false);
    let params: Vec<_> = signature.params.iter().map(|param| param.index).collect();
    assert_eq!(params, [0, 1]);
}

#[test]
fn a_register_pushed_for_alignment_is_no_argument_beside_a_supervisor_call() {
    // push {r3, r4, r5, lr}; svc 0; mov r0, #0; pop {r3, r4, r5, pc}
    let code = [0xe92d_4038_u32, 0xef00_0000, 0xe3a0_0000, 0xe8bd_8038];
    let bytes: Vec<u8> = code.iter().flat_map(|word| word.to_le_bytes()).collect();
    let size = bytes.len() as u64;
    let image = vlk_loader::loader::Image::from_code(Isa::Arm32, 0, bytes);
    let program = vlk_program::program::Program::new(image);
    let summaries = |_| vlk_program::program::Summary::default();
    let blocks = crate::lift::lift_unpaired(&program, 0, size, &Default::default(), &summaries);
    let signature = super::recover(&blocks.unwrap(), Isa::Arm32, Convention::Aapcs32, false);
    assert!(signature.params.is_empty());
}

#[test]
fn a_variadic_call_without_a_format_reads_its_fixed_arguments() {
    let program = vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(
        Isa::AArch64,
        0,
        Vec::new(),
    ));
    // A stub that jumps on to open(path, flags, ...) passes its own two.
    let call = crate::lift::call(
        vlk_types::types::CallKind::Tail,
        &program,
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
    assert_eq!(params("printf"), Vec::<RegisterIndex>::new());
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
            vec![RegRef::new(3, 32)],
        )),
    ];
    for writer in unseen {
        let mut stmts = vec![Stmt::store(slot.clone(), Expr::reg(1, 64), 8)];
        let written = writer.is_some();
        if let Some((instruction, outputs)) = writer {
            let mut inputs = vec![Expr::reg(2, 64)];
            if !outputs.is_empty() {
                inputs.push(Expr::reg(4, 64));
            }
            stmts.push(Stmt::machine(instruction, inputs, outputs));
        }
        stmts.extend([
            Stmt::from(Call {
                outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, None),
                ..Call::to(0x1000, convention).with_args(vec![Expr::load(slot.clone(), 8)])
            }),
            Stmt::ret(Expr::number(0)),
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
    let ret = Stmt::ret(Expr::reg(0, 64));
    let store = Stmt::store(Expr::reg(1, 64), Expr::reg(0, 64), 8);
    let incremented = Stmt::ret(Expr::bin(
        vlk_ir::ir::BinOp::Add,
        Expr::reg(0, 64),
        Expr::number(1),
    ));
    for (stmts, takes) in [
        (vec![ret.clone()], false),
        (vec![store, ret], true),
        (vec![incremented], true),
    ] {
        let blocks = vec![Block { start: 0, stmts }];
        let mut signature = recover(&blocks, Isa::X86_64, Convention::Win64, false);
        super::add_register_parameters(
            &mut signature,
            &[0, 1, 2, 3],
            &blocks,
            &[],
            Isa::X86_64,
            Convention::Win64,
            &|_| None,
            Default::default(),
        );
        let takes_rax = signature.params.iter().any(|param| param.index == 0);
        assert_eq!(takes_rax, takes);
    }
}

#[test]
fn a_register_only_saved_in_the_frame_is_no_register_parameter() {
    let store = |addr| Stmt::store(addr, Expr::reg(3, 64), 8);
    let frame = Expr::bin(BinOp::Sub, Expr::reg(4, 64), Expr::number(8));
    for (stmts, takes) in [
        (vec![store(frame.clone()), Stmt::trap()], false),
        (vec![store(Expr::reg(7, 64)), Stmt::trap()], true),
        (vec![store(frame), Stmt::ret(Expr::reg(3, 64))], true),
    ] {
        let blocks = vec![Block { start: 0, stmts }];
        let mut signature = recover(&blocks, Isa::X86_64, Convention::SysV, false);
        super::add_register_parameters(
            &mut signature,
            &[0, 1, 2, 3],
            &blocks,
            &[],
            Isa::X86_64,
            Convention::SysV,
            &|_| None,
            Default::default(),
        );
        assert_eq!(signature.params.iter().any(|param| param.index == 3), takes);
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
            Stmt::ret(Expr::bin(BinOp::Add, Expr::reg(0, 64), Expr::reg(1, 64))),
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
                stmts: vec![Stmt::ret(Expr::bin(
                    BinOp::Add,
                    Expr::reg(1, 64),
                    stack_load(sp, offset, 4),
                ))],
            }],
            Isa::X86_64,
            Convention::Win64,
            false,
        );
        super::declare_registers_before_stack(&mut signature, Isa::X86_64, Convention::Win64);
        let registers: Vec<RegisterIndex> =
            signature.params.iter().map(|param| param.index).collect();
        (registers, signature.stack)
    };
    assert_eq!(read(40), (Convention::Win64.arguments().to_vec(), vec![40]));
    // The space reserved for the register arguments holds none of the others.
    assert_eq!(read(16), (vec![1], Vec::new()));
}

#[test]
fn a_register_stored_whole_with_the_ones_before_it_is_no_argument() {
    let vector = |number: RegisterIndex| vlk_arch::arch::aarch64::V0 + 2 * number;
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let set = |number: RegisterIndex| {
        [0, 1].map(|half| Stmt {
            at: Some(0),
            kind: StmtKind::Assign {
                dest: RegRef::new(vector(number) + half, 64),
                value: Expr::number(1),
            },
        })
    };
    // st1 {v2.2d, v3.2d}, [sp]
    let store = |halves: &[(RegisterIndex, RegisterIndex)]| -> Vec<Stmt> {
        halves
            .iter()
            .enumerate()
            .map(|(place, (number, half))| Stmt {
                at: Some(4),
                kind: StmtKind::Store {
                    addr: Expr::bin(
                        BinOp::Add,
                        Expr::reg(sp, 64),
                        Expr::number(8 * place as u64),
                    ),
                    value: Expr::reg(vector(*number) + half, 64),
                    width: 8,
                },
            })
            .collect()
    };
    let whole = store(&[(2, 0), (2, 1), (3, 0), (3, 1)]);
    let ret = |value| Stmt::ret(value);
    let done = vec![ret(Expr::number(0))];
    let params = |parts: &[&[Stmt]]| params_of(parts.concat(), Isa::AArch64);
    let all = [0, 1, 2, 3].map(vector).to_vec();
    assert!(params(&[&set(2), &whole, &done]).is_empty());
    let mut call = test_call();
    if let Some(Call { args, .. }) = call.call_mut() {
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

#[test]
fn a_read_no_way_from_the_entry_leads_to_unwritten_is_no_argument() {
    // r1 = 1; an instruction not modelled; again: if r1 != 0 goto set; return r0 + r2;
    // set: r0 = 6; r2 = 5; r1 = 0; goto again
    let arguments = |writes: Option<Vec<RegisterIndex>>, reads: Vec<RegisterIndex>| {
        let unmodelled = Stmt::from(StmtKind::Unsupported {
            text: "mrs".to_owned(),
            writes,
            reads: Some(reads),
        });
        let register = |index| Expr::reg(index, 64);
        let set = |index, value| stack_assign(index, Expr::number(value));
        let blocks = [
            block(0, vec![set(1, 1), unmodelled]),
            block(
                8,
                vec![Stmt::branch_if(
                    vlk_ir::ir::Cond::Ne,
                    32,
                    register(1),
                    Expr::number(0),
                    24,
                )],
            ),
            block(
                16,
                vec![Stmt::ret(Expr::bin(BinOp::Add, register(0), register(2)))],
            ),
            block(24, vec![set(0, 6), set(2, 5), set(1, 0), br(8)]),
        ];
        let signature = super::recover(&blocks, Isa::Arm32, Convention::Aapcs32, false);
        let found: Vec<_> = signature.params.iter().map(|param| param.index).collect();
        found
    };
    assert!(arguments(Some(vec![3]), vec![]).is_empty());
    assert_eq!(arguments(Some(vec![3]), vec![0]), [0]);
    // Where r1 may no longer be 1, r0 and r2 may be read as they came.
    assert_eq!(arguments(Some(vec![1]), vec![]), [0, 1, 2]);
    assert_eq!(arguments(None, vec![]), [0, 1, 2]);
}

#[test]
fn a_case_no_table_shows_reads_no_argument() {
    let params = |cases: Vec<(i64, u64)>| -> Vec<RegisterIndex> {
        let table = Stmt::from(StmtKind::Switch {
            width: 64,
            index: Expr::reg(7, 64),
            cases,
            default: None,
            open: true,
        });
        let sum = Expr::bin(BinOp::Add, Expr::reg(6, 64), Expr::reg(9, 64));
        let blocks = [
            block(0, vec![table]),
            block(8, vec![stack_assign(9, Expr::number(1)), br(16)]),
            block(16, vec![Stmt::ret(sum)]),
        ];
        recover(&blocks, Isa::X86_64, Convention::SysV, false)
            .params
            .iter()
            .map(|param| param.index)
            .collect()
    };
    assert_eq!(params(vec![(0, 8)]), [7, 6]);
    assert_eq!(params(vec![(0, 8), (1, 16)]), [7, 6, 2, 1, 8, 9]);
}

/// A function that aligns its stack saves the address of its first argument to find its
/// frame again, and passes it to nobody.
#[test]
fn the_address_of_the_first_argument_alone_shows_it_where_a_call_gets_it() {
    let esp = vlk_arch::arch::stack_pointer(Isa::I386);
    let call = || Stmt::from(Call::to(0x1000, Convention::Cdecl));
    let arguments = |stmts: Vec<Stmt>| {
        let blocks = [Block { start: 0, stmts }];
        super::stack_arguments(&blocks, &[], Isa::I386, Convention::Cdecl).offsets
    };
    let first = || stack_assign(1, stack_address(esp, 4));
    let lower = |bytes: i64| stack_assign(esp, stack_address(esp, -bytes));
    let kept = || Stmt::store(Expr::reg(esp, 32), Expr::reg(1, 32), 4);
    let ret = || Stmt::ret(Expr::reg(0, 32));
    assert_eq!(
        arguments(vec![first(), lower(12), kept(), call(), ret()]),
        [4]
    );
    let aligned = Expr::bin(BinOp::And, Expr::reg(esp, 32), Expr::number(0xffff_fff0));
    let realigned = vec![
        first(),
        stack_assign(esp, aligned),
        lower(4),
        kept(),
        call(),
        ret(),
    ];
    assert!(arguments(realigned).is_empty());
}

#[test]
fn a_place_holds_the_float_the_body_reads_and_not_the_integer_a_call_hands_on() {
    let convention = Convention::N64;
    let (word, float) = (convention.arguments()[0], convention.float_arguments()[0]);
    let first = |read: Option<RegisterIndex>| {
        let mut stmts = vec![
            Stmt::store(Expr::number(0x2000), Expr::reg(float, 64), 8),
            Stmt::from(Call {
                floats_named: true,
                ..Call::to(0x1000, convention).with_args(vec![Expr::reg(word, 64), Expr::number(1)])
            }),
            // The register is written again, and read then.
            Stmt::assign(RegRef::new(word, 64), Expr::number(3)),
            Stmt::store(Expr::reg(word, 64), Expr::number(0), 8),
            Stmt::ret(Expr::number(0)),
        ];
        if let Some(register) = read {
            let sum = Expr::bin(BinOp::Add, Expr::reg(register, 64), Expr::number(1));
            stmts.insert(0, Stmt::store(Expr::number(0x3000), sum, 8));
        }
        let blocks = [Block { start: 0, stmts }];
        let signature = recover(&blocks, Isa::Mips64, convention, false);
        signature
            .params
            .iter()
            .map(|param| param.index)
            .collect::<Vec<_>>()
    };
    assert_eq!(first(None), [float]);
    assert_eq!(first(Some(word)), [word, float]);
}
