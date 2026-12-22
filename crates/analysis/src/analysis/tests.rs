use rustc_hash::FxHashSet;

use vlk_base::target::Isa;
use vlk_ir::ir::Stmt;
use vlk_loader::loader::Image;

#[test]
fn explicit_scalar_return_types_take_precedence_over_pointer_producer_inference() {
    use vlk_ir::ir::{CallOutput, Expr, FunctionIr, RegRef, VARIABLE_BASE};
    use vlk_types::types::{AbiProfile, CType, Convention, Param};
    for ret in [Some(CType::U64), None] {
        let mut program =
            vlk_program::program::Program::new(Image::from_code(Isa::AArch64, 0, Vec::new()));
        program.image.imports.insert(0x1000, "memcpy".to_owned());
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                Stmt::Call {
                    kind: vlk_types::types::CallKind::Invoke,
                    target: None,
                    through: Some(Expr::Load {
                        addr: Box::new(Expr::Const(0x1000)),
                        width: 8,
                        signed: false,
                    }),
                    convention: Convention::Aapcs64,
                    args: Some(vec![Expr::reg(0, 64), Expr::reg(1, 64), Expr::reg(2, 64)]),
                    floats_named: true,
                    outputs: vec![CallOutput {
                        register: 0,
                        dest: RegRef {
                            index: VARIABLE_BASE,
                            width: 64,
                        },
                    }],
                    clobbers: Some([0].into_iter().collect()),
                    via: None,
                    pushed_args: 0,
                    stack_depth: 0,
                    argument_bytes: None,
                    at: None,
                },
                Stmt::Store {
                    addr: Expr::reg(3, 64),
                    value: Expr::reg(2, 64),
                    width: 8,
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::reg(VARIABLE_BASE, 64),
                    at: None,
                },
            ],
        );
        ir.name = Some("copy_and_note".to_owned());
        ir.ret_type = CType::I64;
        ir.params = vec![
            Param {
                index: 0,
                name: "dst".to_owned(),
                ty: CType::pointer_to(CType::Void),
            },
            Param {
                index: 1,
                name: "src".to_owned(),
                ty: CType::pointer_to(CType::Void),
            },
            Param {
                index: 2,
                name: "n".to_owned(),
                ty: CType::U64,
            },
            Param {
                index: 3,
                name: "count".to_owned(),
                ty: CType::pointer_to(CType::U64),
            },
        ];
        let types = vlk_loader::loader::dwarf::FunctionTypes {
            globals: Vec::new(),
            param_function_results: Vec::new(),
            params: Vec::new(),
            ret: ret.clone(),
            ret_aggregate_size: None,
            param_aggregate_sizes: Vec::new(),
            variadic: false,
            members: Vec::new(),
            embedded_members: Vec::new(),
            union_members: Vec::new(),
            definitions: Vec::new(),
            locals: Vec::new(),
            registers: Vec::new(),
            param_layouts: Vec::new(),
            ret_layout: Ok(None),
            abi_profile: Ok(AbiProfile::Aapcs64),
            source: vlk_types::types::calls::FunctionSource {
                function: vlk_types::types::calls::TypeSource { unit: 0, die: 0 },
                parameters: Vec::new(),
                result: None,
            },
        };
        assert!(super::abi::declaration(&types, vlk_base::target::FloatAbi::default()).is_none());
        let analyzed = super::optimize(
            &program,
            super::lifted::Lifted {
                ir,
                estimated_tables: false,
                types: Some(types),
            },
            None,
        )
        .unwrap();
        let expected = ret.unwrap_or_else(|| CType::pointer_to(CType::Void));
        assert_eq!(analyzed.ir.ret_type, expected);
    }
}

#[test]
fn a_register_read_after_a_call_is_one_the_call_keeps() {
    use vlk_ir::ir::{BinOp, Block, Expr, RegRef};
    use vlk_types::types::{CallKind, Convention};
    let call = |args: Option<Vec<Expr>>| Stmt::Call {
        kind: CallKind::Invoke,
        target: None,
        through: Some(Expr::reg(16, 32)),
        convention: Convention::O32,
        args,
        floats_named: false,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::O32,
            vlk_base::target::Isa::Mips32,
            None,
        ),
        clobbers: None,
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    };
    let assign = |register: u16, value: Expr| Stmt::Assign {
        dest: RegRef {
            index: register,
            width: 64,
        },
        value,
        at: None,
    };
    let ret = Stmt::Ret {
        value: Expr::reg(0, 32),
        at: None,
    };
    // The registers the first call of `after` a call is taken to
    // change, among a1 and a2.
    let changed = |after: Vec<Stmt>| {
        let mut stmts = vec![call(Some(Vec::new()))];
        stmts.extend(after);
        let mut blocks = vec![Block {
            start: 0x1000,
            stmts,
        }];
        super::mips_calls::keep_registers_read_after_calls(&mut blocks);
        let Stmt::Call { clobbers, .. } = &blocks[0].stmts[0] else {
            panic!("a call");
        };
        let set = Convention::O32.clobbered_by(*clobbers);
        (set.contains(&3), set.contains(&4))
    };
    // call; s1 = a1 + 1: the code counts on a1, not on a2.
    let read = assign(17, Expr::bin(BinOp::Add, Expr::reg(3, 32), Expr::Const(1)));
    assert_eq!(changed(vec![read.clone(), ret.clone()]), (false, true));
    assert_eq!(
        changed(vec![assign(3, Expr::Const(5)), read, ret.clone()]),
        (true, true)
    );
    // What a later call passes on is no read: its arguments may be
    // more than the code set.
    assert_eq!(
        changed(vec![call(Some(vec![Expr::reg(3, 32)])), ret.clone()]),
        (true, true)
    );
    // A second call in between keeps it too, and so the first does.
    assert_eq!(
        changed(vec![
            call(Some(Vec::new())),
            assign(17, Expr::bin(BinOp::Add, Expr::reg(3, 32), Expr::Const(1)),),
            ret.clone(),
        ]),
        (false, true)
    );
    // v0 returns a value: reading it says nothing of the kind.
    let mut blocks = vec![Block {
        start: 0x1000,
        stmts: vec![call(Some(Vec::new())), assign(17, Expr::reg(0, 32)), ret],
    }];
    super::mips_calls::keep_registers_read_after_calls(&mut blocks);
    assert!(matches!(
        &blocks[0].stmts[0],
        Stmt::Call { clobbers: None, .. }
    ));
}

#[test]
fn a_system_call_takes_its_operation_from_the_blocks_before() {
    use vlk_ir::ir::{Block, Cond, Expr, FunctionIr, RegRef};
    use vlk_types::types::{CallKind, Convention};
    let assign = |register: u16, value: u64| Stmt::Assign {
        dest: RegRef {
            index: register,
            width: 64,
        },
        value: Expr::Const(value),
        at: None,
    };
    // a1 = 129; if (a2 == 0) goto third; second: a1 = `other`;
    // third: v0 = futex; a2 = 1; syscall
    let arguments = |other: u64| {
        let mut ir = FunctionIr::single_block(Isa::Mips32, Vec::new());
        ir.blocks = vec![
            Block {
                start: 0x1000,
                stmts: vec![
                    assign(3, 129),
                    Stmt::Brif {
                        cond: Cond::Eq,
                        lhs: Expr::reg(4, 32),
                        rhs: Expr::Const(0),
                        target: 0x1020,
                        at: None,
                    },
                ],
            },
            Block {
                start: 0x1010,
                stmts: vec![assign(3, other)],
            },
            Block {
                start: 0x1020,
                stmts: vec![
                    assign(0, 4238),
                    assign(4, 1),
                    Stmt::Call {
                        kind: CallKind::Syscall,
                        target: None,
                        through: None,
                        convention: Convention::SyscallMips,
                        args: None,
                        floats_named: true,
                        clobbers: None,
                        outputs: vlk_ir::ir::fallback_call_outputs(
                            Convention::SyscallMips,
                            vlk_base::target::Isa::Mips32,
                            None,
                        ),
                        via: None,
                        pushed_args: 0,
                        stack_depth: 0,
                        argument_bytes: None,
                        at: None,
                    },
                    Stmt::Ret {
                        value: Expr::reg(0, 32),
                        at: None,
                    },
                ],
            },
        ];
        super::call_arguments::set_up_arguments(&mut ir, None, None, &Default::default());
        let Stmt::Call {
            args: Some(args), ..
        } = &ir.blocks[2].stmts[2]
        else {
            panic!("arguments");
        };
        args.len()
    };
    // Both ways in wake: the number, the address, the operation and
    // the count.
    assert_eq!(arguments(129), 4);
    // One way in sets another operation: all four argument registers.
    assert_eq!(arguments(7), 5);
}

#[test]
fn system_call_arguments_are_as_wide_as_the_registers_of_the_instruction_set() {
    use vlk_ir::ir::{Expr, FunctionIr, RegRef};
    use vlk_types::types::{CallKind, Convention};
    for (isa, convention, number, bits) in [
        // write
        (Isa::RiscV32, Convention::SyscallRiscv, 64, 32),
        (Isa::RiscV64, Convention::SyscallRiscv, 64, 64),
        (Isa::Mips32, Convention::SyscallMips, 4004, 32),
        (Isa::AArch64, Convention::SyscallArm, 64, 64),
        (Isa::X86_64, Convention::SyscallX86, 1, 64),
    ] {
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::Assign {
                    dest: RegRef {
                        index: convention.arguments()[0],
                        width: bits,
                    },
                    value: Expr::Const(number),
                    at: None,
                },
                Stmt::Call {
                    kind: CallKind::Syscall,
                    target: None,
                    through: None,
                    convention,
                    args: None,
                    floats_named: true,
                    clobbers: None,
                    outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, None),
                    via: None,
                    pushed_args: 0,
                    stack_depth: 0,
                    argument_bytes: None,
                    at: None,
                },
            ],
        );
        super::call_arguments::set_up_arguments(&mut ir, None, None, &Default::default());
        let Stmt::Call {
            args: Some(args),
            outputs,
            ..
        } = &ir.blocks[0].stmts[1]
        else {
            panic!("{isa:?}: arguments");
        };
        // The number, the descriptor, the buffer and the count.
        assert_eq!(args.len(), 4, "{isa:?}");
        assert!(
            args.iter()
                .all(|arg| matches!(arg, Expr::Reg { width, .. } if *width == bits)),
            "{isa:?}: {args:?}"
        );
        assert!(
            outputs.iter().all(|output| output.dest.width == bits),
            "{isa:?}: {outputs:?}"
        );
    }
}

#[test]
fn mips_system_calls_take_the_registers_their_number_asks_for() {
    use vlk_types::types::Convention;
    let registers = |number: u64| {
        super::call_arguments::system_call_arguments(Convention::SyscallMips, number, None)
            .map(<[u16]>::to_vec)
    };
    let arguments = Convention::SyscallMips.arguments();
    // stat64(path, buffer), by its number under O32.
    assert_eq!(registers(4213), Some(arguments[1..3].to_vec()));
    // getpid takes none, and mmap no more than the four registers.
    assert_eq!(registers(4020), Some(Vec::new()));
    assert_eq!(registers(4090), Some(arguments[1..5].to_vec()));
    // The kernel returns the two ends of a pipe in registers.
    assert_eq!(registers(4042), Some(Vec::new()));
    // A number without a name is given every register, so that a
    // function that only makes the call keeps its parameters.
    assert_eq!(registers(4999), Some(arguments[1..5].to_vec()));
    assert_eq!(
        super::call_arguments::system_call_arguments(Convention::SyscallX86, 9999, None),
        None
    );
    // Waking through a futex takes three arguments, waiting four, and
    // an operation not known all there are in registers.
    let futex = |operation| {
        super::call_arguments::system_call_arguments(Convention::SyscallMips, 4238, operation)
            .map(<[u16]>::len)
    };
    assert_eq!(futex(Some(129)), Some(3));
    assert_eq!(futex(Some(128)), Some(4));
    assert_eq!(futex(None), Some(4));
    assert_eq!(
        super::call_arguments::system_call_arguments(Convention::SyscallX86, 202, Some(1))
            .map(<[u16]>::len),
        Some(3)
    );
}

#[test]
fn a_mips_function_whose_float_register_a_caller_reads_returns_a_float() {
    // caller: jal callee; nop; mov.d $f2, $f0; jr $ra; nop; nop; nop; nop
    // callee: mtc1 $zero, $f0; mtc1 $zero, $f1; addiu $v0, $zero, 1;
    //         jr $ra; nop
    let image = |read: u32| {
        let words: [u32; 13] = [
            0x0c00_0408,
            0,
            read,
            0x03e0_0008,
            0,
            0,
            0,
            0,
            0x4480_0000,
            0x4480_0800,
            0x2402_0001,
            0x03e0_0008,
            0,
        ];
        let code = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let mut image = Image::from_code(Isa::Mips32, 0x1000, code);
        for (addr, size) in [(0x1000, 0x20), (0x1020, 0x14)] {
            image.functions.insert(
                addr,
                vlk_loader::loader::Function {
                    addr,
                    size: Some(size),
                    size_estimated: false,
                    name: None,
                    aliases: Vec::new(),
                    library: None,
                    sources: Vec::new(),
                },
            );
        }
        image
    };
    // The callee writes v0 after f0, which alone reads as an integer
    // result. The caller's mov.d of f0 says otherwise.
    assert_eq!(
        super::summary(
            &vlk_program::program::Program::new(image(0x4620_0086)),
            0x1020
        )
        .float_return,
        8
    );
    // A caller that reads v0 instead leaves it an integer:
    // move $v1, $v0
    assert_eq!(
        super::summary(
            &vlk_program::program::Program::new(image(0x0040_1825)),
            0x1020
        )
        .float_return,
        0
    );
}

fn ends_through_pointer(isa: Isa, code: Vec<u8>) -> Option<Stmt> {
    let size = code.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
    let mut blocks = crate::lift::lift(&program, 0, size, &FxHashSet::default()).expect("lifts");
    super::lifted::tail_calls_through_pointers(
        &mut blocks,
        &FxHashSet::default(),
        &program.image,
        0,
    );
    blocks[0].stmts.iter().rev().nth(1).cloned()
}

#[test]
fn a_jump_through_a_register_is_a_tail_call_only_with_the_stack_as_on_entry() {
    // jmp rax
    assert!(matches!(
        ends_through_pointer(Isa::X86_64, vec![0xff, 0xe0]),
        Some(Stmt::Call { .. })
    ));
    // mov rax, rdi; jmp rax
    assert!(matches!(
        ends_through_pointer(Isa::X86_64, vec![0x48, 0x89, 0xf8, 0xff, 0xe0]),
        Some(Stmt::Call { .. })
    ));
    // lea rax, [rdi + 8]; jmp rax
    assert!(!matches!(
        ends_through_pointer(Isa::X86_64, vec![0x48, 0x8d, 0x47, 0x08, 0xff, 0xe0]),
        Some(Stmt::Call { .. })
    ));
    // push rbx; jmp rax
    assert!(!matches!(
        ends_through_pointer(Isa::X86_64, vec![0x53, 0xff, 0xe0]),
        Some(Stmt::Call { .. })
    ));
}

#[test]
fn an_arm_jump_through_a_loaded_word_is_a_tail_call() {
    let ends = |words: &[u32]| {
        let code = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        matches!(
            ends_through_pointer(Isa::Arm32, code),
            Some(Stmt::Call { .. })
        )
    };
    // ldr r2, [r0, #4]; mov r0, r1; bx r2
    assert!(ends(&[0xe590_2004, 0xe1a0_0001, 0xe12f_ff12]));
    // push {r4, lr}; ldr r2, [r0, #4]; pop {r4, lr}; bx r2
    assert!(ends(&[0xe92d_4010, 0xe590_2004, 0xe8bd_4010, 0xe12f_ff12]));
    // add r2, r0, #4; bx r2
    assert!(!ends(&[0xe280_2004, 0xe12f_ff12]));
    // push {r4, lr}; ldr r2, [r0, #4]; bx r2
    assert!(!ends(&[0xe92d_4010, 0xe590_2004, 0xe12f_ff12]));
}

#[test]
fn scalar_void_return_preserves_output_register_definitions() {
    use vlk_ir::ir::{Expr, FunctionIr};
    use vlk_types::types::{CType, Convention};
    let mut program =
        vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, Vec::new()));
    program.image.imports.insert(0x1000, "free".to_owned());
    let mut outputs =
        vlk_ir::ir::fallback_call_outputs(Convention::SysV, vlk_base::target::Isa::X86_64, None);
    outputs.swap(0, 1);
    let expected = outputs.clone();
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: None,
                through: Some(Expr::Load {
                    addr: Box::new(Expr::Const(0x1000)),
                    width: 8,
                    signed: false,
                }),
                convention: Convention::SysV,
                args: Some(Vec::new()),
                floats_named: true,
                outputs,
                clobbers: None,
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
    );
    ir.ret_type = CType::U64;
    super::call_return::apply_call_return(&mut ir, &program);
    assert_eq!(ir.ret_type, CType::Void);
    assert_eq!(ir.blocks[0].stmts[0].call_outputs(), expected.as_slice());
    assert!(matches!(
        ir.blocks[0].stmts[1],
        Stmt::Ret {
            value: Expr::Const(0),
            ..
        }
    ));
}

#[test]
fn floating_return_evidence_survives_only_preserving_calls() {
    use vlk_ir::ir::{Expr, RegRef};
    use vlk_types::types::{Convention, Precision};
    for (isa, convention, slot) in [
        (Isa::X86_64, Convention::SysV, vlk_arch::arch::x86::XMM0),
        (
            Isa::AArch64,
            Convention::Aapcs64,
            vlk_arch::arch::aarch64::V0,
        ),
    ] {
        for changed in [false, true] {
            let clobbers = Some(if changed {
                [slot].into_iter().collect()
            } else {
                Default::default()
            });
            let blocks = [vlk_ir::ir::Block {
                start: 0,
                stmts: vec![
                    Stmt::Assign {
                        dest: RegRef {
                            index: slot,
                            width: 64,
                        },
                        value: Expr::Load {
                            addr: Box::new(Expr::Const(0x1000)),
                            width: 4,
                            signed: false,
                        },
                        at: None,
                    },
                    Stmt::Call {
                        kind: vlk_types::types::CallKind::Invoke,
                        target: Some(0x2000),
                        through: None,
                        convention,
                        args: Some(Vec::new()),
                        floats_named: true,
                        outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, clobbers),
                        clobbers,
                        via: None,
                        pushed_args: 0,
                        stack_depth: 0,
                        argument_bytes: None,
                        at: None,
                    },
                    Stmt::Ret {
                        value: Expr::reg(slot, 32),
                        at: None,
                    },
                ],
            }];
            assert_eq!(
                super::float_result::float_result(
                    &blocks,
                    &Image::from_code(isa, 0, Vec::new()),
                    &|_| 0
                ),
                (!changed).then_some(Precision::Single)
            );
            assert_eq!(
                super::float_result::float_result(
                    &blocks,
                    &Image::from_code(isa, 0, Vec::new()),
                    &|_| 8
                ),
                Some(if changed {
                    Precision::Double
                } else {
                    Precision::Single
                })
            );
        }
    }
}

#[test]
fn a_pop_that_undoes_an_aligning_push_is_no_integer_result() {
    use vlk_ir::ir::{BinOp, Expr, RegRef};
    use vlk_types::types::Precision;
    let slot = vlk_arch::arch::x86::XMM0;
    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let moved = |by: u64| {
        assign(
            sp,
            Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(by)),
        )
    };
    let reload = Expr::Load {
        addr: Box::new(Expr::reg(sp, 64)),
        width: 8,
        signed: false,
    };
    // push rax; xmm0 = load; pop rax; ret
    let body = |pushed: bool| {
        let mut stmts = vec![moved((-8i64) as u64)];
        if pushed {
            stmts.push(Stmt::Store {
                addr: Expr::reg(sp, 64),
                value: Expr::reg(0, 64),
                width: 8,
                at: None,
            });
        }
        stmts.extend([
            assign(
                slot,
                Expr::Load {
                    addr: Box::new(Expr::Const(0x1000)),
                    width: 8,
                    signed: false,
                },
            ),
            assign(0, reload.clone()),
            moved(8),
            Stmt::Ret {
                value: Expr::reg(0, 64),
                at: None,
            },
        ]);
        [vlk_ir::ir::Block { start: 0, stmts }]
    };
    let image = Image::from_code(Isa::X86_64, 0, Vec::new());
    assert_eq!(
        super::float_result::float_result(&body(true), &image, &|_| 0),
        Some(Precision::Double)
    );
    // Without the push the load is a value of the function's own.
    assert_eq!(
        super::float_result::float_result(&body(false), &image, &|_| 0),
        None
    );
}

#[test]
fn known_float_forwarding_requires_the_fp_output_register() {
    use vlk_ir::ir::{Expr, FunctionIr, VARIABLE_BASE};
    use vlk_types::types::{CType, Convention};
    for present in [false, true] {
        let mut program =
            vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, Vec::new()));
        program.image.imports.insert(0x1000, "strtod".to_owned());
        let mut outputs = vlk_ir::ir::fallback_call_outputs(
            Convention::SysV,
            vlk_base::target::Isa::X86_64,
            None,
        );
        outputs.retain(|output| present || output.register != vlk_arch::arch::x86::XMM0);
        outputs.reverse();
        for output in &mut outputs {
            output.dest.index = VARIABLE_BASE + output.register;
        }
        let returned = VARIABLE_BASE
            + if present {
                vlk_arch::arch::x86::XMM0
            } else {
                0
            };
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                Stmt::Call {
                    kind: vlk_types::types::CallKind::Invoke,
                    target: None,
                    through: Some(Expr::Load {
                        addr: Box::new(Expr::Const(0x1000)),
                        width: 8,
                        signed: false,
                    }),
                    convention: Convention::SysV,
                    args: Some(Vec::new()),
                    floats_named: true,
                    outputs,
                    clobbers: None,
                    via: None,
                    pushed_args: 0,
                    stack_depth: 0,
                    argument_bytes: None,
                    at: None,
                },
                Stmt::Ret {
                    value: Expr::reg(returned, 64),
                    at: None,
                },
            ],
        );
        ir.ret_type = CType::U64;
        super::call_return::apply_call_return(&mut ir, &program);
        assert_eq!(
            ir.ret_type,
            if present {
                CType::Named("double".to_owned())
            } else {
                CType::U64
            }
        );
    }
}

#[test]
fn a_register_written_for_a_statement_simplification_dropped_is_no_argument() {
    use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, RegRef};
    use vlk_types::types::{CallKind, Convention};
    let assign = |register: u16, value: Expr, at: u64| Stmt::Assign {
        dest: RegRef {
            index: register,
            width: 64,
        },
        value,
        at: Some(at),
    };
    let call = Stmt::Call {
        kind: CallKind::Invoke,
        target: None,
        through: Some(Expr::reg(0, 64)),
        convention: Convention::SysV,
        args: None,
        floats_named: false,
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
        at: Some(0x100c),
    };
    // rdi = 1; rsi = 2; [sp + 8] = rsi; call *rax: the store reads rsi, so
    // the call takes rdi alone. Once the store is gone as dead, only the
    // writes as the machine made them still tell.
    let arguments = |stmts: Vec<Stmt>, dropped: &[usize]| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.blocks = vec![Block {
            start: 0x1000,
            stmts,
        }];
        let consumed = super::call_arguments::consumed_writes(&mut ir, None);
        for index in dropped.iter().rev() {
            ir.blocks[0].stmts.remove(*index);
        }
        super::call_arguments::set_up_arguments(&mut ir, None, None, &consumed);
        let Some(Stmt::Call { args, .. }) = ir.blocks[0]
            .stmts
            .iter()
            .find(|stmt| matches!(stmt, Stmt::Call { .. }))
        else {
            panic!("a call");
        };
        args.as_ref().map(Vec::len)
    };
    let store = Stmt::Store {
        addr: Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::Const(8)),
        value: Expr::reg(6, 64),
        width: 8,
        at: Some(0x1008),
    };
    let rdi = assign(7, Expr::Const(1), 0x1000);
    let rsi = assign(6, Expr::Const(2), 0x1004);
    assert_eq!(
        arguments(
            vec![rdi.clone(), rsi.clone(), store.clone(), call.clone()],
            &[]
        ),
        Some(1)
    );
    assert_eq!(
        arguments(vec![rdi, rsi.clone(), store.clone(), call.clone()], &[2]),
        Some(1)
    );
    // Without rdi the call takes nothing the function set; with no write
    // at all what it takes stays unknown.
    assert_eq!(
        arguments(vec![rsi.clone(), store.clone(), call.clone()], &[1]),
        Some(0)
    );
    assert_eq!(arguments(vec![call.clone()], &[]), None);
    // Under a convention that passes every argument on the stack, the
    // registers tell nothing.
    let mut cdecl = call;
    if let Stmt::Call { convention, .. } = &mut cdecl {
        *convention = Convention::Cdecl;
    }
    assert_eq!(arguments(vec![rsi, store, cdecl], &[1]), None);
}

#[test]
fn a_variadic_library_call_without_a_format_takes_its_fixed_arguments_and_more() {
    use vlk_ir::ir::{Block, Expr, FunctionIr, RegRef};
    use vlk_types::types::{CallKind, Convention};
    let mut image = Image::from_code(Isa::X86_64, 0x1000, vec![0xc3; 0x20]);
    for (addr, name) in [(0x2000, "open"), (0x2010, "frobnicate")] {
        image.functions.insert(
            addr,
            vlk_loader::loader::Function {
                addr,
                size: Some(0x10),
                size_estimated: false,
                name: Some(name.to_owned()),
                aliases: Vec::new(),
                library: None,
                sources: vec![vlk_loader::loader::NameSource::Plt],
            },
        );
    }
    let arguments = |kind: CallKind, target: u64, written: &[u16]| {
        let mut stmts: Vec<Stmt> = written
            .iter()
            .map(|register| Stmt::Assign {
                dest: RegRef {
                    index: *register,
                    width: 64,
                },
                value: Expr::Const(1),
                at: None,
            })
            .collect();
        stmts.push(Stmt::Call {
            kind,
            target: Some(target),
            through: None,
            convention: Convention::SysV,
            args: None,
            floats_named: false,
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
        });
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.blocks = vec![Block {
            start: 0x1000,
            stmts,
        }];
        super::call_arguments::set_up_arguments(&mut ir, Some(&image), None, &Default::default());
        let Some(Stmt::Call { args, .. }) = ir.blocks[0].stmts.last() else {
            panic!("a call");
        };
        args.as_ref().map(Vec::len)
    };
    // open(path, flags, ...): the flags may come from the caller's own
    // arguments, and a mode the block sets follows them.
    assert_eq!(arguments(CallKind::Invoke, 0x2000, &[7]), Some(2));
    assert_eq!(arguments(CallKind::Invoke, 0x2000, &[7, 6, 2]), Some(3));
    // A function without a prototype takes only what the block sets.
    assert_eq!(arguments(CallKind::Invoke, 0x2010, &[7]), Some(1));
    // A call that sets nothing still takes the fixed arguments, but a tail
    // call that sets nothing passes on all of its caller's, the variadic
    // ones too; one that sets some takes the fixed ones at least.
    assert_eq!(arguments(CallKind::Invoke, 0x2000, &[]), Some(2));
    assert_eq!(arguments(CallKind::Tail, 0x2000, &[]), None);
    assert_eq!(arguments(CallKind::Tail, 0x2000, &[7]), Some(2));
}

/// A function that returns what a declared callee returns, kept in a
/// variable across a branch to the return, returns the callee's type: the
/// upper half of a register after a call returning `int` is undefined.
/// One that also uses the result otherwise keeps its type.
#[test]
fn a_callee_result_returned_from_another_block_gives_its_width() {
    use vlk_ir::ir::{Block, Expr, FunctionIr, VARIABLE_BASE};
    use vlk_types::types::{CType, Convention};
    let mut program =
        vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, Vec::new()));
    program.image.imports.insert(0x1000, "sigaction".to_owned());
    let mut outputs =
        vlk_ir::ir::fallback_call_outputs(Convention::SysV, vlk_base::target::Isa::X86_64, None);
    for output in &mut outputs {
        output.dest.index = VARIABLE_BASE + output.register;
    }
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt::Call {
                kind: vlk_types::types::CallKind::Invoke,
                target: None,
                through: Some(Expr::Load {
                    addr: Box::new(Expr::Const(0x1000)),
                    width: 8,
                    signed: false,
                }),
                convention: Convention::SysV,
                args: Some(Vec::new()),
                floats_named: true,
                outputs,
                clobbers: None,
                via: None,
                pushed_args: 0,
                stack_depth: 0,
                argument_bytes: None,
                at: None,
            },
            Stmt::Br {
                target: Some(0x10),
                at: None,
            },
        ],
    );
    ir.blocks.push(Block {
        start: 0x10,
        stmts: vec![Stmt::Ret {
            value: Expr::reg(VARIABLE_BASE, 64),
            at: None,
        }],
    });
    ir.ret_type = CType::I64;
    let mut used = ir.clone();
    super::call_return::apply_call_return(&mut ir, &program);
    assert_eq!(ir.ret_type.to_string(), "int");

    // A result the function also writes through is wider than the callee
    // is declared to return, so its own type stays.
    used.blocks[1].stmts.insert(
        0,
        Stmt::Store {
            addr: Expr::reg(VARIABLE_BASE, 64),
            value: Expr::Const(0),
            width: 8,
            at: None,
        },
    );
    super::call_return::apply_call_return(&mut used, &program);
    assert_eq!(used.ret_type, CType::I64);
}

/// A function that only passes on what its callees return keeps a pointer
/// whole, also where another of them returns an integer as wide.
#[test]
fn a_pointer_a_callee_returns_is_passed_on_whole() {
    use vlk_types::types::CType;
    let words: [u32; 13] = [
        // 0x0, a pointer or null: cbz x1, 0xc; str x1, [x0]; ret;
        0xb400_0061,
        0xf900_0001,
        0xd65f_03c0, // mov x0, #0; ret
        0xd280_0000,
        0xd65f_03c0, // 0x14, a 64-bit sum: add x0, x0, x1; ret
        0x8b01_0000,
        0xd65f_03c0, // 0x1c, the pointer: b 0x0
        0x17ff_fff9, // 0x20, either: cbz x2, 0x28; b 0x0; b 0x14
        0xb400_0042,
        0x17ff_fff7,
        0x17ff_fffb,
        0xd503_201f,
        0xd503_201f,
    ];
    let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    let mut program = vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(
        vlk_base::target::Isa::AArch64,
        0,
        code,
    ));
    for (addr, size) in [(0, 0x14), (0x14, 8), (0x1c, 4), (0x20, 0xc)] {
        program.image.functions.insert(
            addr,
            vlk_loader::loader::Function {
                addr,
                size: Some(size),
                size_estimated: false,
                name: Some(format!("f_{addr:x}")),
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            },
        );
    }
    let returned = |addr: u64| {
        super::analyze(&program, &program.image.functions[&addr], None)
            .expect("the code lifts")
            .ir
            .ret_type
    };
    assert!(returned(0).is_pointer());
    assert_eq!(returned(0x1c), CType::pointer_to(CType::Void));
    assert_eq!(returned(0x20).integer().map(|(bits, _)| bits), Some(64));
}

/// The code sets the low byte of a register alone and returns it as a
/// `_Bool`: what the register held above is no part of the result.
#[test]
fn a_returned_bool_is_the_low_byte_of_its_register() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/compilers/integers.gcc16.elf");
    let program =
        vlk_program::program::Program::new(crate::lift::load(&path).expect("the fixture"));
    let function = program
        .image
        .functions
        .values()
        .find(|function| function.name.as_deref() == Some("in_range"))
        .expect("in_range");
    let ir = super::analyze(&program, function, None)
        .expect("the code lifts")
        .ir;
    assert_eq!(ir.ret_type.to_string().trim_end(), "_Bool");
    let text = ir.render();
    assert!(!text.contains("rax"), "{text}");
    assert!(!text.contains("0xffffffffffffff00"), "{text}");
}

#[test]
fn a_zero_result_takes_the_precision_of_the_other_paths() {
    use vlk_ir::ir::{Block, Expr, Operation, RegRef, Stmt};
    use vlk_types::types::Precision;

    let slot = vlk_arch::arch::aarch64::V0;
    let written = |value| Stmt::Assign {
        dest: RegRef {
            index: slot,
            width: 64,
        },
        value,
        at: None,
    };
    let sum = |precision| {
        Expr::apply(
            Operation::FloatAdd(precision),
            vec![Expr::reg(slot + 2, 64), Expr::reg(slot + 4, 64)],
        )
    };
    let result = |first: Expr, second: Expr| {
        let block = |start, stmts| Block { start, stmts };
        let blocks = [
            block(
                0,
                vec![
                    written(first),
                    Stmt::Brif {
                        cond: vlk_ir::ir::Cond::Eq,
                        lhs: Expr::reg(1, 64),
                        rhs: Expr::Const(0),
                        target: 8,
                        at: None,
                    },
                ],
            ),
            block(4, vec![written(second)]),
            block(
                8,
                vec![Stmt::Ret {
                    value: Expr::reg(0, 64),
                    at: None,
                }],
            ),
        ];
        super::float_result::float_result(
            &blocks,
            &Image::from_code(Isa::AArch64, 0, Vec::new()),
            &|_| 0,
        )
    };
    let (single, double) = (Precision::Single, Precision::Double);
    assert_eq!(result(Expr::Const(0), sum(single)), Some(single));
    assert_eq!(result(sum(single), Expr::Const(0)), Some(single));
    assert_eq!(result(Expr::Const(0), sum(double)), Some(double));
    assert_eq!(result(sum(single), sum(double)), Some(double));
}
