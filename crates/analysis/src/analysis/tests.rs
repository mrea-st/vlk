use rustc_hash::FxHashSet;

use vlk_base::target::Isa;
use vlk_ir::ir::{Call, Stmt, StmtKind};
use vlk_loader::loader::Image;

#[test]
fn explicit_scalar_return_types_take_precedence_over_pointer_producer_inference() {
    use vlk_ir::ir::{CallOutput, Expr, FunctionIr, RegRef, VARIABLE_BASE};
    use vlk_types::types::{CType, Convention, Param};
    for ret in [Some(CType::U64), None] {
        let mut program =
            vlk_program::program::Program::new(Image::from_code(Isa::AArch64, 0, Vec::new()));
        program
            .image_mut()
            .imports
            .insert(0x1000, "memcpy".to_owned());
        let mut ir = FunctionIr::single_block(
            Isa::AArch64,
            vec![
                Stmt {
                    at: None,
                    kind: StmtKind::Call(Call {
                        through: Some(Expr::Load {
                            addr: Box::new(Expr::number(0x1000)),
                            width: 8,
                            signed: false,
                        }),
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
                        ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Aapcs64)
                    }),
                },
                Stmt::store(Expr::reg(3, 64), Expr::reg(2, 64), 8),
                Stmt::ret(Expr::reg(VARIABLE_BASE, 64)),
            ],
        );
        ir.name = Some("copy_and_note".to_owned());
        ir.declaration.ret_type = CType::I64;
        ir.declaration.params = vec![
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
            param_function_results: Vec::new(),
            params: Vec::new(),
            ret: ret.clone(),
            ret_aggregate_size: None,
            param_aggregate_sizes: Vec::new(),
            variadic: false,
            locals: Vec::new(),
            locals_from_body: Vec::new(),
            registers: Vec::new(),
            param_layouts: Vec::new(),
            ret_layout: Ok(None),
            abi: Ok(vlk_types::types::Abi::new(
                Convention::Aapcs64,
                vlk_base::target::Format::Elf,
            )),
            source: vlk_types::types::calls::FunctionSource {
                function: vlk_types::types::calls::TypeSource { unit: 0, die: 0 },
                parameters: Vec::new(),
                result: None,
            },
        };
        assert!(
            crate::conventions::declared::declaration(
                &types,
                vlk_base::target::FloatAbi::default()
            )
            .is_none()
        );
        let analyzed = super::optimize(
            &program,
            super::lifted::Lifted {
                ir,
                declared: Some(crate::analysis::word_calls::Declared {
                    types: std::sync::Arc::new(types),
                    unit: std::sync::Arc::default(),
                }),
            },
            None,
        )
        .unwrap();
        let expected = ret.unwrap_or_else(|| CType::pointer_to(CType::Void));
        assert_eq!(analyzed.ir.declaration.ret_type, expected);
    }
}

#[test]
fn a_register_read_after_a_call_is_one_the_call_keeps() {
    use vlk_ir::ir::{BinOp, Block, Expr, RegRef};
    use vlk_types::types::{CallKind, Convention};
    let call = |args: Option<Vec<Expr>>| Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            through: Some(Expr::reg(16, 32)),
            args,
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::O32,
                vlk_base::target::Isa::Mips32,
                None,
            ),
            ..Call::new(CallKind::Invoke, Convention::O32)
        }),
    };
    let assign = |register: u16, value: Expr| {
        Stmt::assign(
            RegRef {
                index: register,
                width: 64,
            },
            value,
        )
    };
    let ret = Stmt::ret(Expr::reg(0, 32));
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
        let StmtKind::Call(Call { clobbers, .. }) = &blocks[0].stmts[0].kind else {
            panic!("a call");
        };
        let set = Convention::O32.clobbered_by(*clobbers);
        (set.contains(&3), set.contains(&4))
    };
    // call; s1 = a1 + 1: the code counts on a1, not on a2.
    let read = assign(17, Expr::bin(BinOp::Add, Expr::reg(3, 32), Expr::number(1)));
    assert_eq!(changed(vec![read.clone(), ret.clone()]), (false, true));
    assert_eq!(
        changed(vec![assign(3, Expr::number(5)), read, ret.clone()]),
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
            assign(17, Expr::bin(BinOp::Add, Expr::reg(3, 32), Expr::number(1)),),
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
        &blocks[0].stmts[0].kind,
        StmtKind::Call(Call { clobbers: None, .. })
    ));
}

#[test]
fn a_system_call_takes_its_operation_from_the_blocks_before() {
    use vlk_ir::ir::{Block, Cond, Expr, FunctionIr, RegRef};
    use vlk_types::types::{CallKind, Convention};
    let assign = |register: u16, value: u64| {
        Stmt::assign(
            RegRef {
                index: register,
                width: 64,
            },
            Expr::number(value),
        )
    };
    // a1 = 129; if (a2 == 0) goto third; second: a1 = `other`;
    // third: v0 = futex; a2 = 1; syscall
    let arguments = |other: u64| {
        let mut ir = FunctionIr::single_block(Isa::Mips32, Vec::new());
        ir.code.blocks = vec![
            Block {
                start: 0x1000,
                stmts: vec![
                    assign(3, 129),
                    Stmt::brif(Cond::Eq, Expr::reg(4, 32), Expr::number(0), 0x1020),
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
                    Stmt {
                        at: None,
                        kind: StmtKind::Call(Call {
                            floats_named: true,
                            outputs: vlk_ir::ir::fallback_call_outputs(
                                Convention::SyscallMips,
                                vlk_base::target::Isa::Mips32,
                                None,
                            ),
                            ..Call::new(CallKind::Syscall, Convention::SyscallMips)
                        }),
                    },
                    Stmt::ret(Expr::reg(0, 32)),
                ],
            },
        ];
        super::call_arguments::set_up_arguments(&mut ir, None, None, &Default::default());
        let StmtKind::Call(Call {
            args: Some(args), ..
        }) = &ir.code.blocks[2].stmts[2].kind
        else {
            panic!("arguments");
        };
        args.len()
    };
    // Both ways in wake: the number, the address, the operation and
    // the count.
    assert_eq!(arguments(129), 4);
    // One way in sets another operation: the number, the four argument registers
    // and the two words on the stack.
    assert_eq!(arguments(7), 7);
}

#[test]
fn a_virtual_call_is_given_the_object_its_table_is_loaded_from() {
    use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef};
    use vlk_types::types::{CallKind, Convention};
    let convention = Convention::SysV;
    let first = convention.arguments()[0];
    let word = |addr| Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    };
    let entry = |table| word(Expr::bin(BinOp::Add, table, Expr::number(16)));
    for (through, given) in [
        (entry(word(Expr::reg(first, 64))), Some(1)),
        (entry(Expr::reg(first, 64)), None),
        (Expr::reg(first, 64), None),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                Stmt::assign(
                    RegRef {
                        index: first,
                        width: 64,
                    },
                    word(Expr::number(0x5000)),
                ),
                Stmt {
                    at: None,
                    kind: StmtKind::Call(Call {
                        through: Some(through.clone()),
                        ..Call::new(CallKind::Invoke, convention)
                    }),
                },
            ],
        );
        super::call_arguments::set_up_arguments(&mut ir, None, None, &Default::default());
        let StmtKind::Call(Call { args, .. }) = &ir.code.blocks[0].stmts[1].kind else {
            panic!("a call");
        };
        assert_eq!(args.as_ref().map(Vec::len), given, "{through:?}");
    }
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
        (Isa::I386, Convention::SyscallI386, 4, 32),
    ] {
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                Stmt::assign(
                    RegRef {
                        index: convention.arguments()[0],
                        width: bits,
                    },
                    Expr::number(number),
                ),
                Stmt {
                    at: None,
                    kind: StmtKind::Call(Call {
                        floats_named: true,
                        outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, None),
                        ..Call::new(CallKind::Syscall, convention)
                    }),
                },
            ],
        );
        super::call_arguments::set_up_arguments(&mut ir, None, None, &Default::default());
        let StmtKind::Call(Call {
            args: Some(args),
            outputs,
            ..
        }) = &ir.code.blocks[0].stmts[1].kind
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
        crate::lift::system_calls::system_call_arguments(
            Isa::Mips32,
            Convention::SyscallMips,
            number,
            None,
        )
        .map(<[u16]>::to_vec)
    };
    let arguments = Convention::SyscallMips.arguments();
    // stat64(path, buffer), by its number under O32.
    assert_eq!(registers(4213), Some(arguments[1..3].to_vec()));
    // getpid takes none, and mmap all four registers before the stack.
    assert_eq!(registers(4020), Some(Vec::new()));
    assert_eq!(registers(4090), Some(arguments[1..5].to_vec()));
    // The kernel returns the two ends of a pipe in registers.
    assert_eq!(registers(4042), Some(Vec::new()));
    // A number without a name is given every register, so that a
    // function that only makes the call keeps its parameters.
    assert_eq!(registers(4999), Some(arguments[1..5].to_vec()));
    assert_eq!(
        crate::lift::system_calls::system_call_arguments(
            Isa::X86_64,
            Convention::SyscallX86,
            9999,
            None
        ),
        None
    );
    // Waking through a futex takes three arguments, waiting four, and
    // an operation not known all there are in registers.
    let futex = |operation| {
        crate::lift::system_calls::system_call_arguments(
            Isa::Mips32,
            Convention::SyscallMips,
            4238,
            operation,
        )
        .map(<[u16]>::len)
    };
    assert_eq!(futex(Some(129)), Some(3));
    assert_eq!(futex(Some(128)), Some(4));
    assert_eq!(futex(None), Some(4));
    assert_eq!(
        crate::lift::system_calls::system_call_arguments(
            Isa::X86_64,
            Convention::SyscallX86,
            202,
            Some(1)
        )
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

/// The bytes of the float that the first function of `code` returns; the functions start
/// at `starts`.
fn float_returned(isa: Isa, code: &[u8], starts: &[u64]) -> u8 {
    let mut image = Image::from_code(isa, 0, code.to_vec());
    let ends = starts.iter().skip(1).copied().chain([code.len() as u64]);
    for (&addr, end) in starts.iter().zip(ends) {
        let function = vlk_loader::loader::Function {
            addr,
            size: Some(end - addr),
            size_estimated: false,
            name: None,
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        };
        image.functions.insert(addr, function);
    }
    super::summary(&vlk_program::program::Program::new(image), starts[0]).float_return
}

#[test]
fn a_float_stored_last_is_no_result_beside_an_integer_made_only_to_return() {
    // mov eax, edi; shr eax, 3; cvtsi2sd xmm0, esi; movsd [rdx], xmm0; ret
    let stored = [
        0x89, 0xf8, 0xc1, 0xe8, 0x03, 0xf2, 0x0f, 0x2a, 0xc6, 0xf2, 0x0f, 0x11, 0x02, 0xc3,
    ];
    assert_eq!(float_returned(Isa::X86_64, &stored, &[0]), 0);
    // As before, with the integer stored too: mov [rcx], eax before the ret
    let both = [
        0x89, 0xf8, 0xc1, 0xe8, 0x03, 0xf2, 0x0f, 0x2a, 0xc6, 0xf2, 0x0f, 0x11, 0x02, 0x89, 0x01,
        0xc3,
    ];
    assert_eq!(float_returned(Isa::X86_64, &both, &[0]), 8);
}

#[test]
fn two_words_moved_into_a_pair_of_mips_float_registers_are_a_double() {
    let returned = |words: &[u32]| {
        let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        float_returned(Isa::Mips32, &code, &[0])
    };
    let (low, high) = (0x4484_0000, 0x4485_0800); // mtc1 $a0, $f0; mtc1 $a1, $f1
    let ret = [0x03e0_0008, 0]; // jr $ra; nop
    assert_eq!(returned(&[low, high, ret[0], ret[1]]), 8);
    assert_eq!(returned(&[high, low, ret[0], ret[1]]), 8);
    assert_eq!(returned(&[low, ret[0], ret[1]]), 4);
}

#[test]
fn a_float_parameter_left_in_place_is_returned_with_the_value_of_another_path() {
    let returned = |code: &[u8]| float_returned(Isa::X86_64, code, &[0]);
    // test edi, edi; jle 1f; mulss xmm0, xmm1; 1: ret
    assert_eq!(
        returned(&[0x85, 0xff, 0x7e, 0x04, 0xf3, 0x0f, 0x59, 0xc1, 0xc3]),
        4
    );
    // test edi, edi; jle 1f; addss xmm0, xmm1; movss [rsi], xmm0; 1: ret
    assert_eq!(
        returned(&[
            0x85, 0xff, 0x7e, 0x08, 0xf3, 0x0f, 0x58, 0xc1, 0xf3, 0x0f, 0x11, 0x06, 0xc3
        ]),
        0
    );
}

#[test]
fn a_float_parameter_left_in_place_is_returned_with_what_a_call_leaves() {
    // test edi, edi; jne f; ret; f: mulsd xmm0, xmm0; ret
    let called = [0x85, 0xff, 0x75, 0x01, 0xc3, 0xf2, 0x0f, 0x59, 0xc0, 0xc3];
    assert_eq!(float_returned(Isa::X86_64, &called, &[0, 5]), 8);
    // cbz w0, 1f; b f; 1: ret; f: fmul d0, d0, d0; ret
    let words = [
        0x3400_0040u32,
        0x1400_0002,
        0xd65f_03c0,
        0x1e60_0800,
        0xd65f_03c0,
    ];
    let code: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    assert_eq!(float_returned(Isa::AArch64, &code, &[0, 12]), 8);
    // test edi, edi; jne 1f; xor eax, eax; ret; 1: addsd xmm0, xmm0; cvttsd2si eax, xmm0; ret
    let integer = [
        0x85, 0xff, 0x75, 0x03, 0x31, 0xc0, 0xc3, 0xf2, 0x0f, 0x58, 0xc0, 0xf2, 0x0f, 0x2c, 0xc0,
        0xc3,
    ];
    assert_eq!(float_returned(Isa::X86_64, &integer, &[0]), 0);
}

fn float_result(
    blocks: &[vlk_ir::ir::Block],
    image: &Image,
    callee_float: &dyn Fn(u64) -> u8,
) -> Option<vlk_types::types::Precision> {
    super::float_result::float_result_read(
        blocks,
        image,
        callee_float,
        || false,
        || false,
        |_, _| None,
    )
}

fn ends_through_pointer(isa: Isa, code: Vec<u8>) -> Option<Stmt> {
    let size = code.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
    let mut blocks =
        crate::analysis::lifts::lift(&program, 0, size, &FxHashSet::default()).expect("lifts");
    super::lifted::tail_calls_through_pointers(&mut blocks, program.image(), 0);
    blocks[0].stmts.iter().rev().nth(1).cloned()
}

#[test]
fn a_jump_through_a_register_is_a_tail_call_only_with_the_stack_as_on_entry() {
    // jmp rax
    assert!(matches!(
        ends_through_pointer(Isa::X86_64, vec![0xff, 0xe0]),
        Some(Stmt {
            kind: StmtKind::Call(_),
            ..
        })
    ));
    // mov rax, rdi; jmp rax
    assert!(matches!(
        ends_through_pointer(Isa::X86_64, vec![0x48, 0x89, 0xf8, 0xff, 0xe0]),
        Some(Stmt {
            kind: StmtKind::Call(_),
            ..
        })
    ));
    // mov eax, [esp + 4]; jmp eax
    assert!(matches!(
        ends_through_pointer(Isa::I386, vec![0x8b, 0x44, 0x24, 0x04, 0xff, 0xe0]),
        Some(Stmt {
            kind: StmtKind::Call(_),
            ..
        })
    ));
    // jr t1
    assert!(matches!(
        ends_through_pointer(Isa::RiscV32, vec![0x67, 0x00, 0x03, 0x00]),
        Some(Stmt {
            kind: StmtKind::Call(_),
            ..
        })
    ));
    // lea eax, [ecx + 8]; jmp eax
    assert!(!matches!(
        ends_through_pointer(Isa::I386, vec![0x8d, 0x41, 0x08, 0xff, 0xe0]),
        Some(Stmt {
            kind: StmtKind::Call(_),
            ..
        })
    ));
    // lea rax, [rdi + 8]; jmp rax
    assert!(!matches!(
        ends_through_pointer(Isa::X86_64, vec![0x48, 0x8d, 0x47, 0x08, 0xff, 0xe0]),
        Some(Stmt {
            kind: StmtKind::Call(_),
            ..
        })
    ));
    // push rbx; jmp rax
    assert!(!matches!(
        ends_through_pointer(Isa::X86_64, vec![0x53, 0xff, 0xe0]),
        Some(Stmt {
            kind: StmtKind::Call(_),
            ..
        })
    ));
}

#[test]
fn a_jump_through_a_table_of_places_in_the_function_is_no_tail_call() {
    // jmp [rax*8 + 0x10], where the word at 0x10 is the address of a case or of
    // another function.
    for (case, tail) in [(0x8u64, false), (0x1000, true)] {
        let mut code = vec![0xff, 0x24, 0xc5, 0x10, 0, 0, 0];
        code.resize(0x10, 0xc3);
        code.extend_from_slice(&case.to_le_bytes());
        let program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code));
        let mut blocks =
            crate::analysis::lifts::lift(&program, 0, 7, &FxHashSet::default()).expect("lifts");
        super::lifted::tail_calls_through_pointers(&mut blocks, program.image(), 0);
        let called = blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)));
        assert_eq!(called, tail, "{case:#x}");
    }
}

#[test]
fn an_arm_jump_through_a_loaded_word_is_a_tail_call() {
    let ends = |words: &[u32]| {
        let code = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        matches!(
            ends_through_pointer(Isa::Arm32, code),
            Some(Stmt {
                kind: StmtKind::Call(_),
                ..
            })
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
    program
        .image_mut()
        .imports
        .insert(0x1000, "free".to_owned());
    let mut outputs =
        vlk_ir::ir::fallback_call_outputs(Convention::SysV, vlk_base::target::Isa::X86_64, None);
    outputs.swap(0, 1);
    let expected = outputs.clone();
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    through: Some(Expr::Load {
                        addr: Box::new(Expr::number(0x1000)),
                        width: 8,
                        signed: false,
                    }),
                    args: Some(Vec::new()),
                    floats_named: true,
                    outputs,
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
                }),
            },
            Stmt::ret(Expr::reg(0, 64)),
        ],
    );
    ir.declaration.ret_type = CType::U64;
    super::call_return::apply_call_return(&mut ir, &program);
    assert_eq!(ir.declaration.ret_type, CType::Void);
    assert_eq!(
        ir.code.blocks[0].stmts[0].call_outputs(),
        expected.as_slice()
    );
    assert!(matches!(
        &ir.code.blocks[0].stmts[1].kind,
        StmtKind::Ret {
            value: Expr::Const(0, _),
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
                    Stmt::assign(
                        RegRef {
                            index: slot,
                            width: 64,
                        },
                        Expr::Load {
                            addr: Box::new(Expr::number(0x1000)),
                            width: 4,
                            signed: false,
                        },
                    ),
                    Stmt {
                        at: None,
                        kind: StmtKind::Call(Call {
                            target: Some(0x2000),
                            args: Some(Vec::new()),
                            floats_named: true,
                            outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, clobbers),
                            clobbers,
                            ..Call::new(vlk_types::types::CallKind::Invoke, convention)
                        }),
                    },
                    Stmt::ret(Expr::reg(slot, 32)),
                ],
            }];
            assert_eq!(
                float_result(&blocks, &Image::from_code(isa, 0, Vec::new()), &|_| 0),
                (!changed).then_some(Precision::Single)
            );
            assert_eq!(
                float_result(&blocks, &Image::from_code(isa, 0, Vec::new()), &|_| 8),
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
    let assign = |index, value| Stmt::assign(RegRef { index, width: 64 }, value);
    let moved = |by: u64| {
        assign(
            sp,
            Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(by)),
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
            stmts.push(Stmt::store(Expr::reg(sp, 64), Expr::reg(0, 64), 8));
        }
        stmts.extend([
            assign(
                slot,
                Expr::Load {
                    addr: Box::new(Expr::number(0x1000)),
                    width: 8,
                    signed: false,
                },
            ),
            assign(0, reload.clone()),
            moved(8),
            Stmt::ret(Expr::reg(0, 64)),
        ]);
        [vlk_ir::ir::Block { start: 0, stmts }]
    };
    let image = Image::from_code(Isa::X86_64, 0, Vec::new());
    assert_eq!(
        float_result(&body(true), &image, &|_| 0),
        Some(Precision::Double)
    );
    // Without the push the load is a value of the function's own.
    assert_eq!(float_result(&body(false), &image, &|_| 0), None);
}

#[test]
fn known_float_forwarding_requires_the_fp_output_register() {
    use vlk_ir::ir::{Expr, FunctionIr, VARIABLE_BASE};
    use vlk_types::types::{CType, Convention};
    for present in [false, true] {
        let mut program =
            vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, Vec::new()));
        program
            .image_mut()
            .imports
            .insert(0x1000, "strtod".to_owned());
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
                Stmt {
                    at: None,
                    kind: StmtKind::Call(Call {
                        through: Some(Expr::Load {
                            addr: Box::new(Expr::number(0x1000)),
                            width: 8,
                            signed: false,
                        }),
                        args: Some(Vec::new()),
                        floats_named: true,
                        outputs,
                        ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
                    }),
                },
                Stmt::ret(Expr::reg(returned, 64)),
            ],
        );
        ir.declaration.ret_type = CType::U64;
        super::call_return::apply_call_return(&mut ir, &program);
        assert_eq!(
            ir.declaration.ret_type,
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
    let assign = |register: u16, value: Expr, at: u64| Stmt {
        at: Some(at),
        kind: StmtKind::Assign {
            dest: RegRef {
                index: register,
                width: 64,
            },
            value,
        },
    };
    let call = Stmt {
        at: Some(0x100c),
        kind: StmtKind::Call(Call {
            through: Some(Expr::reg(0, 64)),
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::new(CallKind::Invoke, Convention::SysV)
        }),
    };
    // rdi = 1; rsi = 2; [sp + 8] = rsi; call *rax: the store reads rsi, so
    // the call takes rdi alone. Once the store is gone as dead, only the
    // writes as the machine made them still tell.
    let arguments = |stmts: Vec<Stmt>, dropped: &[usize]| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.code.blocks = vec![Block {
            start: 0x1000,
            stmts,
        }];
        let consumed = super::call_arguments::consumed_writes(&mut ir, None);
        for index in dropped.iter().rev() {
            ir.code.blocks[0].stmts.remove(*index);
        }
        super::call_arguments::set_up_arguments(&mut ir, None, None, &consumed);
        let Some(Stmt {
            kind: StmtKind::Call(Call { args, .. }),
            ..
        }) = ir.code.blocks[0]
            .stmts
            .iter()
            .find(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
        else {
            panic!("a call");
        };
        args.as_ref().map(Vec::len)
    };
    let store = Stmt {
        at: Some(0x1008),
        kind: StmtKind::Store {
            addr: Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(8)),
            value: Expr::reg(6, 64),
            width: 8,
        },
    };
    let rdi = assign(7, Expr::number(1), 0x1000);
    let rsi = assign(6, Expr::number(2), 0x1004);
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
    if let StmtKind::Call(Call { convention, .. }) = &mut cdecl.kind {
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
            .map(|register| {
                Stmt::assign(
                    RegRef {
                        index: *register,
                        width: 64,
                    },
                    Expr::number(1),
                )
            })
            .collect();
        stmts.push(Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                target: Some(target),
                outputs: vlk_ir::ir::fallback_call_outputs(
                    Convention::SysV,
                    vlk_base::target::Isa::X86_64,
                    None,
                ),
                ..Call::new(kind, Convention::SysV)
            }),
        });
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.code.blocks = vec![Block {
            start: 0x1000,
            stmts,
        }];
        super::call_arguments::set_up_arguments(&mut ir, Some(&image), None, &Default::default());
        let Some(Stmt {
            kind: StmtKind::Call(Call { args, .. }),
            ..
        }) = ir.code.blocks[0].stmts.last()
        else {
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
    program
        .image_mut()
        .imports
        .insert(0x1000, "sigaction".to_owned());
    let mut outputs =
        vlk_ir::ir::fallback_call_outputs(Convention::SysV, vlk_base::target::Isa::X86_64, None);
    for output in &mut outputs {
        output.dest.index = VARIABLE_BASE + output.register;
    }
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    through: Some(Expr::Load {
                        addr: Box::new(Expr::number(0x1000)),
                        width: 8,
                        signed: false,
                    }),
                    args: Some(Vec::new()),
                    floats_named: true,
                    outputs,
                    ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
                }),
            },
            Stmt::branch(0x10),
        ],
    );
    ir.code.blocks.push(Block {
        start: 0x10,
        stmts: vec![Stmt::ret(Expr::reg(VARIABLE_BASE, 64))],
    });
    ir.declaration.ret_type = CType::I64;
    let mut used = ir.clone();
    super::call_return::apply_call_return(&mut ir, &program);
    assert_eq!(ir.declaration.ret_type.to_string(), "int");

    // A result the function also writes through is wider than the callee
    // is declared to return, so its own type stays.
    used.code.blocks[1].stmts.insert(
        0,
        Stmt::store(Expr::reg(VARIABLE_BASE, 64), Expr::number(0), 8),
    );
    super::call_return::apply_call_return(&mut used, &program);
    assert_eq!(used.declaration.ret_type, CType::I64);
}

/// `(long)atoi(s) + 1` differs from the `int` where that is the largest.
#[test]
fn a_sum_wider_than_the_result_of_its_callee_keeps_its_width() {
    use vlk_ir::ir::{BinOp, Expr, FunctionIr, VARIABLE_BASE};
    use vlk_types::types::{CType, Convention};
    let isa = vlk_base::target::Isa::RiscV64;
    let mut program = vlk_program::program::Program::new(Image::from_code(isa, 0, Vec::new()));
    program
        .image_mut()
        .imports
        .insert(0x1000, "atoi".to_owned());
    let mut outputs = vlk_ir::ir::fallback_call_outputs(Convention::Lp64, isa, None);
    for output in &mut outputs {
        output.dest.index = VARIABLE_BASE + output.register;
    }
    let result = outputs[0].dest.index;
    let call = Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            through: Some(Expr::load(Expr::number(0x1000), 8)),
            args: Some(Vec::new()),
            floats_named: true,
            outputs,
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Lp64)
        }),
    };
    let sum = Expr::op(BinOp::Add, 64, Expr::reg(result, 64), Expr::number(1));
    let mut ir = FunctionIr::single_block(isa, vec![call, Stmt::ret(sum)]);
    for (own, expected) in [(CType::I64, "int64_t"), (CType::I32, "int")] {
        ir.declaration.ret_type = own;
        super::call_return::apply_call_return(&mut ir, &program);
        assert_eq!(ir.declaration.ret_type.to_string(), expected);
    }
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
        program.image_mut().functions.insert(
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
        super::analyze(&program, &program.image().functions[&addr], None)
            .expect("the code lifts")
            .ir
            .declaration
            .ret_type
    };
    assert!(returned(0).is_pointer());
    assert_eq!(returned(0x1c), CType::pointer_to(CType::Void));
    assert_eq!(returned(0x20).integer().map(|(bits, _)| bits), Some(64));
}

/// Only a function whose callers take the low word alone returns the word its callee does.
#[test]
fn a_word_a_callee_returns_is_passed_on_as_wide_as_callers_read_it() {
    let words: [u32; 6] = [
        0x5280_0000, // 0x0: mov w0, #0; ret
        0xd65f_03c0,
        0xb940_0000, // 0x8: ldr w0, [x0]; ret
        0xd65f_03c0,
        0x17ff_fffc, // 0x10: b 0x0
        0x17ff_fffd, // 0x14: b 0x8
    ];
    let code = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    let isa = vlk_base::target::Isa::AArch64;
    let mut program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
    for (addr, size) in [(0, 8), (8, 8), (0x10, 4), (0x14, 4)] {
        vlk_loader::loader::upsert(
            &mut program.image_mut().functions,
            addr,
            Some(format!("f_{addr:x}")),
            Some(size),
            vlk_loader::loader::NameSource::Symtab,
        );
    }
    for (addr, narrow, bits) in [(0x10, false, 64), (0x14, true, 32)] {
        assert_eq!(super::summary(&program, addr).narrow_return, narrow);
        let function = &program.image().functions[&addr];
        let ir = super::analyze(&program, function, None).unwrap().ir;
        assert_eq!(
            ir.declaration.ret_type.integer().map(|(bits, _)| bits),
            Some(bits)
        );
    }
}

#[test]
fn callees_that_tell_nothing_take_no_place_among_the_neighbors() {
    let pointed = 0x100;
    let caller = 0x110;
    // Functions that only return, and `mov eax, [rdi]; ret`.
    let mut code = vec![0xc3; pointed as usize];
    code.extend_from_slice(&[0x8b, 0x07, 0xc3]);
    code.resize(caller as usize, 0xc3);
    // push rbx; mov rbx, rdi; a call of each; mov rdi, rbx; call; pop rbx; ret
    code.extend_from_slice(&[0x53, 0x48, 0x89, 0xfb]);
    let call = |code: &mut Vec<u8>, target: u64| {
        let next = code.len() as i64 + 5;
        code.push(0xe8);
        code.extend_from_slice(&((target as i64 - next) as i32).to_le_bytes());
    };
    let empty: Vec<u64> = (1..=super::sharing::NEIGHBORS as u64 + 1)
        .map(|index| index * 0x10)
        .collect();
    for target in &empty {
        call(&mut code, *target);
    }
    code.extend_from_slice(&[0x48, 0x89, 0xdf]);
    call(&mut code, pointed);
    code.extend_from_slice(&[0x5b, 0xc3]);
    let size = code.len() as u64 - caller;
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code));
    let sizes = empty.iter().map(|addr| (*addr, 1));
    for (addr, size) in sizes.chain([(pointed, 3), (caller, size)]) {
        program.image_mut().functions.insert(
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
    let analysis = super::analyze(&program, &program.image().functions[&caller], None)
        .expect("the code lifts");
    assert_eq!(
        super::sharing::neighbors(&program, &analysis),
        vec![pointed]
    );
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
        .image()
        .functions
        .values()
        .find(|function| function.name.as_deref() == Some("in_range"))
        .expect("in_range");
    let ir = super::analyze(&program, function, None)
        .expect("the code lifts")
        .ir;
    assert_eq!(ir.declaration.ret_type.to_string().trim_end(), "_Bool");
    let text = ir.render();
    assert!(!text.contains("rax"), "{text}");
    assert!(!text.contains("0xffffffffffffff00"), "{text}");
}

#[test]
fn a_zero_result_takes_the_precision_of_the_other_paths() {
    use vlk_ir::ir::{Block, Expr, Operation, RegRef, Stmt};
    use vlk_types::types::Precision;

    let slot = vlk_arch::arch::aarch64::V0;
    let written = |value| {
        Stmt::assign(
            RegRef {
                index: slot,
                width: 64,
            },
            value,
        )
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
                    Stmt::brif(vlk_ir::ir::Cond::Eq, Expr::reg(1, 64), Expr::number(0), 8),
                ],
            ),
            block(4, vec![written(second)]),
            block(8, vec![Stmt::ret(Expr::reg(0, 64))]),
        ];
        float_result(
            &blocks,
            &Image::from_code(Isa::AArch64, 0, Vec::new()),
            &|_| 0,
        )
    };
    let (single, double) = (Precision::Single, Precision::Double);
    assert_eq!(result(Expr::number(0), sum(single)), Some(single));
    assert_eq!(result(sum(single), Expr::number(0)), Some(single));
    assert_eq!(result(Expr::number(0), sum(double)), Some(double));
    assert_eq!(result(sum(single), sum(double)), Some(double));
}

#[test]
fn a_float_every_known_case_leaves_is_the_result() {
    use vlk_arch::arch::x86::{X87_RESULT, XMM0, st};
    use vlk_ir::ir::{Block, Call, CallOutput, Expr, RegRef, Stmt, StmtKind};
    use vlk_types::types::{CallKind, Convention, Precision};

    let blocks = |cases: Vec<(i64, u64)>, write: Stmt| {
        let table = Stmt {
            at: None,
            kind: StmtKind::Switch {
                width: 64,
                index: Expr::reg(1, 64),
                cases,
                default: None,
                open: true,
            },
        };
        [
            vec![table],
            vec![write, Stmt::branch(16)],
            vec![Stmt::ret(Expr::reg(0, 64))],
        ]
        .into_iter()
        .zip([0, 8, 16])
        .map(|(stmts, start)| Block { start, stmts })
        .collect::<Vec<_>>()
    };
    let load = Expr::Load {
        addr: Box::new(Expr::number(0x1000)),
        width: 8,
        signed: false,
    };
    let float = Stmt::assign(
        RegRef {
            index: XMM0,
            width: 64,
        },
        load,
    );
    let call = Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x2000),
            args: Some(Vec::new()),
            outputs: vec![CallOutput {
                register: X87_RESULT,
                dest: RegRef {
                    index: st(0, false),
                    width: 64,
                },
            }],
            ..Call::new(CallKind::Invoke, Convention::Cdecl)
        }),
    };
    let image = Image::from_code(Isa::X86_64, 0, Vec::new());
    // The second list has a case that goes round the write.
    for (cases, set) in [(vec![(0, 8)], true), (vec![(0, 8), (1, 16)], false)] {
        assert_eq!(
            float_result(&blocks(cases.clone(), float.clone()), &image, &|_| 0),
            set.then_some(Precision::Double)
        );
        let whole = Stmt::from(Call {
            outputs: vec![CallOutput {
                register: st(0, false),
                dest: RegRef {
                    index: st(0, false),
                    width: 64,
                },
            }],
            ..Call::new(CallKind::Invoke, Convention::SysV)
        });
        for call in [&call, &whole] {
            let left = super::x87_result::left_by_calls(&blocks(cases.clone(), call.clone()));
            assert_eq!(left[2], set);
        }
    }
}

/// 0: movsb; std; dec ecx; jnz 0; mov rax, rdi; ret
#[test]
fn the_direction_flag_is_clear_on_entry_alone() {
    use vlk_eval::eval;
    let code = vec![0xa4, 0xfd, 0xff, 0xc9, 0x75, 0xfa, 0x48, 0x89, 0xf8, 0xc3];
    let function = vlk_loader::loader::Function {
        addr: 0,
        size: Some(code.len() as u64),
        size_estimated: false,
        name: Some("back".into()),
        aliases: Vec::new(),
        library: None,
        sources: Vec::new(),
    };
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code));
    program.image_mut().functions.insert(0, function.clone());
    let ir = super::lift_function(&program, &function)
        .expect("the code lifts")
        .ir;
    let setup = eval::Setup {
        seed: 0,
        convention: eval::Convention {
            arguments: &[],
            clobbered: &[],
        },
        registers: &[(1, 2), (6, 0x2000), (7, 0x1000)],
        memory: &[],
        step_limit: 100,
    };
    let outcome = eval::run(&ir, &setup);
    assert!(
        matches!(outcome, eval::Outcome::Return { value: 0x1000, .. }),
        "{outcome:?}\n{}",
        ir.render()
    );
}

/// The callee leaves a double where the convention returns one.
#[test]
fn a_jump_to_a_function_returns_the_float_it_left() {
    use vlk_ir::ir::visit::{collect_reads, statement_writes};
    use vlk_types::types::CType;
    let cases: [(Isa, &[u8], &[u8]); 3] = [
        // jmp 0x10; fld qword [esp + 4]; ret
        (
            Isa::I386,
            &[0xe9, 0x0b, 0, 0, 0],
            &[0xdd, 0x44, 0x24, 0x04, 0xc3],
        ),
        // jmp 0x10; addsd xmm0, xmm0; ret
        (
            Isa::X86_64,
            &[0xe9, 0x0b, 0, 0, 0],
            &[0xf2, 0x0f, 0x58, 0xc0, 0xc3],
        ),
        // b 0x10; fadd d0, d0, d0; ret
        (
            Isa::AArch64,
            &[0x04, 0, 0, 0x14],
            &[0x00, 0x28, 0x60, 0x1e, 0xc0, 0x03, 0x5f, 0xd6],
        ),
    ];
    for (isa, jump, callee) in cases {
        let mut code = jump.to_vec();
        code.resize(0x10, 0);
        code.extend(callee);
        let mut image = Image::from_code(isa, 0, code);
        let function = |addr, size: usize| vlk_loader::loader::Function {
            addr,
            size: Some(size as u64),
            size_estimated: false,
            name: None,
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        };
        let jumping = function(0, jump.len());
        image.functions.insert(0, jumping.clone());
        image.functions.insert(0x10, function(0x10, callee.len()));
        let program = vlk_program::program::Program::new(image);
        let ir = super::lift_function(&program, &jumping)
            .expect("the code lifts")
            .ir;
        assert_eq!(
            ir.declaration.ret_type,
            CType::Named("double".into()),
            "{isa:?}"
        );
        let [before @ .., last] = ir.code.blocks[0].stmts.as_slice() else {
            panic!("{isa:?}: an empty block");
        };
        let StmtKind::Ret { value, .. } = &last.kind else {
            panic!("{isa:?}: {last:?}");
        };
        let mut read = FxHashSet::default();
        collect_reads(value, &mut read);
        let written: FxHashSet<u16> = before.iter().flat_map(statement_writes).collect();
        assert!(
            !read.is_empty() && read.is_subset(&written),
            "{isa:?}\n{}",
            ir.render()
        );
    }
}

/// A closure's code takes the closure after the arguments in registers, and a call of it
/// passes it there.
#[test]
fn a_go_closure_is_the_last_argument_and_parameter_in_registers() {
    use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, RegRef};
    use vlk_types::types::Convention;
    for (isa, convention, code) in [
        (Isa::X86_64, Convention::GoAmd64, 12),
        (Isa::AArch64, Convention::GoArm64, 27),
    ] {
        let closure = convention.closure().unwrap();
        let first = convention.arguments()[0];
        let reg = |index| Expr::reg(index, 64);
        let set = |index, value| Stmt::assign(RegRef::new(index, 64), value);
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                set(closure, reg(first)),
                set(code, Expr::load(reg(closure), 8)),
                set(first, Expr::number(7)),
                Call::through(reg(code), convention).into(),
                Stmt::ret(Expr::number(0)),
            ],
        );
        ir.declaration.convention = convention;
        let consumed = super::call_arguments::consumed_writes(&mut ir, None);
        super::call_arguments::set_up_arguments(&mut ir, None, None, &consumed);
        let StmtKind::Call(call) = &ir.code.blocks[0].stmts[3].kind else {
            unreachable!();
        };
        assert_eq!(call.args, Some(vec![reg(first), reg(closure)]));
        assert_eq!(call.closure, None);

        let value = Expr::load(Expr::bin(BinOp::Add, reg(closure), Expr::number(8)), 8);
        let body = [Block {
            start: 0x1000,
            stmts: vec![Stmt::ret(Expr::bin(BinOp::Add, value, reg(first)))],
        }];
        let params =
            super::signature::recover_with(&body, &[], isa, convention, true, &|_| None).params;
        let registers: Vec<u16> = params.iter().map(|param| param.index).collect();
        assert_eq!(registers, [first, closure]);
        assert_eq!(params[1].name, "closure");
    }
}
