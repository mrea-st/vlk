use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{CallOutput, RegRef, VARIABLE_BASE};
use vlk_loader::loader::{Function, Section};

#[test]
fn pointer_offsets_smt_preserve_native_addresses() {
    use vlk_smt::smt::Proofs;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::I386, 0, Vec::new()));
    let tracker = Tracker {
        program: &program,
        sp: 4,
        loads: Default::default(),
        constructors: false,
        returns: None,
    };
    let mut proofs = Proofs::default();
    for offset in [
        0,
        1,
        u64::from(u32::MAX),
        0x1_0000_0000,
        i64::MAX as u64,
        u64::MAX,
    ] {
        let before = Expr::unfolded(
            BinOp::And,
            Expr::unfolded(BinOp::Add, Expr::reg(4, 64), Expr::number(offset)),
            Expr::number(u64::from(u32::MAX)),
        );
        let Value::Sym(_, narrowed) = tracker.eval(&State::entry(), &before, (0, 0), &mut 0) else {
            panic!("symbolic pointer must retain its base");
        };
        let after = Expr::unfolded(BinOp::Add, Expr::reg(4, 32), Expr::number(narrowed));
        proofs.expression(format!("pointer-offset/{offset:x}"), &before, &after, 32);
    }
    if Proofs::available() {
        proofs.check();
    }
    let below = Value::Sym(Base::Entry(4), 0xffff_fffe);
    let start = Value::Sym(Base::Entry(4), 0);
    assert!(tracker.may_alias((below, 4), (start, 1), false));
    assert!(!tracker.may_alias((below, 2), (start, 1), false));
    let ends = [(Value::Const(0, None), 8), (Value::Const(1 << 63, None), 8)];
    assert!(tracker.may_alias(ends[0], ends[1], false));
    let wide_image =
        vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, Vec::new()));
    let wide_tracker = Tracker {
        program: &wide_image,
        ..tracker
    };
    assert!(!wide_tracker.may_alias(ends[0], ends[1], false));
}

#[test]
fn stored_code_addresses_use_the_target_pointer_width() {
    for (isa, code) in [
        (Isa::I386, vec![0x8b, 0x44, 0x24, 4, 0xc3]),
        (Isa::X86_64, vec![0x8d, 0x47, 1, 0xc3]),
        (
            Isa::Arm32,
            [0xe2800001u32, 0xe12fff1e]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect(),
        ),
        (
            Isa::AArch64,
            [0x11000400u32, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect(),
        ),
    ] {
        let size = code.len() as u64;
        let mut program = vlk_program::program::Program::new(Image::from_code(isa, 0x80, code));
        program.image_mut().functions.insert(
            0x80,
            Function {
                addr: 0x80,
                size: Some(size),
                size_estimated: false,
                name: Some("increment".to_owned()),
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            },
        );
        let width = vlk_arch::arch::pointer_bytes(isa);
        for offset in [0, 8, u64::from(u32::MAX)] {
            for overlap in [false, true] {
                let slot = Expr::bin(
                    BinOp::Add,
                    Expr::reg(vlk_arch::arch::stack_pointer(isa), 64),
                    Expr::number(offset),
                );
                let mut stmts = vec![Stmt::store(slot.clone(), Expr::number(0x80), width)];
                if overlap {
                    stmts.push(Stmt::store(slot.clone(), Expr::reg(3, 64), 1));
                }
                stmts.push(crate::lift::call_through(
                    vlk_types::types::CallKind::Invoke,
                    program.image(),
                    Expr::Load {
                        addr: Box::new(slot),
                        width,
                        signed: false,
                    },
                ));
                stmts.push(Stmt::ret(Expr::reg(0, 64)));
                let mut blocks = [Block { start: 0, stmts }];
                resolve(&mut blocks, &[], &program);
                let call = blocks[0]
                    .stmts
                    .iter()
                    .find(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
                    .unwrap();
                assert_eq!(
                    matches!(
                        &call.kind,
                        StmtKind::Call(Call {
                            target: Some(0x80),
                            through: None,
                            ..
                        })
                    ),
                    !overlap,
                    "{isa:?}: {call:?}"
                );
            }
        }
    }
}

fn pointer_factory(
    isa: Isa,
    table: bool,
    factory: Vec<u8>,
) -> (vlk_program::program::Program, Vec<Block>) {
    pointer_factory_to(isa, table, factory, None)
}

fn pointer_factory_to(
    isa: Isa,
    table: bool,
    factory: Vec<u8>,
    called: Option<Vec<u8>>,
) -> (vlk_program::program::Program, Vec<Block>) {
    let (caller, target) = match isa {
        Isa::X86_64 => (
            vec![
                0x48,
                0x83,
                0xec,
                8,
                0xe8,
                0x37,
                0,
                0,
                0,
                0xff,
                if table { 0x10 } else { 0xd0 },
                0x48,
                0x83,
                0xc4,
                8,
                0xc3,
            ],
            vec![0xb8, 7, 0, 0, 0, 0xc3],
        ),
        Isa::AArch64 => (
            [
                0xa9bf7bfdu32,
                0x9400000f,
                if table { 0xf9400008 } else { 0xaa0003e8 },
                0xd63f0100,
                0xa8c17bfd,
                0xd65f03c0,
            ]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect(),
            [0x528000e0u32, 0xd65f03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect(),
        ),
        Isa::Arm32
        | Isa::I386
        | Isa::RiscV32
        | Isa::RiscV64
        | Isa::Mips32
        | Isa::Mips64
        | Isa::PowerPc
        | Isa::PowerPc64
        | Isa::Wasm32
        | Isa::Unsupported => {
            unreachable!()
        }
    };
    let target = called.unwrap_or(target);
    let mut code = vec![0; 0x90];
    code[..caller.len()].copy_from_slice(&caller);
    code[0x40..0x40 + factory.len()].copy_from_slice(&factory);
    code[0x80..0x80 + target.len()].copy_from_slice(&target);
    code.extend_from_slice(&0x80u64.to_le_bytes());
    let mut program = vlk_program::program::Program::new(Image::from_code(isa, 0, code));
    program.image_mut().sections[0].size = 0x90;
    program.image_mut().sections.push(Section {
        name: ".rodata".to_owned(),
        vaddr: 0x1000,
        size: 8,
        file_offset: Some(0x90),
        file_size: 8,
        executable: false,
        loaded: true,
        read_only: true,
    });
    for (addr, size, name) in [
        (0, caller.len(), "caller"),
        (0x40, factory.len(), "factory"),
        (0x80, target.len(), "target"),
    ] {
        program.image_mut().functions.insert(
            addr,
            Function {
                addr,
                size: Some(size as u64),
                size_estimated: false,
                name: Some(name.to_owned()),
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            },
        );
    }
    let blocks = crate::analysis::lifts::lift_shared(&program, 0, caller.len() as u64, &|_| {
        Default::default()
    })
    .expect("caller lifts");
    (program, std::sync::Arc::unwrap_or_clone(blocks))
}

fn constant_factory(isa: Isa, value: u32) -> Vec<u8> {
    match isa {
        Isa::X86_64 => {
            let mut code = vec![0xb8];
            code.extend_from_slice(&value.to_le_bytes());
            code.push(0xc3);
            code
        }
        Isa::AArch64 => [0xd2800000u32 | value << 5, 0xd65f03c0]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect(),
        Isa::Arm32
        | Isa::I386
        | Isa::RiscV32
        | Isa::RiscV64
        | Isa::Mips32
        | Isa::Mips64
        | Isa::PowerPc
        | Isa::PowerPc64
        | Isa::Wasm32
        | Isa::Unsupported => {
            unreachable!()
        }
    }
}

/// The function the last call of `blocks` is resolved to.
fn resolved(program: &Program, mut blocks: Vec<Block>) -> Option<u64> {
    resolve(&mut blocks, &[], program);
    blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .rev()
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Call(Call { target, .. }) => Some(*target),
            _ => None,
        })
        .expect("a call")
}

#[test]
fn a_call_may_replace_a_table_of_functions_but_no_virtual_table() {
    // a0->8 = table; f(); (*a0->8)();
    let slot = || Expr::load(Expr::bin(BinOp::Add, Expr::reg(3, 64), Expr::number(8)), 8);
    // mov [rdi + 8], rsi; ret
    let stores = vec![0x48, 0x89, 0x77, 8, 0xc3];
    let reads = constant_factory(Isa::X86_64, 0x80);
    for (virtual_table, callee, expected) in [
        (false, &stores, None),
        (true, &stores, Some(0x80)),
        (false, &reads, Some(0x80)),
    ] {
        let (mut program, _) = pointer_factory(Isa::X86_64, false, callee.clone());
        if virtual_table {
            // The table starts after the offset to top and the type information.
            program
                .image_mut()
                .data_symbols
                .insert(0x1000 - 16, "_ZTV5Shape".into());
        }
        let Expr::Load { addr, .. } = slot() else {
            unreachable!()
        };
        let stmts = vec![
            Stmt::assign(RegRef::new(3, 64), Expr::reg(7, 64)),
            Stmt::store(*addr, Expr::address(0x1000), 8),
            crate::lift::call(
                vlk_types::types::CallKind::Invoke,
                &program,
                &|_| Default::default(),
                Some(0x40),
                0,
            ),
            crate::lift::call_through(
                vlk_types::types::CallKind::Invoke,
                program.image(),
                Expr::load(slot(), 8),
            ),
            Stmt::ret(Expr::reg(0, 64)),
        ];
        let blocks = vec![Block { start: 0, stmts }];
        assert_eq!(
            resolved(&program, blocks),
            expected,
            "virtual: {virtual_table}, {callee:x?}"
        );
    }
}

#[test]
fn a_pointer_of_two_origins_may_point_into_the_frame() {
    let (program, _) = pointer_factory(Isa::X86_64, false, constant_factory(Isa::X86_64, 0x80));
    let local = |offset| Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(offset));
    let set = |index, value| Stmt::assign(RegRef::new(index, 64), value);
    // p = a0 ? first : second; [sp + 8] = f; *p = a1; [sp + 8]();
    let chosen = |first: Expr, second: Expr| {
        let block = |start, stmts| Block { start, stmts };
        vec![
            block(
                0,
                vec![Stmt::brif(
                    vlk_ir::ir::Cond::Eq,
                    Expr::reg(7, 64),
                    Expr::number(0),
                    0x20,
                )],
            ),
            block(0x10, vec![set(3, first), Stmt::branch(0x30)]),
            block(0x20, vec![set(3, second)]),
            block(
                0x30,
                vec![
                    Stmt::store(local(8), Expr::address(0x80), 8),
                    Stmt::store(Expr::reg(3, 64), Expr::reg(6, 64), 8),
                    crate::lift::call_through(
                        vlk_types::types::CallKind::Invoke,
                        program.image(),
                        Expr::load(local(8), 8),
                    ),
                    Stmt::ret(Expr::reg(0, 64)),
                ],
            ),
        ]
    };
    assert_eq!(resolved(&program, chosen(local(8), local(16))), None);
    // Of two pointers the function was given, neither reaches its frame.
    let given = chosen(Expr::reg(1, 64), Expr::reg(2, 64));
    assert_eq!(resolved(&program, given), Some(0x80));
}

#[test]
fn overflowing_vtable_symbols_are_ignored() {
    let (mut program, _) = pointer_factory(Isa::X86_64, false, constant_factory(Isa::X86_64, 0x80));
    program
        .image_mut()
        .data_symbols
        .insert(u64::MAX - 7, "_ZTV5Shape".into());
    assert!(vtables(&program).is_empty());
}

#[test]
fn a_resolved_tail_call_stays_a_tail_call() {
    let (program, mut blocks) =
        pointer_factory(Isa::X86_64, false, constant_factory(Isa::X86_64, 0x80));
    let Some(Stmt {
        kind: StmtKind::Call(Call { kind, .. }),
        ..
    }) = blocks
        .iter_mut()
        .flat_map(|block| &mut block.stmts)
        .find(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Call(Call {
                    through: Some(_),
                    ..
                })
            )
        })
    else {
        panic!("an indirect call");
    };
    *kind = vlk_types::types::CallKind::Tail;
    resolve(&mut blocks, &[], &program);
    let resolved = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .find_map(|stmt| match &stmt.kind {
            StmtKind::Call(Call {
                kind,
                target: Some(0x80),
                ..
            }) => Some(*kind),
            _ => None,
        });
    assert_eq!(resolved, Some(vlk_types::types::CallKind::Tail));
}

#[test]
fn returned_pointer_factories_resolve_their_exact_callee() {
    for isa in [Isa::X86_64, Isa::AArch64] {
        for table in [false, true] {
            let address = if table { 0x1000 } else { 0x80 };
            let (program, mut blocks) = pointer_factory(isa, table, constant_factory(isa, address));
            let factory_before = blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .find(|stmt| {
                    matches!(
                        &stmt.kind,
                        StmtKind::Call(Call {
                            target: Some(0x40),
                            ..
                        })
                    )
                })
                .map(|stmt| format!("{stmt:?}"))
                .expect("factory call");
            resolve(&mut blocks, &[], &program);
            let calls: Vec<_> = blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
                .collect();
            assert_eq!(calls.len(), 2);
            assert_eq!(format!("{:?}", calls[0]), factory_before);
            let StmtKind::Call(Call {
                target: Some(0x80),
                via: Some(via),
                ..
            }) = &calls[1].kind
            else {
                panic!("{isa:?}: {calls:?}");
            };
            assert!(via.candidates.is_empty());
            if table {
                assert_eq!(via.table, Table::Pointer);
                assert_eq!(via.slot, 0x1000);
            }
        }
    }
}

#[test]
fn go_function_value_factories_keep_the_existing_table_provenance() {
    let (mut program, _) =
        pointer_factory(Isa::X86_64, true, constant_factory(Isa::X86_64, 0x1000));
    program.image_mut().go = true;
    for function in program.image_mut().functions.values_mut() {
        function
            .sources
            .push(vlk_loader::loader::NameSource::Pclntab);
    }
    let blocks = crate::analysis::lifts::lift_shared(
        &program,
        0,
        program.image().functions[&0].size.unwrap(),
        &|_| Default::default(),
    )
    .expect("Go caller lifts");
    let mut blocks = std::sync::Arc::unwrap_or_clone(blocks);
    resolve(&mut blocks, &[], &program);
    let calls: Vec<_> = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
        .collect();
    assert_eq!(calls.len(), 2);
    let StmtKind::Call(Call {
        target: Some(0x80),
        convention: Convention::GoAmd64,
        via: Some(via),
        ..
    }) = &calls[1].kind
    else {
        panic!("{calls:?}");
    };
    assert_eq!(via.table, Table::FuncValue);
    assert!(via.candidates.is_empty());
}

#[test]
fn a_factory_returns_a_constant_only_where_every_path_agrees_on_immutable_data() {
    type Tweak = fn(&mut vlk_program::program::Program);
    let constant = |value| constant_factory(Isa::X86_64, value);
    let tested = |code: &[&[u8]]| {
        let mut bytes = vec![0x85, 0xff, 0x75, code[0].len() as u8];
        bytes.extend(code.concat());
        bytes
    };
    // `mov rax, [0x1000]` reads the table's word.
    let mut absolute = vec![0x48, 0xa1];
    absolute.extend_from_slice(&0x1000u64.to_le_bytes());
    absolute.push(0xc3);
    fn factory(program: &mut vlk_program::program::Program) -> &mut Function {
        program.image_mut().functions.get_mut(&0x40).unwrap()
    }
    let keep: Tweak = |_| {};
    type Row = (&'static str, bool, Vec<u8>, Tweak, Option<u64>);
    let rows: Vec<Row> = vec![
        (
            "both paths return the same address",
            true,
            tested(&[&constant(0x1000), &constant(0x1000)]),
            keep,
            Some(0x1000),
        ),
        (
            "the paths return different addresses",
            true,
            tested(&[&constant(0x1000), &constant(0x80)]),
            keep,
            None,
        ),
        (
            "one path returns the argument",
            true,
            tested(&[&constant(0x1000), &[0x48, 0x89, 0xf8, 0xc3]]),
            keep,
            None,
        ),
        (
            "the argument is returned",
            true,
            vec![0x48, 0x89, 0xf8, 0xc3],
            keep,
            None,
        ),
        (
            "the paths join before returning the same address",
            true,
            tested(&[
                &[&constant(0x1000)[..5], &[0xeb, 5]].concat(),
                &constant(0x1000),
            ]),
            keep,
            Some(0x1000),
        ),
        (
            "the paths join holding different addresses",
            true,
            tested(&[
                &[&constant(0x1000)[..5], &[0xeb, 5]].concat(),
                &constant(0x80),
            ]),
            keep,
            None,
        ),
        (
            "a store through the argument comes first",
            true,
            [&[0x48, 0x89, 7][..], &constant(0x1000)].concat(),
            keep,
            None,
        ),
        (
            "a call comes first",
            true,
            [&[0xe8, 0x3b, 0, 0, 0][..], &constant(0x1000)].concat(),
            keep,
            None,
        ),
        (
            "an instruction without a model comes first",
            true,
            [&[0x0f, 0xa2][..], &constant(0x1000)].concat(),
            keep,
            None,
        ),
        (
            "a read-only word is loaded",
            false,
            absolute.clone(),
            keep,
            Some(0x80),
        ),
        (
            "a writable word is loaded",
            false,
            absolute.clone(),
            |program| program.image_mut().sections[1].read_only = false,
            None,
        ),
        (
            "a word past its section is loaded",
            false,
            absolute,
            |program| program.image_mut().sections[1].size = 7,
            None,
        ),
        (
            "the table the returned address is in is writable",
            true,
            constant(0x1000),
            |program| program.image_mut().sections[1].read_only = false,
            None,
        ),
        (
            "the factory's size is exact",
            false,
            constant(0x80),
            keep,
            Some(0x80),
        ),
        (
            "the factory's size is estimated",
            false,
            constant(0x80),
            |program| factory(program).size_estimated = true,
            None,
        ),
        (
            "the factory has no size",
            false,
            constant(0x80),
            |program| factory(program).size = None,
            None,
        ),
        (
            "the factory is empty",
            false,
            constant(0x80),
            |program| factory(program).size = Some(0),
            None,
        ),
        (
            "the factory is past the analyzed size",
            false,
            constant(0x80),
            |program| factory(program).size = Some(MAX_ANALYZED_FUNCTION_SIZE + 1),
            None,
        ),
    ];
    for (name, table, code, tweak, expected) in rows {
        let (mut program, mut caller) = pointer_factory(Isa::X86_64, table, code);
        tweak(&mut program);
        assert_eq!(returned_by(&program, 0x40), expected, "{name}");
        // The caller calls the returned address, or through the word there.
        resolve(&mut caller, &[], &program);
        let resolved = caller.iter().flat_map(|block| &block.stmts).any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Call(Call {
                    target: Some(0x80),
                    through: None,
                    ..
                })
            )
        });
        assert_eq!(resolved, expected.is_some(), "{name}");
    }
    let (program, _) = pointer_factory(Isa::X86_64, false, constant(0x80));
    assert_eq!(returned_by(&program, 0x1234), None, "no function");
}

#[test]
fn constant_return_cfg_checks_every_exit_and_return() {
    use vlk_ir::ir::Cond;
    let (program, _) = pointer_factory(Isa::X86_64, false, constant_factory(Isa::X86_64, 0x80));
    let assign = Stmt::assign(
        RegRef {
            index: 0,
            width: 64,
        },
        Expr::number(0x80),
    );
    let ret = Stmt::ret(Expr::reg(0, 64));
    let branch = Stmt::brif(Cond::Ne, Expr::reg(7, 64), Expr::number(0), 0x48);
    let valid = vec![
        Block {
            start: 0x40,
            stmts: vec![assign.clone(), branch],
        },
        Block {
            start: 0x44,
            stmts: vec![ret.clone()],
        },
        Block {
            start: 0x48,
            stmts: vec![ret.clone()],
        },
    ];
    assert_eq!(returned_from(&program, 0x40, 0x50, 0, &valid), Some(0x80));
    for last in [
        Stmt::branch(0x40),
        Stmt::branch(0x46),
        Stmt::branch(0x80),
        Stmt::jump(Expr::reg(7, 64)),
        Stmt::brif(Cond::Ne, Expr::reg(7, 64), Expr::number(0), 0x46),
        Stmt::branch_on_flags(Cond::Ne, 0x46),
        Stmt {
            at: None,
            kind: StmtKind::Switch {
                width: 64,
                index: Expr::reg(7, 64),
                cases: vec![(0, 0x44)],
                default: None,
                open: false,
            },
        },
        Stmt {
            at: None,
            kind: StmtKind::Switch {
                width: 64,
                index: Expr::reg(7, 64),
                cases: vec![(0, 0x46)],
                default: Some(0x48),
                open: false,
            },
        },
        Stmt {
            at: None,
            kind: StmtKind::Switch {
                width: 64,
                index: Expr::reg(7, 64),
                cases: vec![(0, 0x44)],
                default: Some(0x46),
                open: false,
            },
        },
    ] {
        let mut blocks = valid.clone();
        blocks[0].stmts[1] = last;
        assert_eq!(
            returned_from(&program, 0x40, 0x50, 0, &blocks),
            None,
            "{blocks:?}"
        );
    }
    let mut trap = valid.clone();
    trap[2].stmts = vec![Stmt::trap()];
    assert_eq!(returned_from(&program, 0x40, 0x50, 0, &trap), Some(0x80));
    let mut conflict = valid.clone();
    conflict[2].stmts.insert(
        0,
        Stmt::assign(
            RegRef {
                index: 0,
                width: 64,
            },
            Expr::number(0x1000),
        ),
    );
    assert_eq!(returned_from(&program, 0x40, 0x50, 0, &conflict), None);
    let mut unreached = valid;
    unreached.push(Block {
        start: 0x4c,
        stmts: vec![ret.clone()],
    });
    assert_eq!(returned_from(&program, 0x40, 0x50, 0, &unreached), None);
    for stmts in [
        vec![assign],
        vec![Stmt::trap()],
        vec![],
        vec![ret.clone(), ret],
    ] {
        assert_eq!(
            returned_from(&program, 0x40, 0x50, 0, &[Block { start: 0x40, stmts }]),
            None
        );
    }
}

#[test]
fn constant_return_outputs_use_provenance_and_simultaneous_sources() {
    let (program, _) = pointer_factory(Isa::X86_64, false, constant_factory(Isa::X86_64, 0x80));
    let tracker = Tracker {
        program: &program,
        sp: 4,
        loads: Default::default(),
        constructors: false,
        returns: Some(Default::default()),
    };
    let changed = Some([0, 2].into_iter().collect());
    let mut call = Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x40),
            args: Some(vec![Expr::reg(7, 64)]),
            floats_named: true,
            outputs: vec![
                CallOutput {
                    register: 2,
                    dest: RegRef {
                        index: VARIABLE_BASE,
                        width: 64,
                    },
                },
                CallOutput {
                    register: 0,
                    dest: RegRef {
                        index: 3,
                        width: 64,
                    },
                },
                CallOutput {
                    register: 3,
                    dest: RegRef {
                        index: 0,
                        width: 64,
                    },
                },
            ],
            clobbers: changed,
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
        }),
    };
    for _ in 0..2 {
        let mut state = State::entry();
        state.regs.insert(3, Value::Const(0x1234, None));
        tracker.step(&mut state, &call, (0, 0));
        assert_eq!(state.reg(3), Value::Const(0x80, None));
        assert_eq!(state.reg(0), Value::Const(0x1234, None));
        assert_eq!(
            state.reg(VARIABLE_BASE),
            Value::Sym(Base::Def(0, 0, u32::MAX - 2), 0)
        );
        let StmtKind::Call(Call { outputs, .. }) = &mut call.kind else {
            unreachable!()
        };
        outputs.reverse();
    }
    let output = call
        .call_outputs_mut()
        .iter_mut()
        .find(|output| output.register == 0)
        .unwrap();
    output.dest.index = VARIABLE_BASE + 1;
    output.dest.width = 32;
    let mut state = State::entry();
    tracker.step(&mut state, &call, (0, 0));
    assert_eq!(state.reg(VARIABLE_BASE + 1), Value::Unknown);
    let StmtKind::Call(Call {
        outputs, clobbers, ..
    }) = &mut call.kind
    else {
        unreachable!()
    };
    outputs
        .iter_mut()
        .find(|output| output.register == 0)
        .unwrap()
        .dest
        .width = 64;
    *clobbers = Some([2].into_iter().collect());
    state.regs.insert(0, Value::Const(0x3456, None));
    tracker.step(&mut state, &call, (0, 1));
    assert_eq!(state.reg(VARIABLE_BASE + 1), Value::Const(0x3456, None));
    let StmtKind::Call(Call {
        convention,
        clobbers,
        ..
    }) = &mut call.kind
    else {
        unreachable!()
    };
    *convention = Convention::Win64;
    *clobbers = changed;
    tracker.step(&mut state, &call, (0, 2));
    assert_eq!(
        state.reg(VARIABLE_BASE + 1),
        Value::Sym(Base::Def(0, 2, u32::MAX), 0)
    );
}

#[test]
fn returned_pointer_facts_do_not_cross_register_clobbers() {
    let (program, _) = pointer_factory(Isa::X86_64, true, constant_factory(Isa::X86_64, 0x1000));
    let tracker = Tracker {
        program: &program,
        sp: 4,
        loads: Default::default(),
        constructors: false,
        returns: Some(Default::default()),
    };
    let factory = crate::lift::call(
        vlk_types::types::CallKind::Invoke,
        &program,
        &|_| Default::default(),
        Some(0x40),
        0,
    );
    let mut state = State::entry();
    tracker.step(&mut state, &factory, (0, 0));
    let load = |register| Expr::Load {
        addr: Box::new(Expr::reg(register, 64)),
        width: 8,
        signed: false,
    };
    assert!(matches!(
        decide(&tracker, &state, &load(0), (0, 1), None),
        Some(Decision::Direct(0x80, _))
    ));
    let mut assigned = state.clone();
    tracker.step(
        &mut assigned,
        &Stmt::assign(
            RegRef {
                index: 0,
                width: 64,
            },
            Expr::reg(7, 64),
        ),
        (0, 1),
    );
    assert!(decide(&tracker, &assigned, &load(0), (0, 2), None).is_none());
    tracker.step(
        &mut state,
        &Stmt::assign(
            RegRef {
                index: 3,
                width: 64,
            },
            Expr::reg(0, 64),
        ),
        (0, 1),
    );
    let unknown = crate::lift::call(
        vlk_types::types::CallKind::Invoke,
        &program,
        &|_| Default::default(),
        None,
        0,
    );
    tracker.step(&mut state, &unknown, (0, 2));
    assert!(decide(&tracker, &state, &load(0), (0, 3), None).is_none());
    assert!(matches!(
        decide(&tracker, &state, &load(3), (0, 3), None),
        Some(Decision::Direct(0x80, _))
    ));
}

#[test]
fn returned_pointer_facts_require_a_closed_caller_cfg() {
    use vlk_ir::ir::Cond;
    let (program, _) = pointer_factory(Isa::X86_64, false, constant_factory(Isa::X86_64, 0x80));
    let factory = crate::lift::call(
        vlk_types::types::CallKind::Invoke,
        &program,
        &|_| Default::default(),
        Some(0x40),
        0,
    );
    let indirect = crate::lift::call_through(
        vlk_types::types::CallKind::Invoke,
        program.image(),
        Expr::reg(0, 64),
    );
    let ret = Stmt::ret(Expr::reg(0, 64));
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![Stmt::brif(Cond::Ne, Expr::reg(7, 64), Expr::number(0), 16)],
        },
        Block {
            start: 8,
            stmts: vec![factory.clone(), Stmt::branch(24)],
        },
        Block {
            start: 16,
            stmts: vec![
                Stmt::assign(
                    RegRef {
                        index: 0,
                        width: 64,
                    },
                    Expr::number(0x1234),
                ),
                Stmt::jump(Expr::reg(6, 64)),
            ],
        },
        Block {
            start: 24,
            stmts: vec![indirect.clone(), ret.clone()],
        },
    ];
    for exit in [
        Stmt::jump(Expr::reg(6, 64)),
        Stmt::branch(0x80),
        Stmt::brif(Cond::Ne, Expr::reg(7, 64), Expr::number(0), 0x80),
        Stmt {
            at: None,
            kind: StmtKind::Switch {
                width: 64,
                index: Expr::reg(7, 64),
                cases: vec![(0, 24)],
                default: None,
                open: false,
            },
        },
    ] {
        let mut caller = blocks.clone();
        caller[2].stmts[1] = exit;
        assert!(!closed_normal_flow(&caller, Edges::Any));
        resolve(&mut caller, &[], &program);
        assert!(matches!(
            &caller[3].stmts[0].kind,
            StmtKind::Call(Call {
                target: None,
                through: Some(_),
                ..
            })
        ));
    }
    let mut known_join = blocks;
    known_join[2].stmts[1] = Stmt::branch(24);
    assert!(closed_normal_flow(&known_join, Edges::Any));
    resolve(&mut known_join, &[], &program);
    assert!(matches!(
        &known_join[3].stmts[0].kind,
        StmtKind::Call(Call {
            target: None,
            through: Some(_),
            ..
        })
    ));

    let mut looped = vec![
        Block {
            start: 0,
            stmts: vec![factory, Stmt::branch(8)],
        },
        Block {
            start: 8,
            stmts: vec![Stmt::brif(Cond::Ne, Expr::reg(7, 64), Expr::number(0), 8)],
        },
        Block {
            start: 16,
            stmts: vec![indirect, ret],
        },
    ];
    assert!(closed_normal_flow(&looped, Edges::Any));
    resolve(&mut looped, &[], &program);
    assert!(matches!(
        &looped[2].stmts[0].kind,
        StmtKind::Call(Call {
            target: Some(0x80),
            ..
        })
    ));
    let mut missing_return = looped.clone();
    missing_return[2].stmts.pop();
    assert!(!closed_normal_flow(&missing_return, Edges::Any));
    let mut early_terminator = looped;
    early_terminator[1].stmts.push(Stmt::assign(
        RegRef {
            index: 0,
            width: 64,
        },
        Expr::number(0x80),
    ));
    assert!(!closed_normal_flow(&early_terminator, Edges::Any));
}

#[test]
fn a_way_that_ends_in_no_return_is_not_closed() {
    let mut blocks = vec![Block {
        start: 16,
        stmts: Vec::new(),
    }];
    assert!(!closed_normal_flow(&blocks, Edges::Any));
    blocks[0].stmts.push(Stmt::branch(32));
    assert!(!closed_normal_flow(&blocks, Edges::Any));
    blocks.push(Block {
        start: 32,
        stmts: vec![Stmt::ret(Expr::number(0))],
    });
    assert!(closed_normal_flow(&blocks, Edges::Any));
    let back = Stmt::brif(vlk_ir::ir::Cond::Eq, Expr::number(0), Expr::number(0), 16);
    blocks[1].stmts = vec![back];
    assert!(!closed_normal_flow(&blocks, Edges::Any));
}

#[test]
fn returned_pointer_facts_do_not_flow_through_exception_edges() {
    let (program, _) = pointer_factory(Isa::X86_64, false, constant_factory(Isa::X86_64, 0x80));
    let ret = Stmt::ret(Expr::reg(0, 64));
    let mut blocks = vec![
        Block {
            start: 0,
            stmts: vec![
                crate::lift::call(
                    vlk_types::types::CallKind::Invoke,
                    &program,
                    &|_| Default::default(),
                    Some(0x40),
                    0,
                ),
                Stmt::branch(16),
            ],
        },
        Block {
            start: 8,
            stmts: vec![
                crate::lift::call_through(
                    vlk_types::types::CallKind::Invoke,
                    program.image(),
                    Expr::reg(0, 64),
                ),
                ret.clone(),
            ],
        },
        Block {
            start: 16,
            stmts: vec![ret],
        },
    ];
    let pads = vec![(8, vec![(0, 4)])];
    assert!(closed_normal_flow(&blocks, Edges::Any));
    resolve(&mut blocks, &pads, &program);
    assert!(matches!(
        &blocks[1].stmts[0].kind,
        StmtKind::Call(Call {
            target: None,
            through: Some(_),
            ..
        })
    ));
    blocks[1].stmts[0] = crate::lift::call_through(
        vlk_types::types::CallKind::Invoke,
        program.image(),
        Expr::number(0x80),
    );
    resolve(&mut blocks, &pads, &program);
    assert!(matches!(
        &blocks[1].stmts[0].kind,
        StmtKind::Call(Call {
            target: Some(0x80),
            ..
        })
    ));
}

#[test]
fn indirect_tracking_uses_output_provenance_and_preserved_snapshots() {
    let program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, Vec::new()));
    let tracker = Tracker {
        program: &program,
        sp: 4,
        loads: Default::default(),
        constructors: false,
        returns: None,
    };
    let changed = Some([2].into_iter().collect());
    let mut call = Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(Vec::new()),
            floats_named: true,
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::SysV,
                vlk_base::target::Isa::X86_64,
                changed,
            ),
            clobbers: changed,
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
        }),
    };
    call.call_outputs_mut()[0].dest.index = VARIABLE_BASE;
    let mut state = State::entry();
    state.regs.insert(0, Value::Const(0x1111, None));
    state.regs.insert(2, Value::Const(0x2222, None));
    tracker.step(&mut state, &call, (0, 3));
    assert_eq!(state.reg(0), Value::Const(0x1111, None));
    assert_eq!(state.reg(2), Value::Const(0x2222, None));
    assert_eq!(
        state.reg(VARIABLE_BASE),
        Value::Sym(Base::Def(0, 3, u32::MAX - 2), 0)
    );

    let StmtKind::Call(Call { outputs, .. }) = &mut call.kind else {
        unreachable!()
    };
    *outputs = vec![
        CallOutput {
            register: 2,
            dest: RegRef {
                index: 0,
                width: 64,
            },
        },
        CallOutput {
            register: 0,
            dest: RegRef {
                index: VARIABLE_BASE,
                width: 64,
            },
        },
    ];
    let mut state = State::entry();
    state.regs.insert(0, Value::Const(0x1111, None));
    tracker.step(&mut state, &call, (0, 3));
    assert_eq!(state.reg(0), Value::Sym(Base::Def(0, 3, u32::MAX - 2), 0));
    assert_eq!(state.reg(VARIABLE_BASE), Value::Const(0x1111, None));
}
#[test]
fn code_after_a_resolved_call_that_does_not_return_is_dropped() {
    let (program, mut blocks) = pointer_factory_to(
        Isa::X86_64,
        false,
        constant_factory(Isa::X86_64, 0x80),
        Some(vec![0xeb, 0xfe]),
    );
    resolve(&mut blocks, &[], &program);
    let block = blocks
        .iter()
        .find(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    &stmt.kind,
                    StmtKind::Call(Call {
                        target: Some(0x80),
                        ..
                    })
                )
            })
        })
        .expect("the resolved call");
    assert!(matches!(
        block.stmts.last(),
        Some(Stmt {
            kind: StmtKind::Trap(_),
            ..
        })
    ));
    let [.., call, _] = block.stmts.as_slice() else {
        panic!("a call and a trap");
    };
    assert!(matches!(
        &call.kind,
        StmtKind::Call(Call {
            target: Some(0x80),
            ..
        })
    ));
    let (program, mut blocks) =
        pointer_factory(Isa::X86_64, false, constant_factory(Isa::X86_64, 0x80));
    resolve(&mut blocks, &[], &program);
    assert!(
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Ret { .. }))
    );
    assert!(
        !blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| matches!(&stmt.kind, StmtKind::Trap(_)))
    );
}

#[test]
fn every_call_block_of_a_protected_range_flows_into_its_landing_pad() {
    // The range covers two blocks that both call. The first unwinds with the entry
    // value of rbx and the second with 0x80, so the pad's call through rbx stays open.
    let (program, _) = pointer_factory(Isa::X86_64, false, constant_factory(Isa::X86_64, 0x80));
    let call = || {
        crate::lift::call(
            vlk_types::types::CallKind::Invoke,
            &program,
            &|_| Default::default(),
            Some(0x40),
            0,
        )
    };
    let ret = Stmt::ret(Expr::reg(0, 64));
    let mut blocks = vec![
        Block {
            start: 0,
            stmts: vec![call(), Stmt::branch(8)],
        },
        Block {
            start: 8,
            stmts: vec![
                Stmt::assign(
                    RegRef {
                        index: 3,
                        width: 64,
                    },
                    Expr::number(0x80),
                ),
                call(),
                Stmt::branch(24),
            ],
        },
        Block {
            start: 16,
            stmts: vec![
                crate::lift::call_through(
                    vlk_types::types::CallKind::Invoke,
                    program.image(),
                    Expr::reg(3, 64),
                ),
                ret.clone(),
            ],
        },
        Block {
            start: 24,
            stmts: vec![ret],
        },
    ];
    let pads = vec![(16, vec![(0, 16)])];
    resolve(&mut blocks, &pads, &program);
    assert!(
        matches!(
            &blocks[2].stmts[0].kind,
            StmtKind::Call(Call {
                target: None,
                through: Some(_),
                ..
            })
        ),
        "{:?}",
        blocks[2].stmts[0]
    );
}

#[test]
fn table_slots_are_pointer_sized_words_on_32_bit_targets() {
    // Two functions, then a C++ table (offset to top, type information, two slots)
    // and a trait-object table (drop, size, alignment, one method), in 4-byte words.
    let mut code = vec![0xc3; 0x40];
    for word in [0u32, 0, 0x10, 0x20, 0x10, 8, 4, 0x20] {
        code.extend_from_slice(&word.to_le_bytes());
    }
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::I386, 0, code));
    program.image_mut().sections[0].size = 0x40;
    program.image_mut().sections.push(Section {
        name: ".rodata".to_owned(),
        vaddr: 0x1000,
        size: 0x20,
        file_offset: Some(0x40),
        file_size: 0x20,
        executable: false,
        loaded: true,
        read_only: true,
    });
    for addr in [0x10, 0x20] {
        program.image_mut().functions.insert(
            addr,
            Function {
                addr,
                size: Some(1),
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            },
        );
    }
    program
        .image_mut()
        .data_symbols
        .insert(0x1000, "_ZTV5Shape".into());
    assert!(vtables(&program).contains(&0x1008));
    assert_eq!(*slot_functions(&program, 1), [0x20]);
    let virtual_slot = via(&program, Some((0x1008, 4)), false);
    assert_eq!((virtual_slot.table, virtual_slot.slot), (Table::Vtable, 1));
    let method = via(&program, Some((0x1010, 12)), false);
    assert_eq!((method.table, method.slot), (Table::TraitObject, 0));
    // In an image with Go code, only Go code calls through a function
    // value; C linked in calls through a plain pointer.
    program.image_mut().go = true;
    assert_eq!(
        via(&program, Some((0x1010, 0)), true).table,
        Table::FuncValue
    );
    assert_eq!(
        via(&program, Some((0x1010, 0)), false).table,
        Table::Pointer
    );
}

#[test]
fn virtual_call_candidates_follow_the_functions_added_and_removed() {
    // The caller loads the table of its argument and calls the first slot. Two
    // tables follow the code (offset to top, type information, one slot), which
    // no symbol names: a table is one only where its slot holds a function.
    let mut code = vec![0xc3; 0x40];
    code[..6].copy_from_slice(&[0x48, 0x8b, 0x07, 0xff, 0x10, 0xc3]);
    for word in [0u64, 0, 0x20, 0, 0, 0x30] {
        code.extend_from_slice(&word.to_le_bytes());
    }
    let mut program = vlk_program::program::Program::new(Image::from_code(Isa::X86_64, 0, code));
    program.image_mut().sections[0].size = 0x40;
    program.image_mut().sections.push(Section {
        name: ".rodata".to_owned(),
        vaddr: 0x1000,
        size: 0x30,
        file_offset: Some(0x40),
        file_size: 0x30,
        executable: false,
        loaded: true,
        read_only: true,
    });
    let function = |addr, size| Function {
        addr,
        size: Some(size),
        size_estimated: false,
        name: None,
        aliases: Vec::new(),
        library: None,
        sources: Vec::new(),
    };
    program.image_mut().functions.insert(0, function(0, 6));
    program
        .image_mut()
        .functions
        .insert(0x20, function(0x20, 1));
    let candidates = |program: &vlk_program::program::Program| {
        // A change of the image drops the facts.
        program
            .facts()
            .addressed
            .set([0x1010, 0x1028].into_iter().collect())
            .expect("nothing has asked yet");
        let blocks = crate::analysis::lifts::lift_shared(program, 0, 6, &|_| Default::default())
            .expect("the caller lifts");
        let mut blocks = std::sync::Arc::unwrap_or_clone(blocks);
        resolve(&mut blocks, &[], program);
        blocks
            .into_iter()
            .flat_map(|block| block.stmts)
            .find_map(|stmt| match stmt.kind {
                StmtKind::Call(Call { via: Some(via), .. }) => Some(via.candidates),
                _ => None,
            })
            .expect("a virtual call")
    };
    assert_eq!(candidates(&program), [0x20]);
    program
        .image_mut()
        .functions
        .insert(0x30, function(0x30, 1));
    assert_eq!(candidates(&program), [0x20, 0x30]);
    program.image_mut().functions.remove(&0x30);
    assert_eq!(candidates(&program), [0x20]);
}

#[test]
fn the_register_that_held_the_target_of_a_call_is_no_argument_of_it() {
    use vlk_types::types::CallKind;
    let assign = |index, value| Stmt::assign(RegRef { index, width: 64 }, value);
    let load = |base, offset| Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(base, 64),
            Expr::number(offset),
        )),
        width: 8,
        signed: false,
    };
    let kept = |code: Vec<Stmt>, through| {
        let position = code.len();
        let mut stmts = code;
        stmts.push(Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                target: Some(0x9000),
                ..Call::new(CallKind::Tail, Convention::Aapcs64)
            }),
        });
        stmts.push(Stmt::ret(Expr::reg(0, 64)));
        remove_call_target_assignments(&mut stmts, position, &Expr::reg(through, 64));
        stmts.truncate(stmts.len() - 2);
        stmts
    };
    let left = |code: Vec<Stmt>, through| kept(code, through).len();
    // adrp x1, page; ldr x1, [x1, #8]; br x1
    let same = vec![assign(1, Expr::number(0x2000)), assign(1, load(1, 8))];
    assert_eq!(left(same, 1), 0);
    // The descriptor the target is loaded from may be an argument:
    // adrp x0, page; ldr x8, [x0, #8]; blr x8
    let descriptor = vec![assign(0, Expr::number(0x2000)), assign(8, load(0, 8))];
    assert_eq!(left(descriptor, 8), 1);
    // The object of a method that another module defines stays:
    // ldr x0, [sp]; ldr x9, [x0]; ldr x9, [x9, #8]; br x9
    let method = vec![
        assign(0, load(31, 0)),
        assign(9, load(0, 0)),
        assign(9, load(9, 8)),
    ];
    assert_eq!(left(method, 9), 1);
    // What a register held goes with the target, what the function restores in it stays:
    // adrp x19, page; ldr x8, [x19, #8]; ldr x19, [sp]; br x8
    let restored = vec![
        assign(19, Expr::number(0x2000)),
        assign(8, load(19, 8)),
        assign(19, load(31, 0)),
    ];
    assert_eq!(kept(restored, 8), [assign(19, load(31, 0))]);
}
