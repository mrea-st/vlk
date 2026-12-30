use vlk_arch::arch::RegisterIndex;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::{CType, Param, StackParam};

fn drop_register_saves(ir: &mut FunctionIr) {
    let saves = crate::passes::register_saves::register_saves(ir)
        .expect("a function that saves its registers");
    for (block, position) in saves.stores.iter().rev() {
        ir.code.blocks[*block].stmts.remove(*position);
    }
    if saves.guard {
        ir.code.blocks[0].stmts.pop();
    }
}

#[test]
fn an_o32_function_that_saves_its_last_registers_takes_further_arguments() {
    use vlk_arch::arch::mips32::SP;
    use vlk_ir::ir::{Block, RegRef};
    use vlk_types::types::Convention;
    let slot = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(offset));
    let assign =
        |register: RegisterIndex, value: Expr| Stmt::assign(RegRef::new(register, 64), value);
    let save = |register: RegisterIndex, offset: u64| {
        Stmt::store(slot(offset), Expr::reg(register, 32), 4)
    };
    let take = |offset: u64| Stmt::ret(slot(offset));
    let open = assign(
        SP,
        Expr::bin(BinOp::Sub, Expr::reg(SP, 64), Expr::number(0x28)),
    );
    let from = |stmts: Vec<Stmt>| {
        super::further_arguments(
            Isa::Mips32,
            false,
            None,
            Convention::O32,
            &[Block {
                start: 0x1000,
                stmts,
            }],
            &[],
        )
        .from
    };
    // a1..a3 go to their places above a frame of 0x28 bytes, and the
    // address of the first is taken: f(a0, ...).
    let saves = vec![
        open.clone(),
        save(3, 0x2c),
        save(4, 0x30),
        save(5, 0x34),
        take(0x2c),
    ];
    assert_eq!(from(saves), 1);
    // The address taken in a later block, where only some paths need the
    // list; not past a move of the stack pointer.
    let later = |second: Vec<Stmt>| {
        super::further_arguments(
            Isa::Mips32,
            false,
            None,
            Convention::O32,
            &[
                Block {
                    start: 0x1000,
                    stmts: vec![open.clone(), save(3, 0x2c), save(4, 0x30), save(5, 0x34)],
                },
                Block {
                    start: 0x1010,
                    stmts: second,
                },
            ],
            &[],
        )
        .from
    };
    assert_eq!(later(vec![take(0x2c)]), 1);
    let close = assign(
        SP,
        Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(0x28)),
    );
    assert_eq!(later(vec![close, take(0x2c)]), 0);
    assert_eq!(
        from(vec![open.clone(), save(4, 0x30), save(5, 0x34), take(0x30)]),
        2
    );
    // No address taken: the saves are those of unoptimized code.
    assert_eq!(
        from(vec![
            open.clone(),
            save(3, 0x2c),
            save(4, 0x30),
            save(5, 0x34)
        ]),
        0
    );
    assert_eq!(
        from(vec![open.clone(), save(3, 0x2c), save(4, 0x30), take(0x2c)]),
        0
    );
    // A register written before it is stored holds no argument.
    assert_eq!(
        from(vec![
            open,
            assign(5, Expr::number(0)),
            save(3, 0x2c),
            save(4, 0x30),
            save(5, 0x34),
            take(0x2c),
        ]),
        0
    );
}

#[test]
fn mips_words_follow_the_conversions_of_the_format() {
    use vlk_types::types::Convention;
    let o32 = |format: &str, named: usize| {
        super::argument_words(Convention::O32, format, named).expect("known conversions")
    };
    assert_eq!(o32("plain", 1), (1, vec![]));
    assert_eq!(o32("%d and %s", 1), (3, vec![]));
    assert_eq!(o32("100%% %c", 1), (2, vec![]));
    // A 64-bit value starts at an even word: word 1 is skipped.
    assert_eq!(o32("%lld", 1), (4, vec![1]));
    assert_eq!(o32("%jd then %d", 1), (5, vec![1]));
    assert_eq!(o32("%d %llu", 1), (4, vec![]));
    // A long, a size and a difference of pointers are one word.
    assert_eq!(o32("%lu and %lx", 1), (3, vec![]));
    assert_eq!(o32("%zu %td", 1), (3, vec![]));
    // A long double is a double, which takes two.
    assert_eq!(o32("%zu %Lf", 1), (4, vec![]));
    assert_eq!(o32("%f %d", 2), (5, vec![]));
    assert_eq!(o32("%d %f %d", 2), (7, vec![3]));
    assert_eq!(super::argument_words(Convention::O32, "%y", 1), None);
    // On n64 each takes a doubleword but a long double, which takes an
    // aligned pair of them.
    assert_eq!(
        super::argument_words(Convention::N64, "%lld %f %jd %d", 1),
        Some((5, vec![]))
    );
    assert_eq!(
        super::argument_words(Convention::N64, "%Lf %d", 2),
        Some((5, vec![]))
    );
    assert_eq!(
        super::argument_words(Convention::N64, "%Lf %d", 1),
        Some((5, vec![1]))
    );
}

fn saves_from_register(from: RegisterIndex) -> FunctionIr {
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let store = |register: RegisterIndex, offset: i64| {
        Stmt::store(
            Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64)),
            Expr::reg(register, 64),
            8,
        )
    };
    let mut stmts: Vec<Stmt> = (from..8)
        .map(|register| store(register, -0x40 + 8 * i64::from(register)))
        .collect();
    for (position, register) in (32..48).step_by(2).enumerate() {
        stmts.push(store(register, -0xc0 + 16 * position as i64));
        stmts.push(store(register + 1, -0xb8 + 16 * position as i64));
    }
    stmts.push(Stmt::ret(Expr::reg(0, 64)));
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.declaration.params = (0..8)
        .map(|index| Param::new(index, format!("a{index}"), CType::I64))
        .collect();
    ir
}

#[test]
fn the_saved_registers_past_the_named_ones_are_the_further_arguments() {
    let mut ir = saves_from_register(1);
    super::mark_variadic(&mut ir);
    assert!(ir.declaration.variadic);
    assert_eq!(ir.declaration.params.len(), 1);
    drop_register_saves(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 1);
    // A named register kept elsewhere is no part of the area.
    let mut ir = saves_from_register(2);
    let mut kept = ir.code.blocks[0].stmts[0].clone();
    let StmtKind::Store { addr, value, .. } = &mut kept.kind else {
        unreachable!()
    };
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    *addr = Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(-0xd0i64 as u64));
    *value = Expr::reg(1, 64);
    ir.code.blocks[0].stmts.insert(0, kept);
    super::mark_variadic(&mut ir);
    assert!(ir.declaration.variadic);
    assert_eq!(ir.declaration.params.len(), 2);
    drop_register_saves(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 2);
    // Saving every argument register is an unoptimized function's spill
    // of its parameters.
    let mut ir = saves_from_register(0);
    super::mark_variadic(&mut ir);
    assert!(!ir.declaration.variadic);
    assert_eq!(ir.declaration.params.len(), 8);
}

/// A float register that is saved holds no named argument, whatever else reads it, and those
/// before the first one saved do. A parameter on the stack keeps its place among those left.
#[test]
fn a_float_register_that_is_not_saved_holds_a_named_argument() {
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let place = |at: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(at as u64));
    let mut ir = saves_from_register(1);
    let stmts = &mut ir.code.blocks[0].stmts;
    // The first save is that of the first float register, whose value goes elsewhere.
    stmts.drain(7..9);
    let end = stmts.len() - 1;
    let list = Stmt::store(place(-0xe0), place(-0x40), 8);
    let read = Stmt::assign(RegRef::new(64, 64), Expr::reg(34, 64));
    stmts.splice(end..end, [list, read]);
    for register in [32, 34] {
        let name = format!("a{}", ir.declaration.params.len());
        let param = Param::new(register, name, CType::Named("double".into()));
        ir.declaration.params.push(param);
    }
    for (offset, position) in [(0, 0), (8, 11)] {
        ir.declaration.stack_params.push(StackParam {
            offset,
            size: 8,
            name: format!("a{position}"),
            ty: CType::U64,
            position,
        });
    }
    super::mark_variadic(&mut ir);
    assert!(ir.declaration.variadic);
    let registers: Vec<RegisterIndex> = (ir.declaration.params.iter())
        .map(|param| param.index)
        .collect();
    assert_eq!(registers, [0, 32]);
    let stacked = ir.declaration.stack_params.iter();
    let stacked: Vec<_> = (stacked.map(|param| (param.name.as_str(), param.position))).collect();
    assert_eq!(stacked, [("a0", 0), ("a3", 3)]);
}

#[test]
fn a_call_that_reads_only_the_named_argument_keeps_the_saves_variadic() {
    let program = vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(
        Isa::AArch64,
        0,
        Vec::new(),
    ));
    let mut ir = saves_from_register(1);
    let mut call = crate::lift::call(
        vlk_types::types::CallKind::Invoke,
        &program,
        &|_| Default::default(),
        Some(0x1000),
        0,
    );
    let Some(Call {
        args, floats_named, ..
    }) = call.call_mut()
    else {
        unreachable!()
    };
    *args = Some(vec![Expr::reg(0, 64)]);
    *floats_named = true;
    let position = ir.code.blocks[0].stmts.len() - 1;
    ir.code.blocks[0].stmts.insert(position, call);
    super::mark_variadic(&mut ir);
    assert!(ir.declaration.variadic);
    assert_eq!(ir.declaration.params.len(), 1);
}

/// A register that held a further argument is used for another value once that is saved.
#[test]
fn a_further_register_may_hold_another_value_later() {
    let read_of = |stmts: Vec<Stmt>| {
        let mut ir = saves_from_register(1);
        let end = ir.code.blocks[0].stmts.len() - 1;
        ir.code.blocks[0].stmts.splice(end..end, stmts);
        let stores: Vec<(usize, usize)> = (0..end).map(|position| (0, position)).collect();
        crate::passes::register_saves::read_elsewhere(&ir, &stores, &[1, 2, 3])
    };
    let register = |index| RegRef::new(index, 64);
    let copy = Stmt::assign(register(9), Expr::reg(3, 64));
    let written = Stmt::assign(register(3), Expr::number(1));
    assert!(read_of(vec![copy.clone()]));
    assert!(read_of(vec![copy.clone(), written.clone()]));
    assert!(!read_of(vec![written, copy]));
}

/// The entry of a 32-bit `PowerPC` `f(int named, ...)`: r3 to r10 as words
/// from `area`, f1 to f8 as doubles 32 bytes on, and `va_start` keeping the
/// address of the area; r3 is then read as the named parameter.
fn powerpc_entry(area: i64, mutate: impl FnOnce(&mut Vec<Stmt>)) -> FunctionIr {
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let store = |value: Expr, offset: i64, width: u8| Stmt::store(slot(offset), value, width);
    let convention = vlk_types::types::Convention::PowerPc;
    let mut stmts: Vec<Stmt> = convention
        .arguments()
        .iter()
        .enumerate()
        .map(|(position, register)| store(Expr::reg(*register, 32), area + 4 * position as i64, 4))
        .collect();
    for (position, register) in convention.float_arguments().iter().enumerate() {
        stmts.push(store(
            Expr::reg(*register, 64),
            area + 32 + 8 * position as i64,
            8,
        ));
    }
    stmts.push(store(slot(area), -4, 4));
    stmts.push(Stmt::ret(Expr::reg(0, 64)));
    mutate(&mut stmts);
    let mut ir = FunctionIr::single_block(Isa::PowerPc, stmts);
    ir.declaration.params = (0..8)
        .map(|index| Param::new(index, format!("a{index}"), CType::I32))
        .chain((37..45).map(|index| {
            Param::new(
                index,
                format!("f{index}"),
                CType::Named("double".to_owned()),
            )
        }))
        .collect();
    ir
}

#[test]
fn a_powerpc_register_save_area_holds_the_further_arguments() {
    let mut ir = powerpc_entry(-0x70, |_| {});
    assert_eq!(
        ir.declaration.convention,
        vlk_types::types::Convention::PowerPc
    );
    let saves = crate::passes::register_saves::register_saves(&ir).unwrap();
    assert_eq!(saves.unnamed, (1..8).collect::<Vec<RegisterIndex>>());
    assert_eq!(
        saves.unnamed_floats,
        (37..45).collect::<Vec<RegisterIndex>>()
    );
    super::mark_variadic(&mut ir);
    assert!(ir.declaration.variadic);
    assert_eq!(
        ir.declaration
            .params
            .iter()
            .map(|param| param.index)
            .collect::<Vec<_>>(),
        vec![0]
    );
    drop_register_saves(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 2);

    // The saves in another order, with r3 also kept elsewhere, are the
    // same area.
    let ir = powerpc_entry(-0x70, |stmts| {
        stmts[..16].reverse();
        stmts.insert(16, stmts[15].clone());
        let StmtKind::Store { addr, .. } = &mut stmts[16].kind else {
            unreachable!()
        };
        *addr = Expr::bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(Isa::PowerPc), 64),
            Expr::number(-8i64 as u64),
        );
    });
    let saves = crate::passes::register_saves::register_saves(&ir).unwrap();
    assert_eq!(saves.unnamed, (1..8).collect::<Vec<RegisterIndex>>());
    // Dropping the area keeps the copy stored outside it.
    let mut ir = ir;
    super::mark_variadic(&mut ir);
    drop_register_saves(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts.len(), 3);
}

#[test]
fn a_powerpc_list_counts_the_named_registers_nothing_reads() {
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc);
    let counted = |count: u64| {
        let ir = powerpc_entry(-0x70, |stmts| {
            let Some(Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            }) = stmts.last_mut()
            else {
                unreachable!()
            };
            *value = Expr::number(0);
            stmts.insert(
                0,
                Stmt::store(
                    Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(-12i64 as u64)),
                    Expr::number(count << 8),
                    2,
                ),
            );
        });
        crate::passes::register_saves::register_saves(&ir).map(|saves| saves.unnamed)
    };
    assert_eq!(counted(2), Some((2..8).collect::<Vec<RegisterIndex>>()));
    assert_eq!(counted(0), None);
}

/// A variadic function that never reads its named parameter still names
/// it: what its declaration names is not among the further arguments.
#[test]
fn a_declared_powerpc_parameter_is_named_unread() {
    let mut ir = powerpc_entry(-0x70, |stmts| {
        let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = stmts.last_mut()
        else {
            unreachable!()
        };
        *value = Expr::number(0);
    });
    assert!(crate::passes::register_saves::register_saves(&ir).is_none());
    ir.declaration.variadic = true;
    ir.declaration.params.truncate(1);
    let saves = crate::passes::register_saves::register_saves(&ir).unwrap();
    assert_eq!(saves.unnamed, (1..8).collect::<Vec<RegisterIndex>>());
}

#[test]
fn a_powerpc_save_area_needs_every_save_and_its_address_taken() {
    let reject = |ir: FunctionIr| {
        assert!(crate::passes::register_saves::register_saves(&ir).is_none());
        let mut ir = ir;
        super::mark_variadic(&mut ir);
        assert!(!ir.declaration.variadic);
        assert_eq!(ir.declaration.params.len(), 16);
    };
    // No va_start keeps the address of the area.
    reject(powerpc_entry(-0x70, |stmts| {
        stmts.remove(16);
    }));
    // A missing float save, or a word four bytes off.
    reject(powerpc_entry(-0x70, |stmts| {
        stmts.remove(15);
    }));
    reject(powerpc_entry(-0x70, |stmts| {
        let StmtKind::Store { addr, .. } = &mut stmts[5].kind else {
            unreachable!()
        };
        **addr_offset(addr) = Expr::number((-0x70i64 + 24) as u64);
    }));
    // A register written before it is stored holds no argument.
    reject(powerpc_entry(-0x70, |stmts| {
        stmts.insert(
            0,
            Stmt::assign(vlk_ir::ir::RegRef::new(7, 64), Expr::number(0)),
        );
    }));
    // The last register is read: no argument is left unnamed.
    reject(powerpc_entry(-0x70, |stmts| {
        let ret = stmts.len() - 1;
        stmts[ret] = Stmt::ret(Expr::reg(7, 64));
    }));
    // No register is read: the saves name no parameter, as when an
    // unoptimized function spills all of them.
    reject(powerpc_entry(-0x70, |stmts| {
        let ret = stmts.len() - 1;
        stmts[ret] = Stmt::ret(Expr::number(0));
    }));
}

fn addr_offset(addr: &mut Expr) -> &mut Box<Expr> {
    let Expr::Bin { rhs, .. } = addr else {
        unreachable!()
    };
    rhs
}

/// The entry of an ELF v2 `f(a, b, ...)`: r5 to r10 go to their places in
/// the caller's parameter save area, and the list starts at r5's.
fn elfv2_entry(mutate: impl FnOnce(&mut Vec<Stmt>)) -> FunctionIr {
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc64);
    let slot = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let mut stmts: Vec<Stmt> = (2..8)
        .map(|register| {
            Stmt::store(
                slot(32 + 8 * u64::from(register)),
                Expr::reg(register, 64),
                8,
            )
        })
        .collect();
    stmts.push(Stmt::store(slot(-8i64 as u64), slot(48), 8));
    stmts.push(Stmt::ret(Expr::bin(
        BinOp::Add,
        Expr::reg(0, 64),
        Expr::reg(1, 64),
    )));
    mutate(&mut stmts);
    let mut ir = FunctionIr::single_block(Isa::PowerPc64, stmts);
    ir.declaration.params = (0..8)
        .map(|index| Param::new(index, format!("a{index}"), CType::I64))
        .collect();
    ir
}

#[test]
fn elfv2_saves_go_to_the_parameter_save_area() {
    let ir = elfv2_entry(|_| {});
    assert_eq!(
        ir.declaration.convention,
        vlk_types::types::Convention::Elfv2
    );
    let saves = crate::passes::register_saves::register_saves(&ir).unwrap();
    assert_eq!(saves.unnamed, (2..8).collect::<Vec<RegisterIndex>>());
    assert!(saves.unnamed_floats.is_empty());
    // An aggregate passed in those registers is stored the same way, so
    // only a declaration makes the function variadic.
    let mut marked = ir.clone();
    super::mark_variadic(&mut marked);
    assert!(!marked.declaration.variadic);
    assert_eq!(marked.declaration.params.len(), 8);
    let mut declared = ir;
    declared.declaration.variadic = true;
    drop_register_saves(&mut declared);
    assert_eq!(declared.code.blocks[0].stmts.len(), 2);

    // Without the list taking the first address, or not at their own places.
    assert!(
        crate::passes::register_saves::register_saves(&elfv2_entry(|stmts| {
            stmts.remove(6);
        }))
        .is_none()
    );
    assert!(
        crate::passes::register_saves::register_saves(&elfv2_entry(|stmts| {
            let StmtKind::Store { addr, .. } = &mut stmts[3].kind else {
                unreachable!()
            };
            **addr_offset(addr) = Expr::number(0x60);
        }))
        .is_none()
    );
    let sp = vlk_arch::arch::stack_pointer(Isa::PowerPc64);
    let all = elfv2_entry(|stmts| {
        for register in [0, 1] {
            stmts.insert(
                0,
                Stmt::store(
                    Expr::bin(
                        BinOp::Add,
                        Expr::reg(sp, 64),
                        Expr::number(32 + 8 * u64::from(register)),
                    ),
                    Expr::reg(register, 64),
                    8,
                ),
            );
        }
    });
    // The named registers may be stored to their places too, but the list
    // must not start at the first of them.
    assert_eq!(
        crate::passes::register_saves::register_saves(&all)
            .unwrap()
            .unnamed,
        (2..8).collect::<Vec<RegisterIndex>>()
    );
    let mut from_first = all;
    let StmtKind::Store { value, .. } = &mut from_first.code.blocks[0].stmts[8].kind else {
        unreachable!()
    };
    **addr_offset(value) = Expr::number(32);
    assert!(crate::passes::register_saves::register_saves(&from_first).is_none());
    // A further register read elsewhere is a parameter.
    assert!(
        crate::passes::register_saves::register_saves(&elfv2_entry(|stmts| {
            let ret = stmts.len() - 1;
            stmts[ret] = Stmt::ret(Expr::reg(4, 64));
        }))
        .is_none()
    );
}

/// The entry of `f(a, ...)` under a convention whose list is a pointer into
/// its argument save area: the registers past the first go to their places
/// there, and the list starts at the second's.
fn pointer_entry((isa, format): (Isa, Format), mutate: impl FnOnce(&mut Vec<Stmt>)) -> FunctionIr {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let convention = vlk_types::types::Convention::of(isa, format, false);
    let (area, word) = convention.variadic().unwrap().joined_saves().unwrap();
    let bits = word * 8;
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let arguments = convention.arguments();
    let mut stmts: Vec<Stmt> = (1..arguments.len())
        .map(|position| {
            Stmt::store(
                slot(area + i64::from(word) * position as i64),
                Expr::reg(arguments[position], bits),
                word,
            )
        })
        .collect();
    stmts.push(Stmt::store(
        slot(area - 2 * i64::from(word)),
        slot(area + i64::from(word)),
        word,
    ));
    stmts.push(Stmt::ret(Expr::reg(arguments[0], bits)));
    mutate(&mut stmts);
    let mut ir = FunctionIr::single_block(isa, stmts);
    ir.declaration.convention = convention;
    ir.declaration.params = arguments
        .iter()
        .map(|index| Param::new(*index, format!("a{index}"), CType::I64))
        .collect();
    ir
}

#[test]
fn pointer_lists_start_in_an_area_the_stack_arguments_follow() {
    use vlk_types::types::Convention;
    for (isa, convention, area) in [
        (Isa::X86_64, Convention::Win64, (8, 8)),
        (Isa::AArch64, Convention::WindowsArm64, (-64, 8)),
        (Isa::Mips64, Convention::N64, (-64, 8)),
        (Isa::RiscV64, Convention::Lp64, (-64, 8)),
        (Isa::RiscV32, Convention::Ilp32, (-32, 4)),
        (Isa::Mips32, Convention::O32, (0, 4)),
        (Isa::Arm32, Convention::Aapcs32, (-16, 4)),
    ] {
        let target = match convention {
            Convention::Win64 | Convention::WindowsArm64 => (isa, Format::Pe),
            _ => (isa, Format::Elf),
        };
        let ir = pointer_entry(target, |_| {});
        assert_eq!(ir.declaration.convention, convention);
        assert_eq!(convention.variadic().unwrap().joined_saves(), Some(area));
        let arguments = convention.arguments();
        let saves = crate::passes::register_saves::register_saves(&ir).unwrap();
        assert_eq!(saves.unnamed, arguments[1..], "{isa:?}");
        // An aggregate passed in those registers is stored the same way.
        let mut marked = ir.clone();
        super::mark_variadic(&mut marked);
        assert!(!marked.declaration.variadic);
        let mut declared = ir;
        declared.declaration.variadic = true;
        drop_register_saves(&mut declared);
        assert_eq!(declared.code.blocks[0].stmts.len(), 2);

        let last = arguments.len() - 2;
        // A save missing, one byte off its place, or of the wrong width.
        assert!(
            crate::passes::register_saves::register_saves(&pointer_entry(target, |stmts| {
                stmts.remove(last);
            }))
            .is_none(),
            "{isa:?}"
        );
        assert!(
            crate::passes::register_saves::register_saves(&pointer_entry(target, |stmts| {
                let StmtKind::Store { addr, .. } = &mut stmts[last].kind else {
                    unreachable!()
                };
                let Expr::Const(offset, _) = addr_offset(addr).as_mut() else {
                    unreachable!()
                };
                *offset += 1;
            }))
            .is_none(),
            "{isa:?}"
        );
        assert!(
            crate::passes::register_saves::register_saves(&pointer_entry(target, |stmts| {
                let StmtKind::Store { width, .. } = &mut stmts[0].kind else {
                    unreachable!()
                };
                *width = if *width == 8 { 4 } else { 8 };
            }))
            .is_none(),
            "{isa:?}"
        );
        // The list starts at the named register's place.
        assert!(
            crate::passes::register_saves::register_saves(&pointer_entry(target, |stmts| {
                let StmtKind::Store { value, .. } = &mut stmts[last + 1].kind else {
                    unreachable!()
                };
                let Expr::Const(offset, _) = addr_offset(value).as_mut() else {
                    unreachable!()
                };
                *offset = offset.wrapping_sub(u64::from(area.1));
            }))
            .is_none(),
            "{isa:?}"
        );
        // A register written before its save holds no argument.
        assert!(
            crate::passes::register_saves::register_saves(&pointer_entry(target, |stmts| {
                stmts.insert(
                    0,
                    Stmt::assign(
                        vlk_ir::ir::RegRef::new(arguments[last + 1], 32),
                        Expr::number(0),
                    ),
                );
            }))
            .is_none(),
            "{isa:?}"
        );
        // An unnamed register read elsewhere is a parameter.
        assert!(
            crate::passes::register_saves::register_saves(&pointer_entry(target, |stmts| {
                let ret = stmts.len() - 1;
                stmts[ret] = Stmt::ret(Expr::reg(arguments[1], 64));
            }))
            .is_none(),
            "{isa:?}"
        );
    }
}

#[test]
fn a_powerpc_argument_saved_from_its_copy_is_a_saved_argument() {
    let copy = vlk_ir::ir::VARIABLE_BASE;
    // The copy holds what the save stores, too little of it, or something
    // else by then.
    for (width, read, changed, expected) in [
        (64, 64, false, true),
        (32, 64, false, true),
        (64, 32, false, true),
        (16, 64, false, false),
        (64, 16, false, false),
        (32, 64, true, false),
    ] {
        let mut ir = powerpc_entry(-0x70, |stmts| {
            let StmtKind::Store { value, .. } = &mut stmts[0].kind else {
                unreachable!()
            };
            *value = Expr::reg(copy, 32);
            let assign = |value: Expr| Stmt::assign(vlk_ir::ir::RegRef::new(copy, width), value);
            if changed {
                stmts.insert(0, assign(Expr::number(1)));
            }
            stmts.insert(0, assign(Expr::reg(0, read)));
        });
        super::mark_variadic(&mut ir);
        assert_eq!(
            ir.declaration.variadic,
            expected,
            "{width} {read} {changed}: {}",
            ir.render()
        );
    }
}

#[test]
fn a_function_that_saves_its_registers_names_the_ones_before() {
    use vlk_types::types::Convention;
    let from = |ir: &FunctionIr| {
        super::further_arguments(
            ir.isa,
            ir.big_endian,
            None,
            ir.declaration.convention,
            &ir.code.blocks,
            &ir.code.landing_pads,
        )
        .from
    };
    let mut ir = saves_from_register(3);
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    // The list keeps the end of the saved registers.
    ir.code.blocks[0]
        .stmts
        .insert(0, Stmt::store(Expr::number(0x4000), Expr::reg(sp, 64), 8));
    assert_eq!(from(&ir), 3);
    for isa in [Isa::RiscV64, Isa::RiscV32, Isa::Arm32] {
        assert_eq!(
            from(&pointer_entry((isa, Format::Elf), |_| {})),
            1,
            "{isa:?}"
        );
        // Without the address of the first, the saves are plain spills.
        let spilled = pointer_entry((isa, Format::Elf), |stmts| {
            let list = stmts.len() - 2;
            stmts.remove(list);
        });
        assert_eq!(from(&spilled), 0, "{isa:?}");
    }

    let sp = vlk_arch::arch::stack_pointer(Isa::X86_64);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let store = |addr: Expr, value: Expr| Stmt::store(addr, value, 8);
    let arguments = Convention::Win64.arguments();
    let mut home: Vec<Stmt> = (1..4)
        .map(|position| {
            store(
                slot(8 + 8 * position),
                Expr::reg(arguments[position as usize], 64),
            )
        })
        .collect();
    home.push(store(slot(-8), slot(16)));
    home.push(Stmt::ret(Expr::reg(arguments[0], 64)));
    let mut ir = FunctionIr::single_block(Isa::X86_64, home);
    ir.declaration.convention = Convention::Win64;
    assert_eq!(from(&ir), 1);
}

#[test]
fn a_list_of_stack_arguments_starts_after_the_last_one_read() {
    let sp = vlk_arch::arch::stack_pointer(Isa::I386);
    let slot = |offset: u64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let word = |offset: u64| Expr::load(slot(offset), 4);
    let from = |list: u64, read: u64| {
        let ir = FunctionIr::single_block(
            Isa::I386,
            vec![
                Stmt::store(slot(-8i64 as u64), slot(list), 4),
                Stmt::ret(word(read)),
            ],
        );
        super::further_arguments(
            ir.isa,
            ir.big_endian,
            None,
            ir.declaration.convention,
            &ir.code.blocks,
            &ir.code.landing_pads,
        )
        .from
    };
    assert_eq!(from(8, 4), 1);
    assert_eq!(from(12, 8), 2);
    // The address of a named argument, with one read after it.
    assert_eq!(from(8, 12), 0);
    // As the lifter gives a 32-bit address.
    let masked = |expr| Expr::bin(BinOp::And, expr, Expr::number(0xffff_ffff));
    let taken = RegRef::new(0, 32);
    let ir = FunctionIr::single_block(
        Isa::I386,
        vec![
            Stmt::assign(taken, masked(slot(8))),
            Stmt::store(masked(slot(-8i64 as u64)), Expr::reg(taken.index, 32), 4),
            Stmt::ret(word(4)),
        ],
    );
    let further = super::further_arguments(
        ir.isa,
        ir.big_endian,
        None,
        ir.declaration.convention,
        &ir.code.blocks,
        &ir.code.landing_pads,
    );
    assert_eq!(further.from, 1);
}

/// A function that keeps its integer arguments from the one at `named` on and, where it
/// has a `count`, the list `va_start` makes of them, with no floating-point argument read.
fn counted(isa: Isa, named: usize, count: Option<u64>) -> FunctionIr {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let store = |addr: Expr, value: Expr, width: u8| Stmt::store(addr, value, width);
    let mut ir = FunctionIr::single_block(isa, Vec::new());
    let arguments = ir.declaration.convention.arguments();
    let area = -0x40;
    let mut stmts: Vec<Stmt> = (named as i64..)
        .zip(&arguments[named..])
        .map(|(position, register)| store(slot(area + 8 * position), Expr::reg(*register, 64), 8))
        .collect();
    let list = -0x80;
    if let Some(count) = count
        && isa == Isa::X86_64
    {
        stmts.push(store(slot(list), Expr::number(count), 4));
        stmts.push(store(slot(list + 8), slot(8), 8));
        stmts.push(store(slot(list + 16), slot(area), 8));
    } else if let Some(count) = count {
        let end = area + 8 * arguments.len() as i64;
        stmts.push(store(slot(list), slot(end), 8));
        stmts.push(store(slot(list + 8), slot(end), 8));
        stmts.push(store(slot(list + 24), Expr::number(count), 4));
    }
    stmts.push(Stmt::ret(Expr::reg(arguments[0], 64)));
    ir.declaration.params = arguments
        .iter()
        .map(|index| Param::new(*index, format!("a{index}"), CType::I64))
        .collect();
    ir.code.blocks[0].stmts = stmts;
    ir
}

#[test]
fn the_count_of_a_list_names_the_arguments_where_no_float_is_saved() {
    for isa in [Isa::X86_64, Isa::AArch64] {
        for named in 1..=3 {
            let first = 8 * named as i32;
            let count = match isa {
                Isa::X86_64 => first,
                _ => first - 64,
            };
            let mut ir = counted(isa, named, Some(u64::from(count as u32)));
            super::mark_variadic(&mut ir);
            assert!(ir.declaration.variadic, "{isa:?}: {}", ir.render());
            assert_eq!(ir.declaration.params.len(), named, "{isa:?}");
            drop_register_saves(&mut ir);
            assert_eq!(ir.code.blocks[0].stmts.len(), 4, "{isa:?}: {}", ir.render());
        }
        // A count that names none of the registers saved is no list, and code
        // that is not optimized saves its parameters without one.
        for count in [Some(3), None] {
            let mut other = counted(isa, 1, count);
            super::mark_variadic(&mut other);
            assert!(!other.declaration.variadic, "{isa:?}: {count:?}");
        }
    }
}

#[test]
fn a_list_whose_count_of_a_kind_is_unread_takes_none_from_registers() {
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let store = |addr: Expr, value: Expr, width: u8| Stmt::store(addr, value, width);
    // The list is at -0x100: the stack, the ends of the saved registers,
    // and the two counts.
    let skips = |read: Expr, held: bool| {
        let mut ir = saves_from_register(1);
        let end = ir.code.blocks[0].stmts.len() - 1;
        ir.code.blocks[0].stmts.splice(
            end..,
            [
                store(slot(-0x100), slot(0), 8),
                store(slot(-0xf8), slot(0), 8),
                store(slot(-0xf0), slot(-0x40), 8),
                store(slot(-0xe8), Expr::number(-56_i64 as u64), 4),
                store(slot(-0xe4), Expr::number(-128_i64 as u64), 4),
                Stmt::ret(read),
            ],
        );
        // The addresses come from registers, which the code uses again.
        if held {
            let mut stmts = Vec::new();
            for stmt in ir.code.blocks[0].stmts.drain(..) {
                match stmt {
                    Stmt {
                        at,
                        kind:
                            StmtKind::Store {
                                addr,
                                value: value @ Expr::Bin { .. },
                                width,
                            },
                    } => {
                        let dest = vlk_ir::ir::RegRef::new(9, 64);
                        stmts.push(Stmt::assign(dest, value));
                        stmts.push(Stmt {
                            at,
                            kind: StmtKind::Store {
                                addr,
                                value: Expr::reg(9, 64),
                                width,
                            },
                        });
                    }
                    stmt => stmts.push(stmt),
                }
            }
            ir.code.blocks[0].stmts = stmts;
        }
        let found = super::further_arguments(
            ir.isa,
            ir.big_endian,
            None,
            ir.declaration.convention,
            &ir.code.blocks,
            &ir.code.landing_pads,
        );
        assert_eq!(found.from, 1);
        (found.skips_integers, found.skips_floats)
    };
    let field = |offset: i64, width: u8| Expr::load(slot(offset), width);
    for held in [false, true] {
        assert_eq!(skips(field(-0xe8, 4), held), (false, true));
        assert_eq!(skips(field(-0xe4, 4), held), (true, false));
        // One copy of both, or the list itself.
        assert_eq!(skips(field(-0xe8, 8), held), (false, false));
        assert_eq!(skips(slot(-0x100), held), (false, false));
    }
}

#[test]
fn a_function_that_saves_no_floats_takes_none_among_its_further_arguments() {
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let mut stmts: Vec<Stmt> = (1..8)
        .map(|register| {
            let place = slot(-0x40 + 8 * i64::from(register));
            Stmt::store(place, Expr::reg(register, 64), 8)
        })
        .collect();
    // The end of the saved registers, and how far before it the first is.
    stmts.push(Stmt::store(slot(-0x58), slot(0), 8));
    stmts.push(Stmt::store(
        slot(-0x48),
        Expr::number(u64::from(-0x38i32 as u32)),
        4,
    ));
    stmts.push(Stmt::ret(Expr::reg(0, 64)));
    let ir = FunctionIr::single_block(Isa::AArch64, stmts);
    let found = super::further_arguments(
        ir.isa,
        ir.big_endian,
        None,
        ir.declaration.convention,
        &ir.code.blocks,
        &ir.code.landing_pads,
    );
    assert_eq!(found.from, 1);
    assert!(found.skips_floats && !found.skips_integers);
}

#[test]
fn an_apple_list_starts_where_the_caller_keeps_the_stack_arguments() {
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let store = |addr: Expr, value: Expr| Stmt::store(addr, value, 8);
    let from = |mut stmts: Vec<Stmt>, named: usize| {
        stmts.push(Stmt::ret(Expr::reg(0, 64)));
        let ir = FunctionIr::single_block(Isa::AArch64, stmts);
        super::further_arguments(
            ir.isa,
            ir.big_endian,
            Some((named, false)),
            ir.declaration.convention,
            &ir.code.blocks,
            &ir.code.landing_pads,
        )
        .from
    };
    let link = vlk_arch::arch::link_register(Isa::AArch64).expect("a link register");
    let record = || store(slot(-8), Expr::reg(link, 64));
    let list = || store(slot(-0x18), slot(0));
    assert_eq!(from(vec![record(), list()], 1), 1);
    assert_eq!(from(vec![record(), list()], 2), 2);
    // One it names and never reads is named all the same.
    assert_eq!(from(vec![record(), list()], 0), 1);
    // Every register is named: the stack holds the next of them.
    assert_eq!(from(vec![record(), list()], 8), 0);
    // It may be the end of an array of a function that keeps no record,
    // unless the function goes on past it.
    assert_eq!(from(vec![list()], 1), 0);
    let next = Expr::bin(BinOp::Add, Expr::load(slot(-0x18), 8), Expr::number(8));
    assert_eq!(from(vec![list(), store(slot(-0x18), next.clone())], 1), 1);
    let set =
        |index: RegisterIndex, value: Expr| Stmt::assign(vlk_ir::ir::RegRef::new(index, 64), value);
    // Each value through a register.
    let through = vec![
        set(8, slot(0)),
        store(slot(-0x18), Expr::reg(8, 64)),
        set(10, next),
        store(slot(-0x18), Expr::reg(10, 64)),
    ];
    assert_eq!(from(through, 1), 1);
    assert_eq!(from(vec![record()], 1), 0);
}

/// The stack pointer of a landing pad is that of the call that unwinds to it.
#[test]
fn a_local_a_landing_pad_passes_on_is_no_apple_list() {
    use vlk_ir::ir::{Block, RegRef};
    use vlk_types::types::Convention;
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let link = vlk_arch::arch::link_register(Isa::AArch64).expect("a link register");
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let moved = |offset: i64| Stmt::assign(RegRef::new(sp, 64), slot(offset));
    let call = |at: u64| Stmt {
        at: Some(at),
        kind: StmtKind::Call(Box::new(
            Call::to(0x1000, Convention::Aapcs64).with_args(vec![Expr::reg(sp, 64)]),
        )),
    };
    let blocks = [
        Block {
            start: 0,
            stmts: vec![
                moved(-0x30),
                Stmt::store(slot(0x28), Expr::reg(link, 64), 8),
                call(8),
            ],
        },
        Block {
            start: 12,
            stmts: vec![moved(0x30), Stmt::ret(Expr::reg(0, 64))],
        },
        Block {
            start: 0x20,
            stmts: vec![
                Stmt::assign(RegRef::new(0, 64), Expr::reg(sp, 64)),
                call(0x20),
                Stmt::trap(),
            ],
        },
    ];
    // Without the table that names the landing pad, no path leads to it.
    for pads in [&[(0x20, vec![(8, 12)])][..], &[]] {
        let found = super::further_arguments(
            Isa::AArch64,
            false,
            Some((1, false)),
            Convention::Aapcs64,
            &blocks,
            pads,
        );
        assert_eq!(found.from, 0, "{pads:?}");
    }
}

#[test]
fn a_named_parameter_nothing_reads_comes_before_the_further_arguments() {
    use vlk_types::types::Convention;
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(Expr::number(0))]);
    ir.declaration.convention = Convention::AppleArm64;
    let registers = |ir: &FunctionIr| -> Vec<RegisterIndex> {
        ir.declaration
            .params
            .iter()
            .map(|param| param.index)
            .collect()
    };
    let arguments = Convention::AppleArm64.arguments();
    super::name_unread(&mut ir, 1);
    assert_eq!(registers(&ir), arguments[..1]);
    super::name_unread(&mut ir, 3);
    assert_eq!(registers(&ir), arguments[..3]);
    assert_eq!(ir.declaration.params[2].name, "a2");
    // A register read past one that is not leaves it open which are named.
    ir.declaration.params.remove(0);
    super::name_unread(&mut ir, 4);
    assert_eq!(registers(&ir), arguments[1..3]);
}

#[test]
fn an_apple_function_that_reads_its_first_further_argument_takes_a_list() {
    use vlk_ir::ir::{Block, RegRef};
    use vlk_types::types::Convention;
    let sp = vlk_arch::arch::stack_pointer(Isa::AArch64);
    let at = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    let register = |index| RegRef::new(index, 64);
    let from = |moves: bool, stacked: bool| {
        let mut stmts = vec![
            Stmt::store(at(-32), Expr::reg(sp, 64), 8),
            Stmt::assign(register(9), Expr::load(at(-32), 8)),
            Stmt::assign(register(8), Expr::load(Expr::reg(9, 64), 4)),
        ];
        if moves {
            let next = Expr::bin(BinOp::Add, Expr::reg(9, 64), Expr::number(8));
            stmts.push(Stmt::store(at(-32), next, 8));
        }
        stmts.push(Stmt::ret(Expr::reg(8, 64)));
        super::further_arguments(
            Isa::AArch64,
            false,
            Some((1, stacked)),
            Convention::AppleArm64,
            &[Block { start: 0, stmts }],
            &[],
        )
        .from
    };
    assert_eq!(from(true, true), 1);
    // The address of a named argument on the stack.
    assert_eq!(from(false, true), 0);
}
