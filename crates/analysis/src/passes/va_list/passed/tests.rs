use super::*;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::RegRef;
use vlk_types::types::{CType, Convention, Param};

const PRINT: u64 = 0x1000;
const OTHER: u64 = 0x2000;
const LIST: i64 = -96;
const COPY: i64 = -160;
const BUFFER: i64 = -400;

fn at(isa: Isa, offset: i64) -> Expr {
    address(vlk_arch::arch::stack_pointer(isa), offset)
}

fn put(isa: Isa, offset: i64, value: Expr) -> Stmt {
    Stmt::store(at(isa, offset), value, 8)
}

fn call(isa: Isa, target: u64, args: Vec<Expr>) -> Stmt {
    let program = vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(
        isa,
        0,
        Vec::new(),
    ));
    let mut call = crate::lift::call(
        vlk_types::types::CallKind::Invoke,
        &program,
        &|_| Default::default(),
        Some(target),
        0,
    );
    if let StmtKind::Call(Call { args: passed, .. }) = &mut call.kind {
        *passed = Some(args);
    }
    call
}

/// A function with one named argument that saves the others, then runs
/// `body`.
fn variadic(isa: Isa, convention: Convention, body: Vec<Stmt>) -> FunctionIr {
    let arguments = convention.arguments();
    let mut stmts: Vec<Stmt> = (1..8)
        .map(|position| {
            put(
                isa,
                -64 + 8 * position as i64,
                Expr::reg(arguments[position], 64),
            )
        })
        .collect();
    if convention == Convention::Aapcs64 {
        for (position, register) in convention.float_arguments().iter().enumerate() {
            for half in 0..2 {
                stmts.push(put(
                    isa,
                    -336 + 16 * position as i64 + 8 * i64::from(half),
                    Expr::reg(register + half, 64),
                ));
            }
        }
    }
    stmts.extend(body);
    stmts.push(Stmt::ret(Expr::number(0)));
    let mut ir = FunctionIr::single_block(isa, stmts);
    ir.declaration.convention = convention;
    ir.declaration.variadic = true;
    ir.declaration.ret_type = CType::I32;
    ir.declaration.params = vec![Param {
        index: arguments[0],
        name: "format".to_owned(),
        ty: CType::I64,
    }];
    ir
}

fn recovered(ir: &FunctionIr) -> bool {
    after_recovery(ir).0
}

/// Whether a call is handed the list, and the function then.
fn after_recovery(ir: &FunctionIr) -> (bool, FunctionIr) {
    let facts = Facts {
        format: Some(Format::Elf),
        declared_variadic: false,
        takes_list: &|stmt| {
            matches!(&stmt.kind, StmtKind::Call(Call { target: Some(target), .. }) if *target == PRINT).then_some(1)
        },
    };
    let mut after = ir.clone();
    super::super::recover(&mut after, &facts);
    let stmts = || after.code.blocks.iter().flat_map(|block| &block.stmts);
    let started = stmts().any(vlk_ir::ir::va_list::is_list_access);
    let passed = stmts()
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
        .flat_map(Stmt::operands)
        .any(vlk_ir::ir::va_list::is_list);
    assert!(started || !passed, "{}", after.render());
    assert_eq!(!started, after.render() == ir.render());
    (passed, after)
}

#[test]
fn a_pointer_list_is_handed_on_when_nothing_else_sees_it() {
    let isa = Isa::RiscV64;
    let format = Expr::reg(Convention::Lp64.arguments()[0], 64);
    let load = |offset| Expr::Load {
        addr: Box::new(at(isa, offset)),
        width: 8,
        signed: false,
    };
    let first = -56;
    let set = put(isa, LIST, at(isa, first));
    let print = |list: Expr| call(isa, PRINT, vec![format.clone(), list]);
    let other = |value: Expr| call(isa, OTHER, vec![value]);
    let keep = |value: Expr| {
        Stmt::assign(
            RegRef {
                index: vlk_ir::ir::VARIABLE_BASE,
                width: 64,
            },
            value,
        )
    };
    for (name, body, expected) in [
        ("directly", vec![set.clone(), print(at(isa, first))], true),
        ("from its slot", vec![set.clone(), print(load(LIST))], true),
        (
            "with the buffer of another call",
            vec![
                other(at(isa, BUFFER)),
                set.clone(),
                print(load(LIST)),
                other(at(isa, BUFFER)),
            ],
            true,
        ),
        (
            "past the first argument",
            vec![set.clone(), print(at(isa, first + 8))],
            false,
        ),
        (
            "twice",
            vec![set.clone(), print(load(LIST)), print(load(LIST))],
            true,
        ),
        (
            "to a function of the program",
            vec![other(at(isa, first))],
            true,
        ),
        (
            "past the first argument to a function of the program",
            vec![other(at(isa, first + 8))],
            false,
        ),
        (
            "after a callee got a saved register",
            vec![set.clone(), other(at(isa, first + 16)), print(load(LIST))],
            false,
        ),
        (
            "with an argument read too",
            vec![
                set.clone(),
                print(load(LIST)),
                keep(load(first)),
                other(Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64)),
            ],
            false,
        ),
        (
            "with an argument on the stack read too",
            vec![set.clone(), print(load(LIST)), other(load(8))],
            false,
        ),
    ] {
        let ir = variadic(isa, Convention::Lp64, body);
        assert_eq!(recovered(&ir), expected, "{name}: {}", ir.render());
    }
    // A callee that gets the address of the list may move it, and what it leaves is handed on.
    let body = vec![set.clone(), other(at(isa, LIST)), print(load(LIST))];
    let (_, after) = after_recovery(&variadic(isa, Convention::Lp64, body));
    let calls = after.code.blocks[0]
        .stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(Call { args, .. }) => args.clone()?.pop(),
            _ => None,
        });
    let expected = [
        Expr::apply(Operation::VaListAddress, vec![at(isa, LIST)]),
        Expr::apply(Operation::VaList, vec![load(LIST)]),
    ];
    assert_eq!(calls.collect::<Vec<Expr>>(), expected, "{}", after.render());
    let starts = after.code.blocks[0]
        .stmts
        .iter()
        .filter_map(vlk_ir::ir::va_list::started);
    assert_eq!(starts.count(), 1, "{}", after.render());
    // In a loop every turn passes the list as it starts.
    let mut looping = variadic(isa, Convention::Lp64, vec![set]);
    let ret = looping.code.blocks[0].stmts.pop().unwrap();
    let start = looping.code.blocks[0].start + 0x100;
    looping.code.blocks.push(vlk_ir::ir::Block {
        start,
        stmts: vec![
            print(load(LIST)),
            Stmt::brif(vlk_ir::ir::Cond::Ne, format.clone(), Expr::number(0), start),
        ],
    });
    looping.code.blocks.push(vlk_ir::ir::Block {
        start: start + 0x100,
        stmts: vec![ret],
    });
    assert!(recovered(&looping), "{}", looping.render());
}

#[test]
fn a_list_passed_as_a_copy_needs_every_field_copied() {
    let isa = Isa::AArch64;
    let format = Expr::reg(Convention::Aapcs64.arguments()[0], 64);
    let fields = [
        at(isa, 0),
        at(isa, 0),
        at(isa, -208),
        Expr::number(0xffff_ff80_ffff_ffc8),
    ];
    let body = |left_out: Option<usize>| {
        let mut body: Vec<Stmt> = fields
            .iter()
            .enumerate()
            .map(|(index, value)| put(isa, LIST + 8 * index as i64, value.clone()))
            .collect();
        body.extend(
            (0..4)
                .filter(|index| Some(*index) != left_out)
                .map(|index| {
                    let offset = 8 * index as i64;
                    put(
                        isa,
                        COPY + offset,
                        Expr::Load {
                            addr: Box::new(at(isa, LIST + offset)),
                            width: 8,
                            signed: false,
                        },
                    )
                }),
        );
        body.push(call(isa, PRINT, vec![format.clone(), at(isa, COPY)]));
        body
    };
    let whole = variadic(isa, Convention::Aapcs64, body(None));
    assert!(recovered(&whole), "{}", whole.render());
    // The first call takes arguments from the copy; another copy is whole.
    let mut spent = body(None);
    spent.push(call(isa, PRINT, vec![format.clone(), at(isa, COPY)]));
    let spent = variadic(isa, Convention::Aapcs64, spent);
    assert!(!recovered(&spent), "{}", spent.render());
    let mut copied = body(None);
    copied.extend(body(None).split_off(4));
    let copied = variadic(isa, Convention::Aapcs64, copied);
    assert!(recovered(&copied), "{}", copied.render());
    // The address of the copy comes from a slot of no list, which a callee
    // given another local may have written.
    for (called, expected) in [(false, true), (true, false)] {
        let mut kept = body(None);
        kept.pop();
        kept.push(put(isa, BUFFER, at(isa, COPY)));
        if called {
            kept.push(call(isa, OTHER, vec![at(isa, BUFFER - 8)]));
        }
        let list = Expr::Load {
            addr: Box::new(at(isa, BUFFER)),
            width: 8,
            signed: false,
        };
        kept.push(call(isa, PRINT, vec![format.clone(), list]));
        let ir = variadic(isa, Convention::Aapcs64, kept);
        assert_eq!(recovered(&ir), expected, "{}", ir.render());
    }
    for field in 0..4 {
        let partial = variadic(isa, Convention::Aapcs64, body(Some(field)));
        assert!(!recovered(&partial), "{field}: {}", partial.render());
    }
}

#[test]
fn a_list_on_the_stack_starts_past_the_named_parameters() {
    let isa = Isa::I386;
    let word = |offset: i64, value: Expr| Stmt::store(at(isa, offset), value, 4);
    for (what, first, second, passed, expected) in [
        ("past two words", (4, 4), (8, 4), 12, true),
        ("past a double", (4, 4), (8, 8), 16, true),
        ("at the second word of a double", (4, 4), (8, 8), 12, false),
        ("past an argument with no name", (4, 4), (8, 4), 16, false),
        ("past parameters with a gap", (4, 4), (12, 4), 16, false),
    ] {
        let format = Expr::Load {
            addr: Box::new(at(isa, 4)),
            width: 4,
            signed: false,
        };
        let mut ir = FunctionIr::single_block(
            isa,
            vec![
                word(-8, at(isa, passed)),
                call(isa, PRINT, vec![format, at(isa, passed)]),
                Stmt::ret(Expr::number(0)),
            ],
        );
        ir.declaration.convention = Convention::Cdecl;
        ir.declaration.variadic = true;
        ir.declaration.ret_type = CType::I32;
        ir.declaration.stack_params = [first, second]
            .into_iter()
            .enumerate()
            .map(|(position, (offset, size))| vlk_types::types::StackParam {
                offset,
                size,
                name: format!("a{position}"),
                ty: CType::I32,
                position,
            })
            .collect();
        assert_eq!(recovered(&ir), expected, "{what}: {}", ir.render());
    }
}

#[test]
fn a_list_reached_through_a_register_is_handed_on_once_its_address_is_named() {
    let isa = Isa::AArch64;
    let list = vlk_ir::ir::VARIABLE_BASE;
    let format = Expr::reg(Convention::Aapcs64.arguments()[0], 64);
    let fields = [
        at(isa, 0),
        at(isa, 0),
        at(isa, -208),
        Expr::number(0xffff_ff80_ffff_ffc8),
    ];
    let mut body = vec![Stmt::assign(
        RegRef {
            index: list,
            width: 64,
        },
        at(isa, LIST),
    )];
    body.extend(
        fields
            .into_iter()
            .enumerate()
            .map(|(index, value)| Stmt::store(address(list, 8 * index as i64), value, 8)),
    );
    body.push(call(isa, PRINT, vec![format, Expr::reg(list, 64)]));
    let mut ir = variadic(isa, Convention::Aapcs64, body);
    let stores = |ir: &FunctionIr| {
        let stmts = ir.code.blocks[0].stmts.iter();
        stmts
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
            .count()
    };
    let before = stores(&ir);
    crate::passes::frame_slots::name_addresses(&mut ir);
    crate::passes::dce::dce(&mut ir);
    crate::passes::frame::drop_dead_frame_stores(&mut ir);
    assert_eq!(stores(&ir), before, "{}", ir.render());
    assert!(ir.frame.pointed_ranges.is_empty());
    assert!(recovered(&ir), "{}", ir.render());
}

#[test]
fn a_list_starts_before_the_loop_a_function_starts_with() {
    let isa = Isa::I386;
    let format = Expr::Load {
        addr: Box::new(at(isa, 4)),
        width: 4,
        signed: false,
    };
    let mut ir = FunctionIr::single_block(
        isa,
        vec![
            Stmt::store(at(isa, -8), at(isa, 8), 4),
            call(isa, PRINT, vec![format, at(isa, 8)]),
            Stmt::brif(vlk_ir::ir::Cond::Ne, Expr::reg(3, 32), Expr::number(0), 0),
        ],
    );
    ir.code.blocks.push(vlk_ir::ir::Block {
        start: 1,
        stmts: vec![Stmt::ret(Expr::number(0))],
    });
    ir.declaration.convention = Convention::Cdecl;
    ir.declaration.variadic = true;
    ir.declaration.ret_type = CType::I32;
    ir.declaration.stack_params = vec![vlk_types::types::StackParam {
        offset: 4,
        size: 4,
        name: "format".into(),
        ty: CType::I32,
        position: 0,
    }];
    let (passed, after) = after_recovery(&ir);
    assert!(passed, "{}", after.render());
    let entry = &after.code.blocks[0];
    assert!(entry.stmts.iter().any(vlk_ir::ir::va_list::is_list_access));
    assert_eq!(vlk_ir::ir::cfg::Cfg::of(&after).entries(entry.start), 0);
}

#[test]
fn a_word_copied_through_a_register_keeps_the_parts_that_are_known() {
    let isa = Isa::PowerPc;
    let ir = FunctionIr::single_block(isa, vec![Stmt::ret(Expr::number(0))]);
    let facts = Facts {
        format: Some(Format::Elf),
        declared_variadic: false,
        takes_list: &|_| None,
    };
    let layout = Convention::PowerPc.variadic().expect("a list");
    let search = Search {
        ir: &ir,
        facts: &facts,
        layout,
        incoming: layout.incoming(1),
        fields: Vec::new(),
        any_callee: false,
        sp: vlk_arch::arch::stack_pointer(isa),
    };
    let register = RegRef {
        index: 40,
        width: 32,
    };
    let copied = |between: Option<Stmt>| {
        let mut held = Held::default();
        let stmts = [
            Stmt::store(at(isa, LIST), Expr::number(0x200), 2),
            Stmt::assign(register, Expr::load(at(isa, LIST), 4)),
        ]
        .into_iter()
        .chain(between)
        .chain([Stmt::store(at(isa, COPY), Expr::reg(40, 32), 4)]);
        for stmt in stmts {
            search.step(&mut held, &stmt, None);
        }
        read(&held, COPY, 2, true)
    };
    assert_eq!(copied(None), Some(Expr::number(0x200)));
    let elsewhere = Stmt::store(at(isa, LIST + 4), Expr::number(1), 4);
    assert_eq!(copied(Some(elsewhere)), Some(Expr::number(0x200)));
    let changed = Stmt::store(at(isa, LIST), Expr::number(0x300), 2);
    assert_eq!(copied(Some(changed)), None);
}

fn operation(instruction: MachineInstruction, lists: &[i64]) -> Stmt {
    let inputs = lists.iter().map(|list| at(Isa::X86_64, *list)).collect();
    Stmt::machine(instruction, inputs, Vec::new())
}

/// A call leaves the list it takes with no defined value, so one the function goes on with
/// is given by its address, which a callee declared to take a `va_list` cannot be.
#[test]
fn a_list_used_after_a_call_is_given_by_its_address() {
    let isa = Isa::X86_64;
    let facts = Facts {
        format: Some(Format::Elf),
        declared_variadic: false,
        takes_list: &|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Call(Call {
                    target: Some(PRINT),
                    ..
                })
            )
            .then_some(0)
        },
    };
    let given = |op| Expr::apply(op, vec![at(isa, LIST)]);
    let hand = |target| call(isa, target, vec![given(Operation::VaList)]);
    let copy = || operation(MachineInstruction::VaCopy(ListLayout::SysV), &[COPY, LIST]);
    let again = || operation(MachineInstruction::VaCopy(ListLayout::SysV), &[LIST, COPY]);
    let settled = |stmts: Vec<Stmt>| {
        let mut ir = FunctionIr::single_block(isa, stmts);
        settle(&mut ir, &facts)?;
        let calls = ir.code.blocks[0]
            .stmts
            .iter()
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Call(Call { args, .. }) => args.clone()?.pop(),
                _ => None,
            });
        Some(calls.collect::<Vec<Expr>>())
    };
    let (whole, address) = (given(Operation::VaList), given(Operation::VaListAddress));
    assert_eq!(settled(vec![hand(OTHER)]), Some(vec![whole.clone()]));
    assert_eq!(settled(vec![hand(PRINT)]), Some(vec![whole.clone()]));
    let twice = settled(vec![hand(OTHER), hand(OTHER)]);
    assert_eq!(twice, Some(vec![address.clone(), whole.clone()]));
    assert_eq!(settled(vec![hand(OTHER), copy()]), Some(vec![address]));
    assert_eq!(settled(vec![hand(PRINT), copy()]), None);
    // Set up once more between the two.
    let started = settled(vec![hand(PRINT), again(), hand(PRINT)]);
    assert_eq!(started, Some(vec![whole.clone(), whole]));
}

#[test]
fn a_list_nothing_uses_is_not_set_up() {
    const LAST: i64 = -200;
    let copy = |to, from| operation(MachineInstruction::VaCopy(ListLayout::SysV), &[to, from]);
    let left = |copies: Vec<Stmt>| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, copies);
        drop_unused(&mut ir, &at(Isa::X86_64, LIST));
        ir.code.blocks.remove(0).stmts
    };
    // One that is only copied to another unused one goes with it; the first stays.
    assert_eq!(left(vec![copy(COPY, LIST), copy(LAST, COPY)]), []);
    let first = vec![copy(LIST, COPY)];
    assert_eq!(left(first.clone()), first);
}
