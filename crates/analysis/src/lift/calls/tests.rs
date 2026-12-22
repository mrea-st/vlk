use super::{Calls, bare};
use crate::lift::call_through_as;
use crate::lift::constants::{Known, Rules};
use vlk_arch::arch::mips32::{FP, GP, SP};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, RegRef, Stmt, Table};
use vlk_loader::loader::{Image, Summary};
use vlk_types::types::{CallKind, Convention, Registers};

const START: u64 = 0x1000;
const CALLEE: u64 = 0x2000;
/// t9, as the IR numbers it.
const T9: u16 = 15;

fn image(isa: Isa) -> Image {
    Image::from_code(isa, START, vec![0; 64])
}

fn mips() -> Rules {
    Rules {
        at_entry: Known::from_iter([(T9, START)]),
        fixed: &[GP],
        frame: &[SP, FP],
        saved: &[16],
        folds: true,
        calls_through_registers: true,
    }
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    }
}

fn returns() -> Stmt {
    Stmt::Ret {
        value: Expr::reg(vlk_arch::arch::RETURN, 32),
        at: None,
    }
}

fn settle(image: &Image, rules: Rules, summary: Summary, stmts: &mut Vec<Stmt>) -> bool {
    let mut calls = Calls::new(rules, START);
    calls.enter(START, None);
    calls.settle(image, &|_| summary, stmts, 0)
}

#[test]
fn a_call_through_a_register_with_a_known_address_is_direct() {
    let image = image(Isa::X86_64);
    let through = |image: &Image| {
        call_through_as(CallKind::Invoke, image, Expr::reg(3, 64), Convention::SysV)
    };
    let mut stmts = vec![assign(3, Expr::Const(CALLEE)), through(&image)];
    assert!(!settle(
        &image,
        Rules::default(),
        Summary::default(),
        &mut stmts
    ));
    assert!(
        matches!(&stmts[1], Stmt::Call { target: Some(CALLEE), through: None, via: Some(via), .. }
            if via.table == Table::Register),
        "{stmts:?}"
    );
    let mut stmts = vec![through(&image)];
    settle(&image, Rules::default(), Summary::default(), &mut stmts);
    assert!(
        matches!(
            &stmts[0],
            Stmt::Call {
                target: None,
                through: Some(_),
                ..
            }
        ),
        "{stmts:?}"
    );
    let image = self::image(Isa::Mips32);
    let mut stmts = vec![
        assign(T9, Expr::Const(CALLEE)),
        call_through_as(CallKind::Invoke, &image, Expr::reg(T9, 32), Convention::O32),
    ];
    settle(&image, mips(), Summary::default(), &mut stmts);
    assert!(
        matches!(
            &stmts[1],
            Stmt::Call {
                target: Some(CALLEE),
                via: None,
                ..
            }
        ),
        "{stmts:?}"
    );
}

#[test]
fn a_jump_to_a_function_ends_as_the_function_does() {
    let image = image(Isa::Mips32);
    let jump = |image: &Image| {
        vec![
            assign(T9, Expr::Const(CALLEE)),
            call_through_as(CallKind::Tail, image, Expr::reg(T9, 32), Convention::O32),
            returns(),
        ]
    };
    let mut stmts = jump(&image);
    assert!(!settle(&image, mips(), Summary::default(), &mut stmts));
    assert!(
        matches!(
            &stmts[1],
            Stmt::Call {
                kind: CallKind::Tail,
                target: Some(CALLEE),
                ..
            }
        ),
        "{stmts:?}"
    );
    assert!(
        matches!(
            &stmts[2],
            Stmt::Ret {
                value: Expr::Reg { width: 32, .. },
                ..
            }
        ),
        "{stmts:?}"
    );
    let never = Summary {
        noreturn: true,
        ..Summary::default()
    };
    let mut stmts = jump(&image);
    settle(&image, mips(), never, &mut stmts);
    assert!(matches!(&stmts[2], Stmt::Trap { .. }), "{stmts:?}");
}

#[test]
fn what_is_known_is_written_into_the_statements_where_the_rules_fold() {
    let image = image(Isa::Mips32);
    let gp = 0x5a_4c90u64;
    let frame = Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::Const(16));
    let mut stmts = vec![
        // gp from its two halves and the function's address in t9.
        assign(GP, Expr::Const(gp - START)),
        assign(
            GP,
            Expr::bin(BinOp::Add, Expr::reg(GP, 32), Expr::reg(T9, 32)),
        ),
        assign(
            2,
            Expr::Load {
                addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(GP, 32), Expr::Const(8))),
                width: 1,
                signed: false,
            },
        ),
        assign(
            GP,
            Expr::Load {
                addr: Box::new(frame),
                width: 4,
                signed: false,
            },
        ),
        Stmt::BrIndirect {
            target: Expr::reg(T9, 32),
            at: None,
        },
    ];
    settle(&image, mips(), Summary::default(), &mut stmts);
    assert!(
        matches!(&stmts[1], Stmt::Assign { value: Expr::Const(value), .. } if *value == gp),
        "{stmts:?}"
    );
    assert!(
        matches!(&stmts[2], Stmt::Assign { value: Expr::Load { addr, .. }, .. }
            if **addr == Expr::Const(gp + 8)),
        "{stmts:?}"
    );
    // The reload of gp stays for a save to pair with; gp keeps its value.
    assert!(
        matches!(&stmts[3], Stmt::Assign { dest, value: Expr::Load { .. }, .. } if dest.index == GP),
        "{stmts:?}"
    );
    assert!(
        matches!(
            &stmts[4],
            Stmt::Br {
                target: Some(START),
                ..
            }
        ),
        "{stmts:?}"
    );
    let plain = vec![
        assign(1, Expr::Const(4)),
        assign(2, Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::Const(4))),
    ];
    let mut stmts = plain.clone();
    settle(&image, Rules::default(), Summary::default(), &mut stmts);
    assert_eq!(stmts, plain);
}

#[test]
fn a_call_passes_the_result_address_last_to_a_callee_that_reads_it() {
    let image = image(Isa::AArch64);
    for indirect_result in [false, true] {
        let summary = Summary {
            arity: Some(1),
            indirect_result,
            ..Summary::default()
        };
        let mut stmts = vec![bare(CallKind::Invoke, &image, Some(CALLEE))];
        settle(&image, Rules::default(), summary, &mut stmts);
        let [
            Stmt::Call {
                args: Some(args), ..
            },
        ] = stmts.as_slice()
        else {
            panic!("{stmts:?}");
        };
        let mut expected = vec![Expr::reg(0, 64)];
        if indirect_result {
            expected.push(Expr::reg(8, 64));
        }
        assert_eq!(*args, expected);
    }
}

fn i386_call() -> Stmt {
    let image = image(Isa::I386);
    let mut call = bare(CallKind::Invoke, &image, Some(CALLEE));
    if let Stmt::Call { convention, .. } = &mut call {
        *convention = Convention::Cdecl;
    }
    call
}

/// esp plus `offset`, within 32 bits as the lifter writes it.
fn esp(offset: i64) -> Expr {
    let masked = |expr: Expr| Expr::bin(BinOp::And, expr, Expr::Const(0xffff_ffff));
    let sp = masked(Expr::reg(4, 64));
    masked(if offset < 0 {
        Expr::bin(BinOp::Sub, sp, Expr::Const(offset.unsigned_abs()))
    } else {
        Expr::bin(BinOp::Add, sp, Expr::Const(offset as u64))
    })
}

fn store(addr: Expr, value: u64) -> Stmt {
    Stmt::Store {
        at: None,
        addr,
        value: Expr::Const(value),
        width: 4,
    }
}

fn guessed(stmts: Vec<Stmt>) -> Option<usize> {
    let mut blocks = vec![vlk_ir::ir::Block {
        start: START,
        stmts,
    }];
    super::guess_stack_arguments(Isa::I386, Convention::Cdecl, |_| Some(0), &mut blocks);
    blocks[0].stmts.iter().find_map(|stmt| match stmt {
        Stmt::Call {
            target: Some(CALLEE),
            args,
            ..
        } => Some(args.as_ref().map(Vec::len)),
        _ => None,
    })?
}

#[test]
fn a_call_with_no_known_callee_takes_the_words_stored_above_the_stack_pointer() {
    // sub esp, 8; mov [esp+4], 2; mov [esp], 1; call
    let moved = assign(4, esp(-8));
    assert_eq!(
        guessed(vec![
            moved.clone(),
            store(esp(4), 2),
            store(esp(0), 1),
            i386_call()
        ]),
        Some(2)
    );
    // push 2; push 1; call: each push moves the stack pointer first.
    assert_eq!(
        guessed(vec![
            assign(4, esp(-4)),
            store(esp(0), 2),
            assign(4, esp(-4)),
            store(esp(0), 1),
            i386_call()
        ]),
        Some(2)
    );
    // push ebp; mov ebp, esp; sub esp, 4; mov [esp], 1; call: what ebp held
    // for the caller is just above the argument.
    let push = |value| {
        [
            assign(4, esp(-4)),
            Stmt::Store {
                addr: esp(0),
                value,
                width: 4,
                at: None,
            },
        ]
    };
    let save = push(Expr::reg(5, 32));
    let mut framed = save.to_vec();
    framed.extend([
        assign(5, esp(0)),
        assign(4, esp(-4)),
        store(esp(0), 1),
        i386_call(),
    ]);
    assert_eq!(guessed(framed), Some(1));
    // push eax; call: what eax held for the caller only makes room.
    let mut aligned = push(Expr::reg(0, 32)).to_vec();
    aligned.push(i386_call());
    assert_eq!(guessed(aligned), None);
    // mov ebp, 1; mov eax, 2; push ebp; push eax; call: two arguments.
    let mut passed = vec![assign(5, Expr::Const(1)), assign(0, Expr::Const(2))];
    passed.extend(push(Expr::reg(5, 32)));
    passed.extend(push(Expr::reg(0, 32)));
    passed.push(i386_call());
    assert_eq!(guessed(passed), Some(2));
    // The words count up to the first one left alone.
    assert_eq!(
        guessed(vec![moved.clone(), store(esp(4), 2), i386_call()]),
        None
    );
    // A word read again before the call is the caller's own.
    let read = assign(
        0,
        Expr::Load {
            addr: Box::new(esp(0)),
            width: 4,
            signed: false,
        },
    );
    assert_eq!(
        guessed(vec![moved.clone(), store(esp(0), 1), read, i386_call()]),
        None
    );
    // Stores before the previous call were that call's.
    assert_eq!(
        guessed(vec![
            moved,
            store(esp(0), 1),
            bare(CallKind::Invoke, &image(Isa::I386), None),
            i386_call()
        ]),
        None
    );
}

/// The arguments a call to a function of one named parameter passes for
/// `format` under `convention`.
fn format_arguments(isa: Isa, convention: Convention, format: &str) -> Vec<Expr> {
    let model = vlk_arch::arch::DataModel::of(isa, vlk_base::target::Format::Elf);
    let unnamed = vlk_prototypes::prototypes::placed_conversions(
        format,
        false,
        vlk_prototypes::prototypes::Dialect::Posix,
        convention,
        model,
    )
    .expect("known conversions");
    super::format_arguments(CallKind::Invoke, convention, isa, 1, &unnamed, model)
        .expect("placed arguments")
}

fn register(convention: Convention, position: usize) -> Expr {
    Expr::reg(convention.arguments()[position], 64)
}

fn stack_word(isa: Isa, offset: u64) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(isa), 64),
            Expr::Const(offset),
        )),
        width: 8,
        signed: false,
    }
}

fn long_double(words: Vec<Expr>) -> Expr {
    Expr::apply(vlk_ir::ir::Operation::LongDouble(2), words)
}

#[test]
fn a_long_double_takes_an_aligned_pair_of_places_where_floats_take_integer_ones() {
    for (isa, convention) in [
        (Isa::RiscV64, Convention::Lp64),
        (Isa::Mips64, Convention::N64),
    ] {
        let at = |position| register(convention, position);
        assert_eq!(
            format_arguments(isa, convention, "%Lf %d"),
            [at(0), long_double(vec![at(2), at(3)]), at(4)],
            "{convention:?}"
        );
        assert_eq!(
            format_arguments(isa, convention, "%d %Lf %f"),
            [at(0), at(1), long_double(vec![at(2), at(3)]), at(4)],
            "{convention:?}"
        );
        // Past the last odd register, the pair starts the stack.
        assert_eq!(
            format_arguments(isa, convention, "%d %d %d %d %d %d %Lf %d"),
            [
                at(0),
                at(1),
                at(2),
                at(3),
                at(4),
                at(5),
                at(6),
                long_double(vec![stack_word(isa, 0), stack_word(isa, 8)]),
                stack_word(isa, 16),
            ],
            "{convention:?}"
        );
    }
}

#[test]
fn a_powerpc_long_double_aligns_as_the_doubles_it_is_made_of() {
    let convention = Convention::Elfv2;
    let at = |position| register(convention, position);
    assert_eq!(
        format_arguments(Isa::PowerPc64, convention, "%Lf %d"),
        [at(0), long_double(vec![at(1), at(2)]), at(3)]
    );
    // One that starts in the last register ends on the stack, in the
    // parameter save area past the registers' places.
    let wanted = long_double(vec![at(7), stack_word(Isa::PowerPc64, 96)]);
    assert_eq!(
        format_arguments(Isa::PowerPc64, convention, "%d %d %d %d %d %d %Lf")[7],
        wanted
    );
}

#[test]
fn system_v_passes_a_long_double_in_memory_whatever_registers_remain() {
    let convention = Convention::SysV;
    let at = |position| register(convention, position);
    let stack = |offset| stack_word(Isa::X86_64, offset);
    // Of the second word only the sign and exponent are the value's.
    let top = |offset| match stack(offset) {
        Expr::Load { addr, signed, .. } => Expr::Load {
            addr,
            width: 2,
            signed,
        },
        _ => unreachable!(),
    };
    let vector = |number: usize| Expr::reg(convention.float_arguments()[number], 64);
    assert_eq!(
        format_arguments(Isa::X86_64, convention, "%Lf %d %f"),
        [at(0), long_double(vec![stack(0), top(8)]), at(1), vector(0)]
    );
    // An integer past the registers takes the stack's next word, a `long
    // double` its next sixteen bytes.
    assert_eq!(
        format_arguments(Isa::X86_64, convention, "%d %d %d %d %d %d %Lf %d %Lf"),
        [
            at(0),
            at(1),
            at(2),
            at(3),
            at(4),
            at(5),
            stack(0),
            long_double(vec![stack(16), top(24)]),
            stack(32),
            long_double(vec![stack(48), top(56)]),
        ]
    );
}

#[test]
fn doubles_take_the_vector_registers_and_then_the_stack_beside_the_integers() {
    for (isa, convention) in [
        (Isa::X86_64, Convention::SysV),
        (Isa::AArch64, Convention::Aapcs64),
    ] {
        let at = |position| register(convention, position);
        let vector = |number: usize| Expr::reg(convention.float_arguments()[number], 64);
        let stack = |offset| stack_word(isa, offset);
        assert_eq!(
            format_arguments(isa, convention, "%f %d %g"),
            [at(0), vector(0), at(1), vector(1)],
            "{convention:?}"
        );
        // Past the eighth vector register a double takes the stack's next
        // word, as an integer past the integer registers does.
        let mut format = "%f ".repeat(9);
        format.push_str("%d %d %d %d %d %d %d %d");
        let mut wanted = vec![at(0)];
        wanted.extend((0..8).map(vector));
        wanted.push(stack(0));
        wanted.extend((1..convention.arguments().len()).map(at));
        wanted.extend(
            (0..8 - (convention.arguments().len() - 1)).map(|word| stack(8 + 8 * word as u64)),
        );
        assert_eq!(
            format_arguments(isa, convention, &format),
            wanted,
            "{convention:?}"
        );
    }
    // AArch64 passes a `long double` in a whole vector register.
    let convention = Convention::Aapcs64;
    let half = |number: u16| Expr::reg(convention.float_arguments()[0] + number, 64);
    assert_eq!(
        format_arguments(Isa::AArch64, convention, "%Lf"),
        [register(convention, 0), long_double(vec![half(0), half(1)])]
    );
}

#[test]
fn a_stack_call_passes_a_double_whole_and_no_value_read_back_after_it() {
    let double = |offset| Stmt::Store {
        at: None,
        addr: esp(offset),
        value: Expr::Const(1),
        width: 8,
    };
    let reload = assign(
        0,
        Expr::Load {
            addr: Box::new(esp(12)),
            width: 8,
            signed: false,
        },
    );
    let stmts = |last: Option<Stmt>| {
        let stored = [assign(4, esp(-20)), double(12), double(4), store(esp(0), 1)];
        stored
            .into_iter()
            .chain([i386_call()])
            .chain(last)
            .collect()
    };
    assert_eq!(guessed(stmts(None)), Some(3));
    assert_eq!(guessed(stmts(Some(reload))), Some(2));
}

#[test]
fn a_stack_call_passes_at_least_what_its_callee_names() {
    let mut blocks = vec![vlk_ir::ir::Block {
        start: START,
        stmts: vec![i386_call()],
    }];
    super::guess_stack_arguments(Isa::I386, Convention::Cdecl, |_| Some(2), &mut blocks);
    let Stmt::Call { args, .. } = &blocks[0].stmts[0] else {
        panic!("a call");
    };
    assert_eq!(args.as_ref().map(Vec::len), Some(2));
}

/// The arguments of a call to a function that names one and takes further
/// ones, with `text` as the first, after `set` was written.
fn counted(isa: Isa, text: &[u8], set: &[usize]) -> Option<Vec<Expr>> {
    let mut code = vec![0; 64];
    code.extend_from_slice(text);
    code.push(0);
    let image = Image::from_code(isa, START, code);
    let summary = Summary {
        arity: Some(1),
        further_from: 1,
        ..Default::default()
    };
    let mut call = super::call(CallKind::Invoke, &image, &|_| summary, Some(CALLEE), START);
    let Stmt::Call {
        convention, args, ..
    } = &call
    else {
        panic!("a call");
    };
    assert_eq!(*args, None);
    let registers = convention.arguments();
    let held = super::Held {
        set: set.iter().map(|position| registers[*position]).collect(),
        ..Default::default()
    };
    super::count_further(&image, &|_| summary, &mut call, &held, |register| {
        (register == registers[0]).then_some(START + 64)
    });
    let Stmt::Call { args, .. } = call else {
        unreachable!()
    };
    args
}

#[test]
fn a_local_format_counts_the_arguments_where_it_covers_those_set() {
    let count =
        |isa, text: &str, set: &[usize]| counted(isa, text.as_bytes(), set).map(|a| a.len());
    for isa in [Isa::X86_64, Isa::AArch64, Isa::RiscV64, Isa::Arm32] {
        assert_eq!(count(isa, "plain", &[0]), Some(1), "{isa:?}");
        assert_eq!(count(isa, "%d and %d", &[0, 1, 2]), Some(3), "{isa:?}");
        // A value already in place is passed all the same.
        assert_eq!(count(isa, "%d and %d", &[0, 1]), Some(3), "{isa:?}");
        // The string is no format: the caller sets more than it asks for.
        assert_eq!(count(isa, "plain", &[0, 1, 2]), Some(3), "{isa:?}");
        assert_eq!(count(isa, "%y", &[0, 1]), Some(2), "{isa:?}");
    }
    // Four registers, then the stack.
    let args = counted(Isa::Arm32, b"%d %d %d %d %d", &[0, 1, 2, 3]).expect("known conversions");
    assert_eq!(args.len(), 6);
    assert!(matches!(args[4..], [Expr::Load { .. }, Expr::Load { .. }]));
}

#[test]
fn a_call_with_further_arguments_passes_what_its_caller_sets_or_was_entered_with() {
    let image = image(Isa::X86_64);
    let registers = Convention::SysV.arguments();
    let set = |position: usize| assign(registers[position], Expr::Const(1));
    let summary = Summary {
        further_from: 2,
        ..Default::default()
    };
    let further = || super::call(CallKind::Invoke, &image, &|_| summary, Some(CALLEE), START);
    let other = || bare(CallKind::Invoke, &image, Some(0x3000));
    let count = |blocks: Vec<Vec<Stmt>>| {
        let mut blocks: Vec<_> = blocks
            .into_iter()
            .enumerate()
            .map(|(index, stmts)| vlk_ir::ir::Block {
                start: START + 0x10 * index as u64,
                stmts,
            })
            .collect();
        let summaries = |target| {
            if target == CALLEE {
                summary
            } else {
                Summary::default()
            }
        };
        super::count_formats(
            &image,
            &summaries,
            Convention::SysV,
            &Rules::default(),
            &Default::default(),
            &mut blocks,
        );
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match stmt {
                Stmt::Call {
                    target: Some(CALLEE),
                    args,
                    ..
                } => args.as_ref().map(Vec::len),
                _ => None,
            })
    };
    // f(a0, a1, 1): no more than it sets, here or on every path before.
    assert_eq!(count(vec![vec![set(2), further()]]), Some(3));
    assert_eq!(count(vec![vec![set(2)], vec![further()]]), Some(3));
    // None of the further ones is set, and each may be the caller's own.
    assert_eq!(count(vec![vec![further()]]), Some(6));
    assert_eq!(count(vec![vec![set(0)], vec![further()]]), Some(6));
    // Another call leaves nothing in them.
    assert_eq!(count(vec![vec![other(), set(0), further()]]), Some(2));
    assert_eq!(count(vec![vec![other()], vec![further()]]), Some(2));
}

#[test]
fn a_call_of_an_import_passes_at_least_what_every_call_shows() {
    let mut image = image(Isa::AArch64);
    image.functions.insert(
        CALLEE,
        vlk_loader::loader::Function {
            addr: CALLEE,
            size: None,
            size_estimated: false,
            name: Some("undeclared".into()),
            aliases: Vec::new(),
            library: None,
            sources: vec![vlk_loader::loader::NameSource::Plt],
        },
    );
    let summary = Summary {
        further_from: 1,
        ..Default::default()
    };
    let count = |set: &[u16], entered: &[u16]| {
        let mut call = super::call(CallKind::Invoke, &image, &|_| summary, Some(CALLEE), START);
        let held = super::Held {
            set: set.iter().copied().collect(),
            entered: entered.iter().copied().collect(),
            ..Default::default()
        };
        super::count_further(&image, &|_| summary, &mut call, &held, |_| None);
        let Stmt::Call { args, .. } = call else {
            unreachable!()
        };
        args.map(|args| args.len())
    };
    // The result of the call before it, or what the caller was entered with.
    assert_eq!(count(&[], &[]), Some(1));
    assert_eq!(count(&[0], &[1, 2]), Some(1));
    // One that sets more is counted by what it sets.
    assert_eq!(count(&[0, 2], &[]), None);
}

#[test]
fn powerpc_passes_the_doubles_of_a_format_in_float_registers() {
    let printf = vlk_prototypes::prototypes::of("printf", false).expect("known");
    let placed = |format: &str| {
        super::format_call_arguments(
            &image(Isa::PowerPc),
            CallKind::Invoke,
            Convention::PowerPc,
            printf,
            format,
        )
    };
    let float = |position: usize| Expr::reg(Convention::PowerPc.float_arguments()[position], 64);
    // The integers take r3 on, as though the doubles were not there.
    assert_eq!(
        placed("%f %d %g %d"),
        Some(vec![
            Expr::reg(0, 32),
            float(0),
            Expr::reg(1, 32),
            float(1),
            Expr::reg(2, 32),
        ])
    );
    // The ninth is on the stack.
    assert_eq!(placed(&"%f".repeat(8)).map(|args| args.len()), Some(9));
    assert_eq!(placed(&"%f".repeat(9)), None);
}

/// The arguments of the call to a function that takes `summary`, in blocks
/// that run one after another.
fn passed(isa: Isa, summary: Summary, blocks: Vec<Vec<Stmt>>) -> Vec<Expr> {
    let image = image(isa);
    let summaries = |target| {
        if target == CALLEE {
            summary
        } else {
            Summary::default()
        }
    };
    let convention = Convention::of(image.isa, image.format, false);
    let mut blocks: Vec<_> = blocks
        .into_iter()
        .enumerate()
        .map(|(index, mut stmts)| {
            for stmt in &mut stmts {
                if let Stmt::Call {
                    target: Some(CALLEE),
                    ..
                } = stmt
                {
                    *stmt =
                        super::placed_call(CallKind::Invoke, &image, &summaries, Some(CALLEE), 0);
                }
            }
            vlk_ir::ir::Block {
                start: START + 0x10 * index as u64,
                stmts,
            }
        })
        .collect();
    super::count_formats(
        &image,
        &summaries,
        convention,
        &Rules::default(),
        &Default::default(),
        &mut blocks,
    );
    blocks
        .into_iter()
        .flat_map(|block| block.stmts)
        .find_map(|stmt| match stmt {
            Stmt::Call {
                target: Some(CALLEE),
                args,
                ..
            } => args,
            _ => None,
        })
        .expect("a call with known arguments")
}

#[test]
fn an_argument_the_callee_does_not_read_is_what_its_register_holds_for_it() {
    let registers = Convention::SysV.arguments();
    let callee = Summary {
        arity: Some(2),
        inputs: Some(Registers::from_iter([registers[0]])),
        ..Default::default()
    };
    let declared = Summary {
        declared: Some(registers[..2].iter().copied().collect()),
        ..callee
    };
    let image = image(Isa::X86_64);
    let call = || bare(CallKind::Invoke, &image, Some(CALLEE));
    let other = || bare(CallKind::Invoke, &image, Some(0x3000));
    let set = |position: usize| assign(registers[position], Expr::Const(8));
    let used = |position: usize| assign(3, Expr::reg(registers[position], 64));
    let second = |summary, blocks| {
        let args = passed(Isa::X86_64, summary, blocks);
        assert_eq!(args.len(), 2);
        assert_eq!(args[0], Expr::reg(registers[0], 64));
        args[1].clone()
    };
    let (held, unset) = (Expr::reg(registers[1], 64), Expr::Const(0));
    for summary in [callee, declared] {
        assert_eq!(second(summary, vec![vec![set(1), call()]]), held);
        assert_eq!(second(summary, vec![vec![set(1)], vec![call()]]), held);
        assert_eq!(second(summary, vec![vec![call()]]), unset);
        assert_eq!(second(summary, vec![vec![set(1), other(), call()]]), unset);
        // The caller's own second parameter, or a register after its last.
        assert_eq!(second(summary, vec![vec![used(1), call()]]), held);
        assert_eq!(second(summary, vec![vec![used(2), call()]]), held);
        assert_eq!(second(summary, vec![vec![used(0), call()]]), unset);
        assert_eq!(second(summary, vec![vec![used(1), other(), call()]]), unset);
    }
    // A value the caller uses first may be none for the callee, unless its
    // declaration has every caller set it.
    let first = || vec![vec![set(1), used(1), call()]];
    assert_eq!(second(callee, first()), unset);
    assert_eq!(second(declared, first()), held);
}

#[test]
fn a_general_register_keeps_its_place_where_no_float_takes_it() {
    let registers = Convention::N64.arguments();
    let floats = Convention::N64.float_arguments();
    let args = passed(
        Isa::Mips64,
        Summary {
            arity: Some(4),
            floats: Some(1),
            inputs: Some(Registers::from_iter([
                floats[0],
                registers[1],
                registers[3],
            ])),
            ..Default::default()
        },
        vec![vec![bare(
            CallKind::Invoke,
            &image(Isa::Mips64),
            Some(CALLEE),
        )]],
    );
    assert_eq!(
        args,
        [
            Expr::reg(registers[1], 64),
            // Not read, but the caller's own: it hands on the one after it.
            Expr::reg(registers[2], 64),
            Expr::reg(registers[3], 64),
            Expr::reg(floats[0], 64),
        ]
    );
}
