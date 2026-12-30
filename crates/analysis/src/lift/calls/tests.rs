use super::{Calls, bare, pointer_target};
use crate::lift::call_through_as;
use crate::lift::constants::{Known, Rules};
use crate::testing::assign;
use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::mips32::{FP, GP, SP};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Call, Expr, Origin, Stmt, StmtKind, Table};
use vlk_loader::loader::{Image, NameSource, Section, pe::Guard, upsert};
use vlk_program::program::{Arguments, Further, Program, Source, Summary};
use vlk_types::types::{CType, CallKind, Convention, Registers};

const START: u64 = 0x1000;
const CALLEE: u64 = 0x2000;
/// t9, as the IR numbers it.
const T9: RegisterIndex = 15;

fn program(isa: Isa) -> Program {
    Program::new(Image::from_code(isa, START, vec![0; 64]))
}

fn mips() -> Rules {
    Rules {
        at_entry: Known::from_iter([(T9, (START, Origin::Address))]),
        fixed: &[GP],
        frame: &[SP, FP],
        saved: &[],
        stored_by_calls: None,
        folds: true,
        calls_through_registers: true,
    }
}

/// A callee that takes `arguments`.
fn taking(arguments: Arguments) -> Summary {
    Summary {
        arguments: Some(arguments.into()),
        ..Summary::default()
    }
}

/// A callee that names `named` arguments and may take further ones.
fn further(convention: Convention, named: usize, floats: bool) -> Summary {
    taking(Arguments {
        further: Some(Further {
            integers: true,
            floats,
        }),
        ..Arguments::leading(convention, named, 0)
    })
}

fn returns() -> Stmt {
    Stmt::ret(Expr::reg(vlk_arch::arch::RETURN, 32))
}

fn settle(program: &Program, rules: Rules, summary: Summary, stmts: &mut Vec<Stmt>) -> bool {
    let mut calls = Calls::new(rules, START);
    calls.enter(START, None);
    calls.settle(program, &|_| summary.clone(), stmts, 0)
}

#[test]
fn a_call_through_a_register_with_a_known_address_is_direct() {
    let program = program(Isa::X86_64);
    let image = program.image();
    let through = |image: &Image| {
        call_through_as(CallKind::Invoke, image, Expr::reg(3, 64), Convention::SysV)
    };
    let mut stmts = vec![assign(3, Expr::number(CALLEE)), through(image)];
    assert!(!settle(
        &program,
        Rules::default(),
        Summary::default(),
        &mut stmts
    ));
    assert!(
        matches!(stmts[1].call(), Some(Call { target: Some(CALLEE), through: None, via: Some(via), .. })
            if via.table == Table::Register),
        "{stmts:?}"
    );
    let mut stmts = vec![through(image)];
    settle(&program, Rules::default(), Summary::default(), &mut stmts);
    assert!(
        matches!(
            stmts[0].call(),
            Some(Call {
                target: None,
                through: Some(_),
                ..
            })
        ),
        "{stmts:?}"
    );
    let program = self::program(Isa::Mips32);
    let image = program.image();
    let mut stmts = vec![
        assign(T9, Expr::number(CALLEE)),
        call_through_as(CallKind::Invoke, image, Expr::reg(T9, 32), Convention::O32),
    ];
    settle(&program, mips(), Summary::default(), &mut stmts);
    assert!(
        matches!(
            stmts[1].call(),
            Some(Call {
                target: Some(CALLEE),
                via: None,
                ..
            })
        ),
        "{stmts:?}"
    );
}

#[test]
fn a_guarded_call_goes_to_the_target_it_checks() {
    let mut bytes = vec![0; 64];
    for routine in [0x1020u64, 0x1030] {
        bytes.extend(routine.to_le_bytes());
    }
    let mut image = Image::from_code(Isa::X86_64, START, bytes);
    image.sections[0].size = 64;
    image.sections[0].file_size = 64;
    image.sections.push(Section {
        name: ".rdata".to_owned(),
        vaddr: 0x3000,
        size: 16,
        file_offset: Some(64),
        file_size: 16,
        executable: false,
        loaded: true,
        read_only: true,
    });
    upsert(
        &mut image.functions,
        0x1020,
        None,
        Some(16),
        NameSource::Symtab,
    );
    let slot = |address| Expr::load(Expr::number(address), 8);
    // Any other pointer that nothing writes leads to its function.
    assert_eq!(pointer_target(&image, &slot(0x3000)), Some(0x1020));
    image.guards = vec![
        (0x3000, 0x1020, Guard::Check),
        (0x3008, 0x1030, Guard::Dispatch),
    ];
    assert_eq!(pointer_target(&image, &slot(0x3000)), None);
    let program = Program::new(image);
    let image = program.image();
    let through = |target| call_through_as(CallKind::Invoke, image, target, Convention::Win64);
    let mut stmts = vec![
        assign(3, slot(0x3000)),
        through(Expr::reg(3, 64)),
        through(Expr::reg(6, 64)),
        through(slot(0x3008)),
        bare(CallKind::Invoke, &program, Some(0x1030)),
        Stmt::jump(slot(0x3008)),
    ];
    settle(&program, Rules::default(), Summary::default(), &mut stmts);
    let targets: Vec<&Expr> = stmts
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) => call.through.as_ref(),
            StmtKind::BrIndirect { target } => Some(target),
            _ => None,
        })
        .collect();
    let rax = Expr::reg(vlk_arch::arch::RETURN, 64);
    assert_eq!(targets, [&Expr::reg(6, 64), &rax, &rax, &rax]);
}

#[test]
fn a_jump_to_a_function_ends_as_the_function_does() {
    let program = program(Isa::Mips32);
    let image = program.image();
    let jump = |image: &Image| {
        vec![
            assign(T9, Expr::number(CALLEE)),
            call_through_as(CallKind::Tail, image, Expr::reg(T9, 32), Convention::O32),
            returns(),
        ]
    };
    let mut stmts = jump(image);
    assert!(!settle(&program, mips(), Summary::default(), &mut stmts));
    assert!(
        matches!(
            stmts[1].call(),
            Some(Call {
                kind: CallKind::Tail,
                target: Some(CALLEE),
                ..
            })
        ),
        "{stmts:?}"
    );
    assert!(
        matches!(
            &stmts[2].kind,
            StmtKind::Ret {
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
    let mut stmts = jump(image);
    settle(&program, mips(), never, &mut stmts);
    assert!(matches!(&stmts[2].kind, StmtKind::Trap(_)), "{stmts:?}");
}

#[test]
fn a_call_that_exits_with_its_status_ends_the_block() {
    let ends = |library: Option<&str>, name: &str, status: Option<u64>| {
        let mut image = Image::from_code(Isa::X86_64, START, vec![0; 64]);
        image.imports.insert(0x3000, name.to_owned());
        if let Some(library) = library {
            image.import_libraries.insert(0x3000, library.to_owned());
        }
        let name = Some(name.to_owned());
        upsert(&mut image.functions, CALLEE, name, None, NameSource::Plt);
        let program = Program::new(image);
        let call = bare(CallKind::Invoke, &program, Some(CALLEE));
        let status =
            status.map(|status| assign(Convention::SysV.arguments()[0], Expr::number(status)));
        let mut stmts: Vec<Stmt> = status.into_iter().chain([call]).collect();
        let ended = settle(&program, Rules::default(), Summary::default(), &mut stmts);
        let trap = matches!(stmts.last().unwrap().kind, StmtKind::Trap(_));
        assert_eq!(ended, trap, "{stmts:?}");
        ended
    };
    let libc = Some("libc.so.6");
    assert!(ends(libc, "error", Some(2)));
    assert!(ends(libc, "error_at_line", Some(1)));
    assert!(!ends(libc, "error", Some(0)));
    assert!(!ends(libc, "error", None));
    assert!(!ends(libc, "warning", Some(2)));
    // Another library's function of the name may take a number and return.
    assert!(!ends(Some("libreport.so.1"), "error", Some(2)));
    assert!(!ends(None, "error", Some(2)));
}

#[test]
fn what_is_known_is_written_into_the_statements_where_the_rules_fold() {
    let program = program(Isa::Mips32);
    let gp = 0x5a_4c90u64;
    let frame = Expr::bin(BinOp::Add, Expr::reg(SP, 64), Expr::number(16));
    let mut stmts = vec![
        // gp from its two halves and the function's address in t9.
        assign(GP, Expr::number(gp - START)),
        assign(
            GP,
            Expr::bin(BinOp::Add, Expr::reg(GP, 32), Expr::reg(T9, 32)),
        ),
        assign(
            2,
            Expr::load(Expr::bin(BinOp::Add, Expr::reg(GP, 32), Expr::number(8)), 1),
        ),
        assign(GP, Expr::load(frame, 4)),
        Stmt::jump(Expr::reg(T9, 32)),
    ];
    settle(&program, mips(), Summary::default(), &mut stmts);
    assert!(
        matches!(&stmts[1].kind, StmtKind::Assign { value: Expr::Const(value, _), .. } if *value == gp),
        "{stmts:?}"
    );
    assert!(
        matches!(&stmts[2].kind, StmtKind::Assign { value: Expr::Load { addr, .. }, .. }
            if **addr == Expr::number(gp + 8)),
        "{stmts:?}"
    );
    // The reload of gp stays for a save to pair with; gp keeps its value.
    assert!(
        matches!(&stmts[3].kind, StmtKind::Assign { dest, value: Expr::Load { .. }, .. } if dest.index == GP),
        "{stmts:?}"
    );
    assert!(
        matches!(&stmts[4].kind, StmtKind::Br { target: START, .. }),
        "{stmts:?}"
    );
    let plain = vec![
        assign(1, Expr::number(4)),
        assign(2, Expr::bin(BinOp::Add, Expr::reg(1, 64), Expr::number(4))),
    ];
    let mut stmts = plain.clone();
    settle(&program, Rules::default(), Summary::default(), &mut stmts);
    assert_eq!(stmts, plain);
}

#[test]
fn a_call_passes_the_result_address_last_to_a_callee_that_reads_it() {
    let program = program(Isa::AArch64);
    for indirect_result in [false, true] {
        let summary = Summary {
            indirect_result,
            ..taking(Arguments::leading(Convention::Aapcs64, 1, 0))
        };
        let mut stmts = vec![bare(CallKind::Invoke, &program, Some(CALLEE))];
        settle(&program, Rules::default(), summary, &mut stmts);
        let [call] = stmts.as_slice() else {
            panic!("{stmts:?}");
        };
        let Some(Call {
            args: Some(args), ..
        }) = call.call()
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
    let program = program(Isa::I386);
    let mut call = bare(CallKind::Invoke, &program, Some(CALLEE));
    if let Some(Call { convention, .. }) = call.call_mut() {
        *convention = Convention::Cdecl;
    }
    call
}

fn masked(expr: Expr) -> Expr {
    Expr::bin(BinOp::And, expr, Expr::number(0xffff_ffff))
}

/// esp plus `offset`, within 32 bits as the lifter writes it.
fn esp(offset: i64) -> Expr {
    let sp = masked(Expr::reg(4, 64));
    masked(if offset < 0 {
        Expr::bin(BinOp::Sub, sp, Expr::number(offset.unsigned_abs()))
    } else {
        Expr::bin(BinOp::Add, sp, Expr::number(offset as u64))
    })
}

fn store(addr: Expr, value: u64) -> Stmt {
    Stmt::store(addr, Expr::number(value), 4)
}

fn guessed(stmts: Vec<Stmt>) -> Option<usize> {
    let mut blocks = vec![vlk_ir::ir::Block {
        start: START,
        stmts,
    }];
    crate::analysis::call_arguments::place_stacked(
        Isa::I386,
        Convention::Cdecl,
        &[],
        |_| Some(0),
        None,
        &mut blocks,
    );
    blocks[0].stmts.iter().find_map(|stmt| match &stmt.kind {
        StmtKind::Call(call)
            if let Call {
                target: Some(CALLEE),
                args,
                ..
            } = &**call =>
        {
            Some(args.as_ref().map(Vec::len))
        }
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
    let push = |value| [assign(4, esp(-4)), Stmt::store(esp(0), value, 4)];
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
    let mut passed = vec![assign(5, Expr::number(1)), assign(0, Expr::number(2))];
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
    let read = assign(0, Expr::load(esp(0), 4));
    assert_eq!(
        guessed(vec![moved.clone(), store(esp(0), 1), read, i386_call()]),
        None
    );
    // Stores before the previous call were that call's.
    assert_eq!(
        guessed(vec![
            moved,
            store(esp(0), 1),
            bare(CallKind::Invoke, &program(Isa::I386), None),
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
    let abi = vlk_types::types::Abi::new(convention, vlk_base::target::Format::Elf);
    super::variadic_arguments(isa, CallKind::Invoke, abi, &[CType::I32], &unnamed)
        .expect("placed arguments")
}

fn register(convention: Convention, position: usize) -> Expr {
    Expr::reg(convention.arguments()[position], 64)
}

fn stack_word(isa: Isa, offset: u64) -> Expr {
    Expr::load(
        Expr::bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(isa), 64),
            Expr::number(offset),
        ),
        8,
    )
}

fn long_double(words: Vec<Expr>) -> Expr {
    Expr::apply(vlk_ir::ir::Operation::LongDouble, words)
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
    let half = |number: RegisterIndex| Expr::reg(convention.float_arguments()[0] + number, 64);
    assert_eq!(
        format_arguments(Isa::AArch64, convention, "%Lf"),
        [register(convention, 0), long_double(vec![half(0), half(1)])]
    );
}

#[test]
fn a_stack_call_passes_a_double_whole_and_no_value_read_back_after_it() {
    let double = |offset| Stmt::store(esp(offset), Expr::number(1), 8);
    let reload = assign(0, Expr::load(esp(12), 8));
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
fn vector_stores_pass_the_words_they_cover() {
    // movups [esp+0x14], xmm0; movups [esp+4], xmm0; mov [esp], 1; mov [esp+0x24], 9
    let half = |addr, register| Stmt::store(addr, Expr::reg(register, 64), 8);
    let vector = |offset| {
        let above = masked(Expr::bin(BinOp::Add, esp(offset), Expr::number(8)));
        [half(esp(offset), 18), half(above, 19)]
    };
    let mut stmts = vec![assign(18, Expr::number(1)), assign(19, Expr::number(2))];
    stmts.extend(vector(0x14));
    stmts.extend(vector(4));
    stmts.extend([store(esp(0), 1), store(esp(0x24), 9), i386_call()]);
    assert_eq!(guessed(stmts), Some(6));
}

#[test]
fn a_stack_call_passes_at_least_what_its_callee_names() {
    let mut blocks = vec![vlk_ir::ir::Block {
        start: START,
        stmts: vec![i386_call()],
    }];
    crate::analysis::call_arguments::place_stacked(
        Isa::I386,
        Convention::Cdecl,
        &[],
        |_| Some(2),
        None,
        &mut blocks,
    );
    let Some(Call { args, .. }) = blocks[0].stmts[0].call() else {
        panic!("a call");
    };
    assert_eq!(args.as_ref().map(Vec::len), Some(2));
}

/// The arguments of a call to a function that names one and takes further
/// ones, with `text` as the first, after `set` was written.
fn counted(isa: Isa, text: &[u8], set: &[usize]) -> Option<Vec<Expr>> {
    counted_for(isa, text, set, false)
}

/// As [`counted`], where the function may take the address of its result in memory.
fn counted_for(isa: Isa, text: &[u8], set: &[usize], indirect_result: bool) -> Option<Vec<Expr>> {
    let mut code = vec![0; 64];
    code.extend_from_slice(text);
    code.push(0);
    let program = Program::new(Image::from_code(isa, START, code));
    let summary = Summary {
        indirect_result,
        ..further(Convention::of(isa, program.image().format, false), 1, true)
    };
    let mut call = super::call(
        CallKind::Invoke,
        &program,
        &|_| summary.clone(),
        Some(CALLEE),
        START,
    );
    let Some(Call {
        convention, args, ..
    }) = call.call()
    else {
        panic!("a call");
    };
    assert_eq!(*args, None);
    let registers = convention.arguments();
    let held = super::Held {
        count: None,
        set: set.iter().map(|position| registers[*position]).collect(),
        ..Default::default()
    };
    let code = [vlk_ir::ir::Block {
        start: START,
        stmts: Vec::new(),
    }];
    let handed = super::Handed::new(&program, &code);
    super::count_further(&|_| summary.clone(), &mut call, &held, &handed, |last| {
        (*last == Expr::reg(registers[0], 64)).then_some(START + 64)
    });
    let StmtKind::Call(call) = call.kind else {
        unreachable!()
    };
    call.args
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
    // The address of a result in memory follows, whether the text is a format or not.
    for text in ["%d", "%y"] {
        let args = counted_for(Isa::AArch64, text.as_bytes(), &[0, 1], true).expect("arguments");
        assert_eq!(args.len(), 3, "{text}");
        assert_eq!(args.last(), Some(&Expr::reg(8, 64)), "{text}");
    }
}

#[test]
fn a_call_with_further_arguments_passes_what_its_caller_sets_or_was_entered_with() {
    let program = program(Isa::X86_64);
    let registers = Convention::SysV.arguments();
    let set = |position: usize| assign(registers[position], Expr::number(1));
    let summary = further(Convention::SysV, 2, false);
    let further = || {
        super::call(
            CallKind::Invoke,
            &program,
            &|_| summary.clone(),
            Some(CALLEE),
            START,
        )
    };
    let other = || bare(CallKind::Invoke, &program, Some(0x3000));
    let start = |index: usize| START + 0x10 * index as u64;
    let count_with = |blocks: Vec<Vec<Stmt>>, cases: &[usize]| {
        let mut blocks: Vec<_> = blocks
            .into_iter()
            .enumerate()
            .map(|(index, stmts)| vlk_ir::ir::Block {
                start: start(index),
                stmts,
            })
            .collect();
        let summaries = |target| {
            if target == CALLEE {
                summary.clone()
            } else {
                Summary::default()
            }
        };
        super::count_formats(
            &program,
            &summaries,
            Convention::SysV,
            &Rules::default(),
            &cases.iter().map(|case| start(*case)).collect(),
            &mut blocks,
        );
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match &stmt.kind {
                StmtKind::Call(call)
                    if let Call {
                        target: Some(CALLEE),
                        args: Some(args),
                        undecided,
                        ..
                    } = &**call =>
                {
                    Some((args.len(), *undecided))
                }
                _ => None,
            })
    };
    let count = |blocks| count_with(blocks, &[]);
    // f(a0, a1, 1): no more than it sets, here or on every path before.
    assert_eq!(count(vec![vec![set(2), further()]]), Some((3, false)));
    assert_eq!(count(vec![vec![set(2)], vec![further()]]), Some((3, false)));
    // None of the further ones is set, and each may be the caller's own.
    assert_eq!(count(vec![vec![further()]]), Some((6, true)));
    assert_eq!(count(vec![vec![set(0)], vec![further()]]), Some((6, true)));
    // Where it sets the last named one, nothing tells whether the others are passed.
    assert_eq!(count(vec![vec![set(1), further()]]), Some((2, true)));
    assert_eq!(count(vec![vec![set(1)], vec![further()]]), Some((2, true)));
    // One its own code reads is its parameter.
    let reads = assign(3, Expr::reg(Convention::SysV.arguments()[2], 64));
    assert_eq!(count(vec![vec![reads, set(1), further()]]), Some((3, true)));
    // Another call leaves nothing in them.
    assert_eq!(
        count(vec![vec![other(), set(0), further()]]),
        Some((2, false))
    );
    assert_eq!(
        count(vec![vec![other()], vec![further()]]),
        Some((2, false))
    );
    // The cases of a jump table start with what the jump leaves.
    let to = |kind| Stmt { at: None, kind };
    let jump = || {
        let target = Expr::reg(vlk_arch::arch::RETURN, 64);
        to(StmtKind::BrIndirect { target })
    };
    let end = || to(StmtKind::Br { target: start(3) });
    let cases = |before: Vec<Stmt>, first: Vec<Stmt>, second: Vec<Stmt>| {
        let first = first.into_iter().chain([end()]).collect();
        let before = before.into_iter().chain([jump()]).collect();
        count_with(vec![before, first, second, vec![further()]], &[1, 2])
    };
    assert_eq!(cases(vec![], vec![set(2)], vec![set(2)]), Some((3, false)));
    assert_eq!(cases(vec![set(2)], vec![], vec![]), Some((3, false)));
    assert_eq!(cases(vec![], vec![], vec![]), Some((6, true)));
    assert_eq!(cases(vec![other()], vec![set(2)], vec![]), Some((2, false)));
}

#[test]
fn the_further_arguments_end_before_what_a_call_left_or_skip_it_for_a_pair() {
    let registers = Convention::Aapcs32.arguments();
    let words = |set: &[usize], written: &[usize], lost: &[usize], aligned: bool| {
        let of = |positions: &[usize]| positions.iter().map(|at| registers[*at]).collect();
        let held = super::Held {
            set: of(set),
            written: of(written),
            lost: of(lost),
            ..Default::default()
        };
        let words = super::FurtherWords::of(registers, 1, &held, aligned);
        (words.end, words.skipped, words.open)
    };
    // f(1, x) with x in r2 and r3.
    assert_eq!(words(&[2, 3], &[2, 3], &[1], true), (4, 0b10, false));
    // Nothing is passed behind r1 where values are not aligned or r3 is not set.
    assert_eq!(words(&[2, 3], &[2, 3], &[1], false), (1, 0, false));
    assert_eq!(words(&[2], &[2], &[1, 3], true), (1, 0, false));
    assert_eq!(words(&[1, 3], &[1, 3], &[2], true), (2, 0, false));
    // r1 may be an argument, or be left out.
    assert_eq!(words(&[2, 3], &[2, 3], &[], true), (4, 0, true));
    assert_eq!(words(&[2, 3], &[1, 2, 3], &[], true), (4, 0, true));
    assert_eq!(words(&[1, 2, 3], &[1, 2, 3], &[], true), (4, 0, false));
    // r1 is read for something else as well, and r3 belongs to no argument.
    assert_eq!(words(&[3], &[1, 3], &[2], true), (2, 0, true));
}

#[test]
fn a_system_v_call_passes_the_vector_registers_it_counts() {
    let program = program(Isa::X86_64);
    let summary = further(Convention::SysV, 1, true);
    let floats = Convention::SysV.float_arguments();
    // The low byte of eax after each write of it; the bits above stay.
    let byte = |value| {
        let kept = Expr::bin(
            BinOp::And,
            Expr::reg(vlk_arch::arch::RETURN, 64),
            Expr::number(!0xff),
        );
        Expr::bin(BinOp::Or, kept, Expr::number(value))
    };
    let passed = |count: Option<Expr>, summary: Summary| {
        let mut stmts = vec![assign(floats[4], Expr::number(1))];
        stmts.extend(count.map(|count| assign(vlk_arch::arch::RETURN, count)));
        stmts.push(super::call(
            CallKind::Invoke,
            &program,
            &|_| summary.clone(),
            Some(CALLEE),
            START,
        ));
        let mut blocks = vec![vlk_ir::ir::Block {
            start: START,
            stmts,
        }];
        super::count_formats(
            &program,
            &|_| summary.clone(),
            Convention::SysV,
            &Rules::default(),
            &Default::default(),
            &mut blocks,
        );
        let Some(Call {
            args: Some(args), ..
        }) = blocks[0].stmts.last().and_then(Stmt::call)
        else {
            panic!("a counted call");
        };
        args.iter()
            .filter(|arg| matches!(arg, Expr::Reg { index, .. } if floats.contains(index)))
            .count()
    };
    assert_eq!(passed(Some(Expr::number(2)), summary.clone()), 2);
    assert_eq!(passed(Some(Expr::number(0)), summary.clone()), 0);
    assert_eq!(passed(Some(byte(3)), summary.clone()), 3);
    // Without a count, up to the last one set.
    assert_eq!(passed(None, summary), 5);
    let skips = further(Convention::SysV, 1, false);
    assert_eq!(passed(Some(Expr::number(2)), skips), 0);
}

#[test]
fn a_powerpc_call_tells_whether_it_passes_floats() {
    let program = program(Isa::PowerPc);
    let summary = further(Convention::PowerPc, 1, true);
    let floats = Convention::PowerPc.float_arguments();
    let passed = |set: &[RegisterIndex], any: u64| {
        let write = |register: &RegisterIndex| assign(*register, Expr::number(1));
        let mut stmts: Vec<Stmt> = set.iter().map(write).collect();
        let told = vlk_arch::arch::powerpc::condition(6);
        stmts.push(assign(told, Expr::number(any)));
        stmts.push(super::call(
            CallKind::Invoke,
            &program,
            &|_| summary.clone(),
            Some(CALLEE),
            START,
        ));
        let mut blocks = vec![vlk_ir::ir::Block {
            start: START,
            stmts,
        }];
        super::count_formats(
            &program,
            &|_| summary.clone(),
            Convention::PowerPc,
            &Rules::default(),
            &Default::default(),
            &mut blocks,
        );
        let args = blocks[0]
            .stmts
            .last()
            .and_then(|stmt| stmt.call()?.args.clone());
        args.expect("a counted call")
            .iter()
            .filter(|arg| matches!(arg, Expr::Reg { index, .. } if floats.contains(index)))
            .count()
    };
    assert_eq!(passed(&[], 0), 0);
    assert_eq!(passed(&floats[1..2], 1), 2);
    // The one its caller left there.
    assert_eq!(passed(&[], 1), 1);
}

#[test]
fn a_call_of_an_import_passes_at_least_what_every_call_shows() {
    let mut program = program(Isa::AArch64);
    program.image_mut().functions.insert(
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
    let summary = taking(Arguments {
        source: Source::Calls,
        ..Arguments::leading(Convention::Aapcs64, 1, 0)
    });
    let blocks = [vlk_ir::ir::Block {
        start: START,
        stmts: Vec::new(),
    }];
    let count = |set: &[RegisterIndex], entered: &[RegisterIndex]| {
        let mut call = super::call(
            CallKind::Invoke,
            &program,
            &|_| summary.clone(),
            Some(CALLEE),
            START,
        );
        let held = super::Held {
            count: None,
            set: set.iter().copied().collect(),
            entered: entered.iter().copied().collect(),
            ..Default::default()
        };
        let handed = super::Handed::new(&program, &blocks);
        super::count_further(&|_| summary.clone(), &mut call, &held, &handed, |_| None);
        let Some(Call { args, .. }) = call.call() else {
            unreachable!()
        };
        args.as_ref().map(Vec::len)
    };
    // The result of the call before it, or what the caller was entered with.
    assert_eq!(count(&[], &[]), Some(1));
    assert_eq!(count(&[0], &[1, 2]), Some(1));
    // One that sets more is counted by what it sets.
    assert_eq!(count(&[0, 2], &[]), None);
    // Another way may use a float that is set here: what the calls show tells of it.
    let float = Convention::Aapcs64.float_arguments()[0];
    assert_eq!(count(&[0, float], &[]), Some(1));
}

#[test]
fn a_format_set_before_a_switch_counts_the_arguments_of_a_call_in_a_case() {
    let mut code = vec![0; 64];
    code.extend_from_slice(b"%d %d\0");
    let program = Program::new(Image::from_code(Isa::X86_64, START, code));
    const KEPT: RegisterIndex = 3;
    let registers = Convention::SysV.arguments();
    let blocks = [
        vec![
            assign(KEPT, Expr::address(START + 64)),
            Stmt {
                at: None,
                kind: StmtKind::BrIndirect {
                    target: Expr::reg(vlk_arch::arch::RETURN, 64),
                },
            },
        ],
        vec![
            assign(registers[1], Expr::number(1)),
            assign(registers[0], Expr::reg(KEPT, 64)),
            bare(CallKind::Invoke, &program, Some(CALLEE)),
        ],
    ];
    let mut blocks = blocks.map(|stmts| vlk_ir::ir::Block {
        start: START,
        stmts,
    });
    blocks[1].start = START + 0x10;
    super::count_formats(
        &program,
        &|_| further(Convention::SysV, 1, true),
        Convention::SysV,
        &Rules::default(),
        &[START + 0x10].into_iter().collect(),
        &mut blocks,
    );
    let call = blocks[1].stmts[2].call().expect("a call");
    assert_eq!(call.args.as_ref().map(Vec::len), Some(3));
}

#[test]
fn powerpc_passes_the_doubles_of_a_format_in_float_registers() {
    let printf = vlk_prototypes::prototypes::of("printf", false).expect("known");
    let placed = |format: &str| {
        super::format_call_arguments(
            program(Isa::PowerPc).image(),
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
    // The ninth is on the stack, at the first eight bytes above the back chain and the
    // word for the link register, its high word first.
    assert_eq!(placed(&"%f".repeat(8)).map(|args| args.len()), Some(9));
    let word = |offset| {
        Expr::load(
            Expr::bin(
                BinOp::Add,
                Expr::reg(vlk_arch::arch::stack_pointer(Isa::PowerPc), 64),
                Expr::number(offset),
            ),
            4,
        )
    };
    assert_eq!(
        placed(&"%f".repeat(9)).and_then(|args| args.last().cloned()),
        Some(crate::conventions::words::join(word(12), word(8)))
    );
}

/// The arguments of the call to a function that takes `summary`, in blocks
/// that run one after another.
fn passed(isa: Isa, summary: Summary, blocks: Vec<Vec<Stmt>>) -> Vec<Expr> {
    let program = program(isa);
    let image = program.image();
    let summaries = |target| {
        if target == CALLEE {
            summary.clone()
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
                if let Some(Call {
                    target: Some(CALLEE),
                    ..
                }) = stmt.call_mut()
                {
                    *stmt = super::call(CallKind::Invoke, &program, &summaries, Some(CALLEE), 0);
                }
            }
            vlk_ir::ir::Block {
                start: START + 0x10 * index as u64,
                stmts,
            }
        })
        .collect();
    super::count_formats(
        &program,
        &summaries,
        convention,
        &Rules::default(),
        &Default::default(),
        &mut blocks,
    );
    blocks
        .into_iter()
        .flat_map(|block| block.stmts)
        .find_map(|stmt| match stmt.kind {
            StmtKind::Call(call) if call.target == Some(CALLEE) => call.args,
            _ => None,
        })
        .expect("a call with known arguments")
}

#[test]
fn an_argument_the_callee_does_not_read_is_what_its_register_holds_for_it() {
    let registers = Convention::SysV.arguments();
    let callee = |source| {
        taking(Arguments {
            source,
            read: Some(Registers::from_iter([registers[0]])),
            ..Arguments::leading(Convention::SysV, 2, 0)
        })
    };
    let program = program(Isa::X86_64);
    let call = || bare(CallKind::Invoke, &program, Some(CALLEE));
    let other = || bare(CallKind::Invoke, &program, Some(0x3000));
    let set = |position: usize| assign(registers[position], Expr::number(8));
    let used = |position: usize| assign(3, Expr::reg(registers[position], 64));
    let second = |source, blocks| {
        let args = passed(Isa::X86_64, callee(source), blocks);
        assert_eq!(args.len(), 2);
        assert_eq!(args[0], Expr::reg(registers[0], 64));
        args[1].clone()
    };
    let (held, unset) = (Expr::reg(registers[1], 64), Expr::number(0));
    for summary in [Source::Code, Source::Declared] {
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
    assert_eq!(second(Source::Code, first()), unset);
    assert_eq!(second(Source::Declared, first()), held);
}

#[test]
fn a_general_register_keeps_its_place_where_no_float_takes_it() {
    let registers = Convention::N64.arguments();
    let floats = Convention::N64.float_arguments();
    let read = Registers::from_iter([floats[0], registers[1], registers[3]]);
    let mut arguments = Arguments::leading(Convention::N64, 4, 0).with_floats(&floats[..1]);
    arguments.read = Some(read);
    arguments.choose_places(Convention::N64, read);
    let args = passed(
        Isa::Mips64,
        taking(arguments),
        vec![vec![bare(
            CallKind::Invoke,
            &program(Isa::Mips64),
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

#[test]
fn variadic_stack_arguments_follow_the_call_kind() {
    let mut image = Image::from_code(Isa::X86_64, 0x4000, b"%d%d%d%d%d%d\0".to_vec());
    image.functions.insert(
        0x1000,
        vlk_loader::loader::Function {
            addr: 0x1000,
            size: None,
            size_estimated: false,
            name: Some("printf".to_owned()),
            aliases: Vec::new(),
            library: None,
            sources: Vec::new(),
        },
    );
    // The seventh argument is the first on the stack: at the call it
    // lies just above the stack pointer; at a jump, past the return
    // address the caller pushed.
    for (kind, expected) in [(CallKind::Invoke, 0), (CallKind::Tail, 8)] {
        let mut ir = vlk_ir::ir::FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(7, Expr::number(0x4000)),
                Stmt::from(
                    Call::to(0x1000, Convention::SysV)
                        .of_kind(kind)
                        .with_results(Isa::X86_64),
                ),
                Stmt::ret(Expr::number(0)),
            ],
        );
        // The pass names no argument a call that names none would not pass:
        // the stack's are placed where the call is lifted.
        crate::passes::format_arguments::count_variadic_arguments(&mut ir, &image);
        assert!(
            matches!(
                ir.code.blocks[0].stmts[1].call(),
                Some(Call { args: None, .. })
            ),
            "{kind:?}"
        );
        let prototype =
            vlk_prototypes::prototypes::for_image("printf", &image).expect("a format function");
        let args = crate::lift::format_call_arguments(
            &image,
            kind,
            Convention::SysV,
            prototype,
            "%d%d%d%d%d%d",
        )
        .expect("format arguments");
        assert_eq!(args.len(), 7);
        let stack = Expr::reg(4, 64);
        let wanted = Expr::load(Expr::bin(BinOp::Add, stack, Expr::number(expected)), 8);
        assert_eq!(args.last(), Some(&wanted), "{kind:?}");
    }
}

/// A format of a program that is not in UTF-8 still tells its conversions.
#[test]
fn a_format_in_another_encoding_is_read() {
    let image = Image::from_code(Isa::X86_64, 0x1000, b"caf\xe9 %d %s\0".to_vec());
    let format = super::format_string(&image, 0x1000).expect("a format");
    assert!(format.ends_with(" %d %s"), "{format}");
}

#[test]
fn a_call_changes_the_registers_its_stack_results_come_through() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/go_probe");
    let program = Program::new(crate::lift::load(&path).unwrap());
    let summaries = |target| crate::analysis::summary::summary(&program, target);
    // The first stores a constant and writes no register, the second stores its results from
    // the registers `cpuid` leaves them in.
    for (name, count) in [
        ("internal/cpu.getGOAMD64level", 1),
        ("internal/cpu.cpuid", 4),
    ] {
        let mut functions = program.image().functions.values();
        let target = functions
            .find(|function| function.name.as_deref() == Some(name))
            .expect(name)
            .addr;
        let call = super::call(CallKind::Invoke, &program, &summaries, Some(target), target);
        let results = &Convention::GoAbi0.results()[..count];
        let outputs = call.call_outputs();
        for result in results {
            assert!(call.call_clobbers().contains(*result), "{name}: {result}");
            assert!(
                outputs.iter().any(|output| output.register == *result),
                "{name}: {result}"
            );
        }
    }
}
