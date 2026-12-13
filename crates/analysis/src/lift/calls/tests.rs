use super::{Calls, bare};
use crate::lift::call_through_as;
use crate::lift::constants::{Known, Rules};
use vlk_arch::arch::mips32::{FP, GP, SP};
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, RegRef, Stmt, Table};
use vlk_loader::loader::{Image, Summary};
use vlk_types::types::{CallKind, Convention};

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
fn a_bare_call_takes_its_arguments_from_the_callee() {
    let image = image(Isa::X86_64);
    let summary = Summary {
        arity: Some(2),
        ..Summary::default()
    };
    let mut stmts = vec![bare(CallKind::Invoke, &image, Some(CALLEE))];
    assert!(!settle(&image, Rules::default(), summary, &mut stmts));
    let [
        Stmt::Call {
            target: Some(CALLEE),
            args: Some(args),
            via: None,
            ..
        },
    ] = stmts.as_slice()
    else {
        panic!("{stmts:?}");
    };
    assert_eq!(args.len(), 2);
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
fn a_call_that_does_not_return_ends_the_block() {
    let image = image(Isa::X86_64);
    let summary = Summary {
        noreturn: true,
        ..Summary::default()
    };
    let mut stmts = vec![
        bare(CallKind::Invoke, &image, Some(CALLEE)),
        assign(5, Expr::Const(0)),
    ];
    assert!(settle(&image, Rules::default(), summary, &mut stmts));
    assert!(
        matches!(stmts.as_slice(), [Stmt::Call { .. }, Stmt::Trap { .. }]),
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
    assert_eq!(stmts.len(), 4, "{stmts:?}");
    assert!(
        matches!(
            &stmts[3],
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
fn a_call_through_an_import_slot_names_the_slot() {
    let mut image = image(Isa::Mips32);
    let slot = 0x3000;
    image.imports.insert(slot, "puts".to_owned());
    let mut stmts = vec![
        assign(GP, Expr::Const(slot - 8)),
        assign(
            T9,
            Expr::bin(
                BinOp::And,
                Expr::Load {
                    addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(GP, 32), Expr::Const(8))),
                    width: 4,
                    signed: false,
                },
                Expr::Const(0xffff_ffff),
            ),
        ),
        call_through_as(CallKind::Invoke, &image, Expr::reg(T9, 32), Convention::O32),
    ];
    settle(&image, mips(), Summary::default(), &mut stmts);
    let Stmt::Call {
        target: None,
        through: Some(Expr::Load { addr, width: 4, .. }),
        ..
    } = &stmts[2]
    else {
        panic!("{stmts:?}");
    };
    assert_eq!(**addr, Expr::Const(slot));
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
    super::guess_stack_arguments(Isa::I386, &mut blocks);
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
