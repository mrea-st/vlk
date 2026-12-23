use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, RegRef};
use vlk_types::types::{CType, CallKind, Convention, Param};

const X8: u16 = 8;
const X19: u16 = 19;
const SP: u16 = vlk_arch::arch::aarch64::SP;

fn reg(index: u16) -> Expr {
    Expr::reg(index, 64)
}

fn at(base: Expr, offset: u64) -> Expr {
    Expr::bin(BinOp::Add, base, Expr::number(offset))
}

fn store(addr: Expr, value: Expr, width: u8) -> Stmt {
    Stmt::store(addr, value, width)
}

fn assign(dest: u16, value: Expr) -> Stmt {
    Stmt::assign(
        RegRef {
            index: dest,
            width: 64,
        },
        value,
    )
}

fn call(target: u64, args: Vec<Expr>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(target),
            args: Some(args),
            ..Call::new(CallKind::Invoke, Convention::Aapcs64)
        }),
    }
}

fn ret() -> Stmt {
    Stmt::ret(Expr::number(0))
}

/// A function taking a pointer in x0 and the result address in x8.
fn function(stmts: Vec<Stmt>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
    ir.convention = Convention::Aapcs64;
    ir.params = vec![
        Param {
            index: 0,
            name: "a0".to_owned(),
            ty: CType::U64,
        },
        Param {
            index: X8,
            name: "a1".to_owned(),
            ty: CType::U64,
        },
    ];
    ir
}

fn memory(ir: &FunctionIr) -> Option<ResultMemory> {
    let memset = |stmt: &Stmt, position: usize| match &stmt.kind {
        StmtKind::Call(Call {
            target: Some(0x100),
            args: Some(args),
            ..
        }) if position == 0 => match args.get(2) {
            Some(Expr::Const(size, _)) => Some(*size),
            _ => None,
        },
        _ => None,
    };
    result_memory(ir, &memset)
}

#[test]
fn result_memory_spans_the_writes_through_the_address() {
    let ir = function(vec![
        store(reg(X8), Expr::number(1), 8),
        store(at(reg(X8), 0x10), Expr::number(2), 4),
        ret(),
    ]);
    assert_eq!(memory(&ir).map(|memory| memory.extent), Some(0x14));
}

#[test]
fn an_address_stored_to_memory_outlives_the_call() {
    let ir = function(vec![
        assign(X19, at(reg(X8), 8)),
        store(Expr::number(0x1000), reg(X19), 8),
        ret(),
    ]);
    assert_eq!(memory(&ir), None);
}

#[test]
fn an_address_kept_in_the_frame_does_not_outlive_the_call() {
    let slot = || at(reg(SP), 0xffff_ffff_ffff_fff0);
    let loaded = || Expr::Load {
        addr: Box::new(slot()),
        width: 8,
        signed: false,
    };
    let spilled = |rest: Vec<Stmt>| {
        let mut stmts = vec![store(slot(), reg(X8), 8)];
        stmts.extend(rest);
        stmts.push(ret());
        memory(&function(stmts)).map(|memory| memory.extent)
    };
    assert_eq!(
        spilled(vec![
            assign(X19, loaded()),
            store(at(reg(X19), 0x10), Expr::number(2), 4),
        ]),
        Some(0x14)
    );
    assert_eq!(
        spilled(vec![store(Expr::number(0x1000), loaded(), 8)]),
        None
    );
}

#[test]
fn an_address_returned_outlives_the_call() {
    let ir = function(vec![store(reg(X8), Expr::number(1), 8), Stmt::ret(reg(X8))]);
    assert_eq!(memory(&ir), None);
}

#[test]
fn an_address_passed_to_memset_spans_what_it_fills() {
    let ir = function(vec![
        call(0x100, vec![reg(X8), Expr::number(0), Expr::number(9)]),
        ret(),
    ]);
    let memory = memory(&ir).expect("a call may take the address");
    assert_eq!(memory.extent, 9);
    assert_eq!(memory.passed, vec![(0x100, 0, 0)]);
}

#[test]
fn a_call_result_given_the_address_may_be_it() {
    let mut called = call(0x100, vec![reg(X8), Expr::number(0), Expr::number(9)]);
    if let StmtKind::Call(Call { outputs, .. }) = &mut called.kind {
        outputs.push(vlk_ir::ir::CallOutput {
            register: 0,
            dest: RegRef {
                index: 0,
                width: 64,
            },
        });
    }
    let ir = function(vec![called, Stmt::ret(reg(0))]);
    assert_eq!(memory(&ir), None);
}

/// A call of unknown arguments, whose result the function returns, after the
/// address has moved to `kept`.
fn returned_from_a_call_of_unknown_arguments(kept: u16) -> FunctionIr {
    let mut called = call(0x200, Vec::new());
    if let StmtKind::Call(Call { args, outputs, .. }) = &mut called.kind {
        *args = None;
        outputs.push(vlk_ir::ir::CallOutput {
            register: 0,
            dest: RegRef {
                index: 0,
                width: 64,
            },
        });
    }
    function(vec![
        assign(kept, reg(X8)),
        assign(X8, Expr::number(0)),
        called,
        store(Expr::number(0x1000), reg(0), 8),
        ret(),
    ])
}

#[test]
fn a_call_of_unknown_arguments_may_return_the_address_only_from_an_argument_register() {
    assert!(memory(&returned_from_a_call_of_unknown_arguments(X19)).is_some());
    assert_eq!(memory(&returned_from_a_call_of_unknown_arguments(1)), None);
}

#[test]
fn an_address_passed_on_as_a_callees_result_is_recorded() {
    let ir = function(vec![call(0x200, vec![reg(0), reg(X8)]), ret()]);
    assert_eq!(
        memory(&ir).map(|memory| memory.passed),
        Some(vec![(0x200, 1, 0)])
    );
}

#[test]
fn x8_a_callee_clobbers_is_no_longer_the_address() {
    let ir = function(vec![
        store(reg(X8), Expr::number(1), 8),
        call(0x200, vec![reg(0)]),
        store(at(reg(X8), 0x20), Expr::number(2), 8),
        ret(),
    ]);
    assert_eq!(memory(&ir).map(|memory| memory.extent), Some(8));
}

#[test]
fn an_address_kept_in_a_preserved_register_survives_calls() {
    let ir = function(vec![
        assign(X19, reg(X8)),
        call(0x200, vec![reg(0)]),
        store(at(reg(X19), 0x18), Expr::number(2), 8),
        ret(),
    ]);
    assert_eq!(memory(&ir).map(|memory| memory.extent), Some(0x20));
}

#[test]
fn a_caller_reads_of_result_bytes_it_never_writes_count() {
    // The callee writes eight bytes; the caller reads a field past them that
    // it never writes itself, and a frame word it does write beyond.
    let buffer = at(reg(SP), (-0x40i64) as u64);
    let ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            store(at(reg(SP), (-0x10i64) as u64), Expr::number(5), 8),
            call(0x300, vec![reg(0), buffer]),
            assign(
                1,
                Expr::Load {
                    addr: Box::new(at(reg(SP), (-0x38i64) as u64)),
                    width: 8,
                    signed: false,
                },
            ),
            assign(
                2,
                Expr::Load {
                    addr: Box::new(at(reg(SP), (-0x10i64) as u64)),
                    width: 8,
                    signed: false,
                },
            ),
            ret(),
        ],
    );
    let calls = |stmt: &Stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Call(Call {
                target: Some(0x300),
                ..
            })
        )
    };
    assert_eq!(result_reads(&ir, &calls, 8), 0x10);
}

#[test]
fn a_structure_returned_in_memory_spans_more_than_registers_hold() {
    assert_eq!(returned_size(9, 8), 24);
    assert_eq!(returned_size(16, 8), 24);
    assert_eq!(returned_size(16, 1), 17);
    assert_eq!(returned_size(0x1c, 8), 0x20);
}
