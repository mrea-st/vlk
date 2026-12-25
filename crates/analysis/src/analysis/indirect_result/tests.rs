use super::*;
use crate::testing::assign;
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
    ir.declaration.convention = Convention::Aapcs64;
    ir.declaration.params = vec![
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
    result_memory(ir, &memset)
}

/// What the `memset` at 0x100 writes.
fn memset(stmt: &Stmt, position: usize) -> Option<u64> {
    match &stmt.kind {
        StmtKind::Call(Call {
            target: Some(0x100),
            args: Some(args),
            ..
        }) if position == 0 => match args.get(2) {
            Some(Expr::Const(size, _)) => Some(*size),
            _ => None,
        },
        _ => None,
    }
}

/// The bytes the function at 0x1000 returns in memory, beside `others`.
fn spanned(stmts: Vec<Stmt>, others: &[(u64, FunctionIr)]) -> Option<u64> {
    let ir = function(stmts);
    let mut bodies: std::collections::BTreeMap<u64, &FunctionIr> =
        others.iter().map(|(addr, ir)| (*addr, ir)).collect();
    bodies.insert(0x1000, &ir);
    let memories = result_memories(&bodies, &memset);
    let memory = memories.get(&0x1000)?;
    (!memory.open).then_some(memory.extent)
}

/// `struct s f(void) { struct s s; init(&s); return s; }`, built in place.
#[test]
fn a_result_spans_what_a_callee_given_its_address_writes() {
    let fills = |rest: Vec<Stmt>| {
        let mut stmts = vec![store(at(reg(0), 0x20), Expr::number(1), 8)];
        stmts.extend(rest);
        stmts.push(ret());
        (0x200, function(stmts))
    };
    let given = |offset| {
        vec![
            store(reg(X8), Expr::number(1), 8),
            call(0x200, vec![at(reg(X8), offset)]),
            ret(),
        ]
    };
    assert_eq!(spanned(given(0), &[fills(Vec::new())]), Some(0x28));
    assert_eq!(spanned(given(8), &[fills(Vec::new())]), Some(0x30));
    // Nothing is known of what the callee, or one it calls, writes.
    assert_eq!(spanned(given(0), &[]), None);
    let further = fills(vec![call(0x300, vec![reg(0)])]);
    assert_eq!(spanned(given(0), &[further]), None);
    let length = vec![call(0x100, vec![reg(X8), Expr::number(0), reg(0)]), ret()];
    assert_eq!(spanned(length, &[]), None);
    // A field of the structure is not its address.
    let field = vec![
        assign(1, Expr::load(at(reg(X8), 0x10), 8)),
        call(0x300, vec![reg(1), Expr::load(at(reg(X8), 0x18), 8)]),
        ret(),
    ];
    assert_eq!(spanned(field, &[]), Some(0x20));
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
    assert_eq!(memory.passed, Vec::new());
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

#[test]
fn a_callee_given_the_address_for_its_own_result_does_not_return_it() {
    let given = |args: Vec<Expr>| {
        let mut called = call(0x200, args);
        if let StmtKind::Call(Call { outputs, .. }) = &mut called.kind {
            outputs.push(vlk_ir::ir::CallOutput {
                register: 0,
                dest: RegRef {
                    index: 0,
                    width: 64,
                },
            });
        }
        let mut ir = function(vec![called, Stmt::ret(reg(0))]);
        ir.callee_mut(0x200).result_address = true;
        memory(&ir).map(|memory| memory.passed)
    };
    assert_eq!(given(vec![reg(0), reg(X8)]), Some(vec![(0x200, 1, 0)]));
    // One given it as an argument too may return it.
    assert_eq!(given(vec![reg(X8), reg(X8)]), None);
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
fn a_result_has_the_room_its_caller_leaves_below_the_saved_registers() {
    let place = |offset: i64| at(reg(SP), offset as u64);
    let room = |rest: Vec<Stmt>| {
        let mut stmts = vec![call(0x300, vec![reg(0), place(-0x40)])];
        stmts.extend(rest);
        stmts.push(ret());
        let mut ir = FunctionIr::single_block(Isa::AArch64, stmts);
        ir.declaration.convention = Convention::Aapcs64;
        ir.frame.saved_slots = vec![-0x8, -0x10];
        let calls = |stmt: &Stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Call(Call {
                    target: Some(0x300),
                    ..
                })
            )
        };
        result_room(&ir, &calls)
    };
    assert_eq!(room(Vec::new()), Some(0x30));
    assert_eq!(room(vec![store(place(-0x48), reg(0), 8)]), Some(0x30));
    let read = assign(1, Expr::load(place(-0x20), 8));
    assert_eq!(room(vec![read]), Some(0x30));
    // Either another object, or a field of the result.
    assert_eq!(room(vec![store(place(-0x20), reg(0), 8)]), None);
    assert_eq!(room(vec![call(0x400, vec![place(-0x20)])]), None);
    let element = Expr::bin(BinOp::Add, place(-0x40), reg(1));
    assert_eq!(room(vec![store(element, reg(0), 8)]), None);
}

#[test]
fn a_structure_returned_in_memory_spans_more_than_registers_hold() {
    assert_eq!(returned_size(9, 8), 24);
    assert_eq!(returned_size(16, 8), 24);
    assert_eq!(returned_size(16, 1), 17);
    assert_eq!(returned_size(0x1c, 8), 0x20);
}
