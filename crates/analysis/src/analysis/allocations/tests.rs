use super::*;
use crate::testing::{assign, function};
use vlk_ir::ir::Call;
use vlk_types::types::{CallKind, Convention};

const X0: RegisterIndex = 0;
const X1: RegisterIndex = 1;
const X9: RegisterIndex = 9;
const X10: RegisterIndex = 10;
const FP: RegisterIndex = 29;
const SP: RegisterIndex = 31;

fn reg(index: RegisterIndex) -> Expr {
    Expr::reg(index, 64)
}

fn at(base: RegisterIndex, offset: i64) -> Expr {
    Expr::bin(BinOp::Add, reg(base), Expr::number(offset as u64))
}

fn less(base: RegisterIndex, by: RegisterIndex) -> Expr {
    Expr::bin(BinOp::Sub, reg(base), reg(by))
}

fn rounded(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(-16i64 as u64))
}

fn call() -> Stmt {
    Stmt::from(Call::new(CallKind::Invoke, Convention::Aapcs64))
}

/// A frame of 32 bytes with a frame pointer, `code`, and the return.
fn framed(code: Vec<Stmt>) -> FunctionIr {
    let mut stmts = vec![
        assign(SP, at(SP, -32)),
        Stmt::store(reg(SP), reg(FP), 8),
        assign(FP, reg(SP)),
        assign(X1, rounded(at(X0, 15))),
    ];
    stmts.extend(code);
    stmts.extend([
        assign(SP, reg(FP)),
        assign(FP, Expr::load(reg(SP), 8)),
        assign(SP, at(SP, 32)),
        Stmt::ret(reg(X0)),
    ]);
    function(Isa::AArch64, vec![stmts])
}

/// The sizes and registers of the memory that `ir` allocates. A size kept in a register of
/// its own is what that was set to.
fn allocated(ir: &FunctionIr) -> Vec<(Expr, RegisterIndex)> {
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let size = |size: &Expr| match size {
        Expr::Reg { index, .. } if *index >= vlk_ir::ir::VARIABLE_BASE => {
            let mut values = stmts().filter_map(set_register);
            let (_, value) = values.find(|(register, _)| register == index).unwrap();
            value.clone()
        }
        _ => crate::passes::simplify::algebraic(size.clone()),
    };
    stmts()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Machine {
                instruction: MachineInstruction::Allocate,
                inputs,
                outputs,
                ..
            } => Some((size(&inputs[0]), outputs[0].index)),
            _ => None,
        })
        .collect()
}

fn unchanged(mut ir: FunctionIr) -> bool {
    let before = format!("{:?}", ir.code.blocks);
    recover(&mut ir);
    format!("{:?}", ir.code.blocks) == before
}

#[test]
fn memory_taken_from_the_stack_is_a_value_of_its_own() {
    let mut ir = framed(vec![assign(SP, less(SP, X1)), assign(X0, reg(SP)), call()]);
    recover(&mut ir);
    let [(size, memory)] = &allocated(&ir)[..] else {
        panic!("{:?}", ir.code.blocks);
    };
    assert_eq!(*size, reg(X1));
    assert_eq!(ir.code.blocks[0].stmts[5], assign(X0, reg(*memory)));
}

#[test]
fn the_new_stack_pointer_may_be_computed_in_another_register() {
    let mut ir = framed(vec![
        assign(X9, less(SP, X1)),
        assign(SP, reg(X9)),
        assign(X0, reg(X9)),
        call(),
    ]);
    recover(&mut ir);
    let [(size, memory)] = &allocated(&ir)[..] else {
        panic!("{:?}", ir.code.blocks);
    };
    assert_eq!(*size, reg(X1));
    let stmts = &ir.code.blocks[0].stmts;
    assert!(stmts.contains(&assign(X9, reg(*memory))), "{stmts:?}");
}

#[test]
fn the_new_stack_pointer_may_be_kept_before_it_is_set() {
    let mut ir = framed(vec![
        assign(X9, less(SP, X1)),
        Stmt::store(at(FP, 16), reg(X9), 8),
        assign(SP, reg(X9)),
        assign(X0, reg(X9)),
        call(),
    ]);
    recover(&mut ir);
    let [(_, memory)] = &allocated(&ir)[..] else {
        panic!("{:?}", ir.code.blocks);
    };
    let stmts = &ir.code.blocks[0].stmts;
    let set = stmts
        .iter()
        .position(|stmt| *stmt == assign(X9, reg(*memory)));
    let stored = Stmt::store(at(FP, 16), reg(X9), 8);
    assert!(set.is_some_and(|set| stmts[set + 1] == stored), "{stmts:?}");
}

#[test]
fn arguments_of_calls_lie_below_the_memory() {
    let mut ir = framed(vec![
        assign(SP, less(SP, X1)),
        assign(X0, at(SP, 16)),
        Stmt::store(at(SP, 8), reg(X1), 8),
        Stmt::store(at(SP, 24), reg(X1), 8),
        call(),
    ]);
    recover(&mut ir);
    let [(_, memory)] = &allocated(&ir)[..] else {
        panic!("{:?}", ir.code.blocks);
    };
    let stmts = &ir.code.blocks[0].stmts;
    assert_eq!(stmts[5], assign(X0, reg(*memory)));
    assert_eq!(stmts[6], Stmt::store(at(SP, 8), reg(X1), 8));
    assert_eq!(stmts[7], Stmt::store(at(*memory, 8), reg(X1), 8));
}

#[test]
fn a_function_stays_as_it_is_where_the_memory_is_not_known() {
    // Two values taken from the stack pointer that no one start explains.
    assert!(unchanged(framed(vec![
        assign(SP, less(SP, X1)),
        assign(X0, reg(SP)),
        Stmt::store(at(FP, 16), at(SP, 32), 8),
        call(),
    ])));
    // Nothing uses the memory.
    assert!(unchanged(framed(vec![assign(SP, less(SP, X1)), call()])));
    // The stack pointer of another stack.
    assert!(unchanged(framed(vec![assign(SP, reg(X1)), call()])));
}

#[test]
fn only_one_of_two_ways_may_take_memory() {
    let mut first = vec![
        assign(SP, at(SP, -32)),
        Stmt::store(reg(SP), reg(FP), 8),
        assign(FP, reg(SP)),
        Stmt::brif(Cond::Eq, reg(X0), Expr::number(0), 0x20),
    ];
    let takes = vec![assign(SP, less(SP, X1)), assign(X0, reg(SP))];
    // An argument pushed for a call that both ways lead to.
    let pushes = vec![
        assign(SP, at(SP, -16)),
        Stmt::store(reg(SP), reg(X1), 8),
        call(),
        assign(SP, reg(FP)),
        assign(FP, Expr::load(reg(SP), 8)),
        assign(SP, at(SP, 32)),
        Stmt::ret(reg(X0)),
    ];
    let code = vec![first.clone(), takes.clone(), pushes.clone()];
    let mut ir = function(Isa::AArch64, code);
    recover(&mut ir);
    assert_eq!(allocated(&ir).len(), 1, "{:?}", ir.code.blocks);

    // What lies at the stack pointer is of either memory where both ways take some.
    first[3] = Stmt::brif(Cond::Eq, reg(X0), Expr::number(0), 0x20);
    let mut other = takes.clone();
    other[0] = assign(SP, less(SP, X9));
    let mut takes = takes;
    takes.push(Stmt::branch(0x30));
    let mut reads = pushes;
    reads.insert(0, assign(X1, reg(SP)));
    let code = vec![first, takes, other, reads];
    assert!(unchanged(function(Isa::AArch64, code)));
}

#[test]
fn the_stack_pointer_may_be_restored_from_where_it_was_saved() {
    let restored = |saved: Expr| {
        let mut ir = framed(vec![
            Stmt::store(at(FP, 16), saved, 8),
            assign(SP, less(SP, X1)),
            assign(X0, reg(SP)),
            call(),
            assign(X9, Expr::load(at(FP, 16), 8)),
            assign(SP, reg(X9)),
            Stmt::store(reg(SP), reg(X1), 8),
        ]);
        recover(&mut ir);
        allocated(&ir).len()
    };
    assert_eq!(restored(reg(SP)), 1);
    assert_eq!(restored(reg(X1)), 0);
}

#[test]
fn a_save_goes_with_a_load_of_it_that_nothing_reads() {
    let saves = |after: Vec<Stmt>| {
        let mut code = vec![
            Stmt::store(at(FP, 16), reg(SP), 8),
            assign(SP, less(SP, X1)),
            assign(X0, reg(SP)),
            call(),
            assign(X9, Expr::load(at(FP, 16), 8)),
            assign(SP, reg(X9)),
            assign(X10, Expr::load(at(FP, 16), 8)),
        ];
        code.extend(after);
        let mut ir = framed(code);
        recover(&mut ir);
        assert_eq!(allocated(&ir).len(), 1);
        let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        stmts
            .filter(|stmt| matches!(stmt.kind, StmtKind::Store { .. }))
            .count()
    };
    let unread = saves(vec![assign(X10, reg(X1))]);
    let read = saves(vec![assign(X0, reg(X10))]);
    assert_eq!(read, unread + 1);
}

#[test]
fn memory_taken_page_by_page_is_taken_at_once() {
    let compared = |cond, to| Stmt::brif(cond, reg(SP), reg(X9), to);
    let lowered = |last| {
        vec![
            assign(SP, at(SP, -4096)),
            assign(X10, Expr::load(at(SP, 1024), 8)),
            Stmt::store(at(SP, 1024), reg(X10), 8),
            last,
        ]
    };
    let mut first = framed(vec![assign(X9, less(SP, X1))])
        .code
        .blocks
        .remove(0)
        .stmts;
    let rest = first.split_off(5);
    let mut last = vec![assign(X0, reg(SP)), call()];
    last.extend(rest);
    // Touched by storing zero, and less than a page after the loop.
    let clear = |by| Stmt::store(at(SP, by), Expr::number(0), 8);
    let mut cleared = first.clone();
    cleared.push(compared(Cond::Eq, 0x20));
    let looped = vec![
        assign(SP, at(SP, -4096)),
        clear(1024),
        compared(Cond::Ne, 0x10),
    ];
    let left = vec![
        assign(SP, less(SP, X1)),
        clear(0),
        Stmt::brif(Cond::Cs, reg(X1), Expr::number(1024), 0x40),
    ];
    let far = vec![clear(1024), Stmt::branch(0x30)];
    let mut ir = function(Isa::AArch64, vec![cleared, looped, left, last.clone(), far]);
    recover(&mut ir);
    assert_eq!(allocated(&ir).len(), 1, "{:?}", ir.code.blocks);
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    assert!(!stmts.any(|stmt| clears(stmt, SP).is_some()));

    let mut repeats = first.clone();
    repeats.push(compared(Cond::Eq, 0x20));
    let repeats = vec![repeats, lowered(compared(Cond::Ne, 0x10)), last.clone()];
    let starts = vec![
        first,
        vec![compared(Cond::Eq, 0x30)],
        lowered(Stmt::branch(0x10)),
        last,
    ];
    for code in [repeats, starts] {
        let mut ir = function(Isa::AArch64, code);
        recover(&mut ir);
        let [(size, memory)] = &allocated(&ir)[..] else {
            panic!("{:?}", ir.code.blocks);
        };
        assert_eq!(*size, reg(X1));
        let last = ir.code.blocks.last().unwrap();
        assert_eq!(last.stmts[0], assign(X0, reg(*memory)));
    }
}

#[test]
fn a_stack_pointer_restored_in_a_loop_is_where_it_was_saved() {
    let first = framed(vec![]).code.blocks.remove(0).stmts;
    let (before, after) = first.split_at(4);
    let restore = || assign(SP, Expr::load(at(FP, 16), 8));
    let mut ir = function(
        Isa::AArch64,
        vec![
            [before, &[Stmt::store(at(FP, 16), reg(SP), 8)]].concat(),
            vec![Stmt::brif(Cond::Eq, reg(X1), Expr::number(0), 0x30)],
            vec![
                assign(SP, at(SP, -64)),
                assign(X0, reg(SP)),
                call(),
                assign(X1, at(X1, -1)),
                restore(),
                Stmt::branch(0x10),
            ],
            [&[restore(), assign(X0, reg(SP))], after].concat(),
        ],
    );
    recover(&mut ir);
    let blocks = &ir.code.blocks;
    assert_eq!(blocks[0].stmts.len(), 4);
    assert_eq!(blocks[2].stmts[4], assign(SP, at(SP, 64)));
    assert_eq!(blocks[3].stmts[0], assign(SP, reg(SP)));
}

#[test]
fn memory_below_a_rounded_frame_is_rounded_too() {
    let mut code = framed(vec![
        assign(
            SP,
            Expr::bin(BinOp::And, at(SP, -128), Expr::number(-64i64 as u64)),
        ),
        assign(X10, reg(SP)),
        assign(X9, less(SP, X1)),
        assign(
            X9,
            Expr::bin(BinOp::And, reg(X9), Expr::number(-64i64 as u64)),
        ),
        assign(SP, reg(X9)),
        assign(X0, reg(X9)),
        call(),
        assign(X0, reg(X10)),
        call(),
    ]);
    crate::analysis::realigned::choose_alignment(&mut code);
    assert_eq!(
        code.frame.entry_alignment.map(|entry| entry.modulus),
        Some(64)
    );
    recover(&mut code);
    let up = |value| Expr::bin(BinOp::And, value, Expr::number(-64i64 as u64));
    let kept = Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64);
    let size = up(Expr::bin(BinOp::Add, kept, Expr::number(63)));
    let sizes: Vec<Expr> = allocated(&code).into_iter().map(|(size, _)| size).collect();
    assert_eq!(sizes, [size], "{:?}", code.code.blocks);
}

#[test]
fn a_block_may_end_with_the_touch_of_a_page() {
    let mut ir = framed(vec![assign(SP, less(SP, X1)), assign(X0, reg(SP)), call()]);
    let rest = ir.code.blocks[0].stmts.split_off(5);
    ir.code.blocks[0].stmts.extend([
        assign(X10, Expr::load(reg(SP), 8)),
        assign(X9, reg(X10)),
        Stmt::store(reg(SP), reg(X10), 8),
    ]);
    let first = ir.code.blocks.remove(0).stmts;
    let mut ir = function(Isa::AArch64, vec![first, rest]);
    recover(&mut ir);
    assert_eq!(allocated(&ir).len(), 1, "{:?}", ir.code.blocks);
}
