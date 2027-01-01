use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Cond};
use vlk_types::types::Convention;

use crate::passes::va_list::tests::{
    AREA_AT, LIST, LIST_AT, branch, field, function, give, jump, memory, plus, put, read, same,
    set, value, variable,
};
use vlk_base::target::Isa;

const COUNTED: RegisterIndex = 9;

fn classes() -> Vec<List> {
    [false, true]
        .map(|floating| List {
            floating,
            pair: false,
            layout: Convention::SysV.variadic().expect("a list"),
            base: 0,
            sp: LIST,
            named: 1,
            named_floats: 0,
        })
        .into()
}

fn recover(ir: &mut FunctionIr, classes: &[List], fresh: &mut FxHashSet<RegisterIndex>) -> bool {
    let frame = Frame::new(&classes[..1], &[], ir.big_endian);
    let found = super::recover(ir, &[classes.to_vec()], &frame, fresh);
    found.map(|found| *ir = found).is_some()
}

fn low(expr: Expr) -> Expr {
    Expr::bin(BinOp::And, expr, Expr::number(0xffff_ffff))
}

/// A loop that adds up products of two integers. The first read of a turn
/// goes on to the stack read of the second where it leaves no register; the
/// second moves the stack pointer by `step`, and the loop returns `result`.
fn pairs(step: i64, result: Expr) -> FunctionIr {
    let next = |by| low(plus(low(value(1, 8)), by));
    function(
        Isa::X86_64,
        false,
        vec![
            vec![
                set(1, 8, read(field(0), 4)),
                set(2, 8, read(field(16), 8)),
                set(3, 8, Expr::number(0)),
                set(4, 8, read(field(8), 8)),
                jump(4),
            ],
            vec![
                set(5, 8, plus(value(4, 8), 8)),
                put(field(8), value(5, 8), 8),
                set(6, 8, read(value(4, 8), 4)),
                set(4, 8, value(5, 8)),
            ],
            vec![
                set(7, 8, value(4, 8)),
                set(4, 8, plus(value(4, 8), step)),
                put(field(8), value(4, 8), 8),
            ],
            vec![
                set(
                    3,
                    8,
                    low(Expr::bin(
                        BinOp::Add,
                        low(value(3, 8)),
                        Expr::bin(BinOp::Mul, low(value(6, 8)), read(value(7, 8), 4)),
                    )),
                ),
                set(COUNTED, 8, plus(value(COUNTED, 8), -1)),
                branch(Cond::Eq, value(COUNTED, 8), 0, 8),
            ],
            vec![branch(Cond::Cs, low(value(1, 8)), 0x29, 1)],
            vec![
                set(8, 8, next(8)),
                put(field(0), value(8, 8), 4),
                set(
                    6,
                    8,
                    read(Expr::bin(BinOp::Add, value(2, 8), low(value(1, 8))), 4),
                ),
                branch(Cond::Hi, low(value(1, 8)), 0x20, 7),
            ],
            vec![
                set(7, 8, Expr::bin(BinOp::Add, low(value(8, 8)), value(2, 8))),
                set(1, 8, next(16)),
                put(field(0), value(1, 8), 4),
                jump(3),
            ],
            vec![set(1, 8, low(value(8, 8))), jump(2)],
            vec![give(result)],
        ],
    )
}

#[test]
fn two_reads_whose_ways_share_blocks_are_replaced_together() {
    let original = pairs(8, value(3, 8));
    let mut recovered = original.clone();
    assert!(recover(
        &mut recovered,
        &classes(),
        &mut (0..16).map(variable).collect()
    ));
    let reads = recovered
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Machine { .. }))
        .count();
    assert_eq!(reads, 2, "{}", recovered.render());
    vlk_ir::ir::va_list::expand(&mut recovered.code.blocks, false);
    let states: Vec<_> = (8..=48)
        .step_by(8)
        .flat_map(|taken| (1..=4).map(move |turns| (taken, turns)))
        .map(|(taken, turns)| {
            let words = [
                (LIST_AT, taken | 48 << 32),
                (LIST_AT + 8, AREA_AT + 0x80),
                (LIST_AT + 16, AREA_AT),
            ];
            (memory(&words), vec![(variable(COUNTED), turns)])
        })
        .collect();
    same(&original, &recovered, &states);
}

#[test]
fn a_loop_entered_with_a_known_count_is_replaced_whole() {
    let original = function(
        Isa::X86_64,
        false,
        vec![
            vec![
                put(field(0), Expr::number(8), 4),
                set(1, 8, read(field(0), 4)),
                set(2, 8, read(field(16), 8)),
                set(3, 8, Expr::number(0)),
                set(4, 8, read(field(8), 8)),
            ],
            vec![branch(Cond::Cs, low(value(1, 8)), 0x30, 3)],
            vec![
                set(7, 8, Expr::bin(BinOp::Add, value(2, 8), low(value(1, 8)))),
                set(1, 8, low(plus(low(value(1, 8)), 8))),
                put(field(0), value(1, 8), 4),
                jump(4),
            ],
            vec![
                set(7, 8, value(4, 8)),
                set(4, 8, plus(value(4, 8), 8)),
                put(field(8), value(4, 8), 8),
            ],
            vec![
                set(
                    3,
                    8,
                    low(Expr::bin(
                        BinOp::Add,
                        low(value(3, 8)),
                        read(value(7, 8), 4),
                    )),
                ),
                set(COUNTED, 8, plus(value(COUNTED, 8), -1)),
                branch(Cond::Ne, value(COUNTED, 8), 0, 1),
            ],
            vec![give(value(3, 8))],
        ],
    );
    let mut recovered = original.clone();
    let mut fresh = (0..16).map(variable).collect();
    assert!(recover(&mut recovered, &classes(), &mut fresh));
    let cfg = Cfg::of(&recovered);
    let reads: Vec<bool> = recovered
        .code
        .blocks
        .iter()
        .zip(cfg.loops())
        .flat_map(|(block, within)| block.stmts.iter().map(move |stmt| (stmt, within)))
        .filter(|(stmt, _)| matches!(&stmt.kind, StmtKind::Machine { .. }))
        .map(|(_, within)| within.is_some())
        .collect();
    assert_eq!(reads, [true], "{}", recovered.render());
    vlk_ir::ir::va_list::expand(&mut recovered.code.blocks, false);
    let words = [
        (LIST_AT, 48 << 32),
        (LIST_AT + 8, AREA_AT + 0x80),
        (LIST_AT + 16, AREA_AT),
    ];
    let states: Vec<_> = (1..=8)
        .map(|turns| (memory(&words), vec![(variable(COUNTED), turns)]))
        .collect();
    same(&original, &recovered, &states);
}

#[test]
fn a_turn_that_leaves_something_else_stays() {
    // A list moved too far, and a count read after the loop.
    for ir in [pairs(16, value(3, 8)), pairs(8, value(1, 8))] {
        let mut same = ir.clone();
        assert!(!recover(
            &mut same,
            &classes(),
            &mut (0..16).map(variable).collect()
        ));
        assert_eq!(same.render(), ir.render());
    }
}

#[test]
fn places_are_set_after_the_last_read_of_what_they_held() {
    let (one, two) = (Place::Register(variable(1)), Place::Register(variable(2)));
    let sum = |register| plus(value(register, 8), 1);
    let order = |values| -> Option<Vec<Place>> {
        let ordered = in_order(values, LIST)?;
        Some(ordered.into_iter().map(|(place, _)| place).collect())
    };
    assert_eq!(
        order(vec![(one, sum(1)), (two, sum(1))]),
        Some(vec![two, one])
    );
    assert_eq!(order(vec![(one, sum(2)), (two, sum(1))]), None);
    let slot = Place::Slot(0x40, 4);
    let held = || read(field(0x40), 4);
    assert_eq!(
        order(vec![(slot, plus(held(), 1)), (one, held())]),
        Some(vec![one, slot])
    );
    assert_eq!(order(vec![(slot, sum(1)), (one, held())]), None);
}

/// The argument added to a sum in the frame by the statement that reads it,
/// as unoptimized code does.
#[test]
fn an_argument_added_to_a_slot_as_it_is_read_is_taken() {
    let sum = field(0x40);
    let original = function(
        Isa::X86_64,
        false,
        vec![
            vec![
                set(1, 8, read(field(0), 4)),
                branch(Cond::Hi, value(1, 4), 0x28, 2),
            ],
            vec![
                set(
                    2,
                    8,
                    Expr::bin(BinOp::Add, read(field(16), 8), low(value(1, 8))),
                ),
                put(field(0), plus(value(1, 8), 8), 4),
                jump(3),
            ],
            vec![
                set(2, 8, read(field(8), 8)),
                put(field(8), plus(value(2, 8), 8), 8),
            ],
            vec![
                put(
                    sum.clone(),
                    Expr::bin(BinOp::Add, read(sum.clone(), 4), read(value(2, 8), 4)),
                    4,
                ),
                give(read(sum, 4)),
            ],
        ],
    );
    let mut recovered = original.clone();
    assert!(recover(
        &mut recovered,
        &classes(),
        &mut (0..16).map(variable).collect()
    ));
    vlk_ir::ir::va_list::expand(&mut recovered.code.blocks, false);
    let states: Vec<_> = (8..=48)
        .step_by(8)
        .map(|taken| {
            let mut memory = memory(&[
                (LIST_AT, taken | 48 << 32),
                (LIST_AT + 8, AREA_AT + 0x80),
                (LIST_AT + 16, AREA_AT),
            ]);
            memory.push((LIST_AT + 0x40, 5));
            (memory, Vec::new())
        })
        .collect();
    same(&original, &recovered, &states);
}

/// Each statement reads the last value twice, so that written out it doubles.
#[test]
fn an_argument_is_taken_before_a_value_too_large_to_write_out() {
    let mixed = |of: Expr| {
        let shifted = Expr::bin(BinOp::Shr, of.clone(), Expr::number(1));
        Expr::bin(BinOp::Xor, of, shifted)
    };
    let mut stmts = vec![
        put(field(0), Expr::number(8), 4),
        set(2, 8, plus(read(field(16), 8), 8)),
        put(field(0), Expr::number(16), 4),
        set(3, 8, read(value(2, 8), 8)),
    ];
    stmts.extend((0..64).map(|_| set(3, 8, mixed(value(3, 8)))));
    stmts.push(give(value(3, 8)));
    let original = function(Isa::X86_64, false, vec![stmts]);
    let mut recovered = original.clone();
    let mut fresh = (0..16).map(variable).collect();
    assert!(recover(&mut recovered, &classes(), &mut fresh));
    vlk_ir::ir::va_list::expand(&mut recovered.code.blocks, false);
    let words = [
        (LIST_AT, 48 << 32),
        (LIST_AT + 8, AREA_AT + 0x80),
        (LIST_AT + 16, AREA_AT),
    ];
    same(&original, &recovered, &[(memory(&words), Vec::new())]);
}

/// With no register left, an integer and a double are found at the same places: arguments
/// that cannot be taken together are not tried as every mix of the two.
#[test]
fn arguments_on_the_stack_are_tried_as_one_class() {
    let mut stmts = vec![
        put(field(0), Expr::number(48), 4),
        put(field(4), Expr::number(176), 4),
        set(1, 8, read(field(8), 8)),
        set(3, 8, Expr::number(0)),
    ];
    for _ in 0..24 {
        stmts.extend([
            set(2, 8, read(field(8), 8)),
            put(field(8), plus(value(2, 8), 8), 8),
            set(
                3,
                8,
                Expr::bin(BinOp::Add, value(3, 8), read(value(2, 8), 8)),
            ),
        ]);
    }
    // Where the first argument is stays in a register, which no `va_arg` leaves there.
    stmts.push(give(Expr::bin(BinOp::Add, value(1, 8), value(3, 8))));
    let original = function(Isa::X86_64, false, vec![stmts]);
    let mut recovered = original.clone();
    let mut fresh = (0..16).map(variable).collect();
    assert!(recover(&mut recovered, &classes(), &mut fresh));
    vlk_ir::ir::va_list::expand(&mut recovered.code.blocks, false);
    let words = [(LIST_AT + 8, AREA_AT + 0x40), (LIST_AT + 16, AREA_AT)];
    same(&original, &recovered, &[(memory(&words), Vec::new())]);
}

/// What the ways leave differently in a slot matters only where it is read
/// before the next store to it.
#[test]
fn a_slot_is_read_past_a_region_only_before_it_is_replaced() {
    let at = |offset| field(offset);
    let list = &classes()[0];
    let loops = |turn: Vec<Stmt>, after: Expr| {
        function(
            Isa::X86_64,
            false,
            vec![
                turn,
                vec![
                    set(COUNTED, 8, plus(value(COUNTED, 8), -1)),
                    branch(Cond::Ne, value(COUNTED, 8), 0, 0),
                ],
                vec![give(after)],
            ],
        )
    };
    let slot_at = slot(&at(0x40), LIST).expect("a slot");
    let past = |ir: &FunctionIr| read_past(ir, list, (1, 0), (slot_at, 8));
    let replaced = put(at(0x40), value(1, 8), 8);
    let held = || read(at(0x40), 8);
    let zero = || Expr::number(0);
    assert!(!past(&loops(
        vec![replaced.clone(), set(2, 8, held())],
        zero()
    )));
    assert!(past(&loops(
        vec![set(2, 8, held()), replaced.clone()],
        zero()
    )));
    assert!(past(&loops(vec![replaced.clone()], held())));
    let half = put(at(0x40), value(1, 8), 4);
    assert!(past(&loops(vec![half, set(2, 8, held())], zero())));
    assert!(past(&loops(vec![replaced, set(2, 8, at(0x40))], zero())));
}

#[test]
fn a_slot_is_constant_where_every_way_leaves_the_same_in_it() {
    let blocks = |turn: Vec<Stmt>| {
        function(
            Isa::X86_64,
            false,
            vec![
                vec![
                    put(field(0), Expr::number(8), 4),
                    put(field(4), Expr::number(48), 4),
                ],
                turn,
                vec![give(Expr::number(0))],
            ],
        )
    };
    let again = || branch(Cond::Eq, value(COUNTED, 8), 0, 1);
    let known = |turn: Vec<Stmt>, at: i64| {
        constant_slots(&blocks(turn), &classes()[0])[1]
            .as_ref()
            .and_then(|slots| slots.get(&(at, 4)).cloned())
    };
    assert_eq!(known(vec![again()], 0), Some(Expr::number(8)));
    // A turn of the loop moves one count and leaves the other.
    let moved = || vec![put(field(0), Expr::number(16), 4), again()];
    assert_eq!(known(moved(), 0), None);
    assert_eq!(known(moved(), 4), Some(Expr::number(48)));
    // A store to an unknown place may reach both.
    let anywhere = vec![put(value(1, 8), Expr::number(0), 4), again()];
    assert_eq!(known(anywhere, 4), None);
}

#[test]
fn a_block_joins_the_only_one_before_it_without_losing_a_branch() {
    let joined = |blocks: Vec<Vec<Stmt>>, block: usize| {
        let mut ir = function(Isa::X86_64, false, blocks);
        let start = ir.code.blocks[block].start;
        join_only_successor(&mut ir, start);
        ir
    };
    let set_one = || set(1, 8, Expr::number(1));
    // The block lies before the one that jumps to it.
    let ir = joined(
        vec![
            vec![jump(2)],
            vec![set_one(), give(value(1, 8))],
            vec![set(2, 8, Expr::number(2)), jump(1)],
        ],
        1,
    );
    assert_eq!(ir.code.blocks.len(), 2);
    assert_eq!(ir.code.blocks[1].stmts.len(), 3);
    assert!(matches!(
        ir.code.blocks[1].stmts.last(),
        Some(Stmt {
            kind: StmtKind::Ret { .. },
            ..
        })
    ));
    // Its conditional branch needs the block after it.
    let ir = joined(
        vec![
            vec![jump(2)],
            vec![set_one(), branch(Cond::Eq, value(1, 8), 0, 3)],
            vec![set(2, 8, Expr::number(2)), jump(1)],
            vec![give(value(1, 8))],
        ],
        1,
    );
    assert_eq!(ir.code.blocks.len(), 4);
}

#[test]
fn a_branch_keeps_the_count_of_a_list_passed_on_later() {
    let classes = classes();
    let call = Stmt::from(vlk_ir::ir::Call {
        args: Some(vec![field(0)]),
        ..vlk_ir::ir::Call::to(0x1000, Convention::SysV)
    });
    let ir = function(
        Isa::X86_64,
        false,
        vec![
            vec![put(field(0), Expr::number(8), 4), jump(1)],
            vec![call, give(Expr::number(0))],
        ],
    );
    let counts = super::super::counts::Counts::of(&ir, &classes, 0);
    assert_eq!(counts.before((1, 0)), [8]);
    assert!(counts.before((1, 1)).len() > 1);
}
