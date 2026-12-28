use super::*;
use crate::ir::{Cond, RegRef};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;

const SP: RegisterIndex = vlk_arch::arch::x86::RSP;
const FP: RegisterIndex = 5;

fn set(register: RegisterIndex, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(register, 64), value)
}

fn past(register: RegisterIndex, offset: i64) -> Expr {
    Expr::unfolded(
        BinOp::Add,
        Expr::reg(register, 64),
        Expr::number(offset as u64),
    )
}

fn load(addr: Expr) -> Expr {
    Expr::load(addr, 8)
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 8)
}

fn less(lhs: Expr, op: BinOp, rhs: Expr) -> Expr {
    Expr::unfolded(op, lhs, rhs)
}

fn branch(target: u64) -> Stmt {
    Stmt::brif(Cond::Eq, Expr::reg(1, 64), Expr::number(0), target)
}

fn function(blocks: Vec<Vec<Stmt>>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    ir.code.blocks = blocks
        .into_iter()
        .enumerate()
        .map(|(index, stmts)| Block {
            start: 0x10 * index as u64,
            stmts,
        })
        .collect();
    ir
}

/// What is known where the last block ends, of registers that no statement reads too.
fn end(ir: &FunctionIr) -> State {
    let block = ir.code.blocks.len() - 1;
    let frame = Frame::following(&ir.code.blocks, &Cfg::of(ir), Rules::of(ir), 0..16);
    let mut state = frame.entry(block).expect("reached").clone();
    for (position, stmt) in ir.code.blocks[block].stmts.iter().enumerate() {
        state.step(Place { block, position }, stmt);
    }
    state
}

#[test]
fn the_stack_pointer_is_followed_through_what_sets_it() {
    let down = |by: i64| set(SP, past(SP, -by));
    let unknown = less(Expr::reg(SP, 64), BinOp::Sub, Expr::reg(3, 64));
    let rows: Vec<(&str, Vec<Stmt>, Option<i64>)> = vec![
        ("constants", vec![down(8), down(0x20)], Some(-0x28)),
        (
            "a copy taken before an allocation of unknown size",
            vec![
                down(8),
                set(FP, Expr::reg(SP, 64)),
                set(SP, unknown.clone()),
                set(SP, past(FP, -0x10)),
            ],
            Some(-0x18),
        ),
        (
            "an allocation of unknown size",
            vec![down(8), set(SP, unknown)],
            None,
        ),
        (
            "a register from elsewhere",
            vec![down(8), set(SP, load(Expr::reg(3, 64)))],
            None,
        ),
        (
            "an offset out of range",
            vec![down(8), set(SP, past(SP, i64::MIN))],
            None,
        ),
        (
            "a rounding the alignment on entry fixes",
            vec![set(
                SP,
                less(Expr::reg(SP, 64), BinOp::And, Expr::number(-16i64 as u64)),
            )],
            Some(-8),
        ),
        (
            "a rounding finer than that",
            vec![set(
                SP,
                less(Expr::reg(SP, 64), BinOp::And, Expr::number(-32i64 as u64)),
            )],
            None,
        ),
    ];
    for (name, stmts, expected) in rows {
        let mut ir = function(vec![stmts]);
        ir.frame.entry_alignment = Some(EntryAlignment {
            residue: 8,
            modulus: 16,
        });
        assert_eq!(end(&ir).displacement(), expected, "{name}");
    }
}

#[test]
fn paths_that_disagree_leave_a_register_that_may_point() {
    let ir = function(vec![
        vec![set(2, past(SP, -8)), branch(0x20)],
        vec![set(2, Expr::number(0)), set(3, Expr::number(1))],
        vec![],
    ]);
    let state = end(&ir);
    assert_eq!(state.register(2), Value::MayPoint);
    assert_eq!(state.register(3), Value::Outside);
    assert_eq!(state.displacement(), Some(0));
}

#[test]
fn a_saved_register_is_known_when_it_is_read_back() {
    let saved = vec![
        set(SP, past(SP, -8)),
        store(Expr::reg(SP, 64), Expr::reg(FP, 64)),
        set(FP, Expr::reg(SP, 64)),
    ];
    let restored = |between: Vec<Stmt>| {
        let mut stmts = saved.clone();
        stmts.extend(between);
        stmts.push(set(9, load(Expr::reg(FP, 64))));
        end(&function(vec![stmts])).register(9)
    };
    let entry = Value::At(Address {
        base: Base::Entry(FP),
        offset: 0,
    });
    assert_eq!(restored(vec![]), entry);
    let elsewhere = store(Expr::reg(3, 64), Expr::number(0));
    assert_eq!(restored(vec![elsewhere.clone()]), entry);
    // Once the address of a slot is stored elsewhere, any store may write it.
    let given = store(Expr::reg(3, 64), past(SP, 0));
    assert_eq!(restored(vec![given, elsewhere]), Value::MayPoint);
    let over = store(past(FP, 4), Expr::number(0));
    assert_eq!(restored(vec![over]), Value::Outside);
}

#[test]
fn an_allocation_in_a_loop_leaves_no_address_of_the_round_before() {
    let allocate = set(SP, less(Expr::reg(SP, 64), BinOp::Sub, Expr::reg(3, 64)));
    let ir = function(vec![
        vec![],
        vec![
            allocate,
            set(6, Expr::reg(2, 64)),
            set(2, past(SP, 0)),
            branch(0x10),
        ],
        vec![],
    ]);
    let state = end(&ir);
    assert_eq!(state.register(6), Value::MayPoint);
    assert_eq!(state.register(2), state.register(SP));
}

#[test]
fn a_slot_kept_across_a_rounding_is_apart_from_what_lies_below_it() {
    let rounded = Base::Moved {
        at: Place {
            block: 0,
            position: 3,
        },
        below: Some(-0x10),
    };
    let below = Address {
        base: rounded,
        offset: -8,
    };
    assert!(Address::stack(-0x10).apart(8, below, 8));
    assert!(!Address::stack(-0x20).apart(8, below, 8));
    assert!(below.apart(8, Address::stack(-0x10), 8));
    // The last bytes of the first are at the least offsets.
    assert!(!Address::stack(i64::MAX - 3).apart(8, Address::stack(i64::MIN), 8));
    assert!(!Address::stack(i64::MAX - 3).apart(8, below, 8));
}

#[test]
fn a_callee_may_reach_a_stack_that_came_from_elsewhere() {
    let elsewhere = load(Expr::reg(3, 64));
    let room = |from, by| less(from, BinOp::Sub, by);
    for (name, value, kept) in [
        (
            "an allocation",
            room(Expr::reg(SP, 64), Expr::reg(1, 64)),
            true,
        ),
        ("another stack", elsewhere.clone(), false),
        (
            "room on another stack",
            room(elsewhere, Expr::number(16)),
            false,
        ),
    ] {
        let state = end(&function(vec![vec![set(SP, value)]]));
        let sp = state.stack_pointer().expect("a place");
        let reach = CallReach::Stack {
            past: 0x100,
            kept: (0, 0x100),
        };
        assert_eq!(reach.leaves(sp, sp, 8), kept, "{name}");
    }
}

#[test]
fn a_call_sees_an_address_a_slot_holds_once_one_has_left_the_function() {
    let call = |args: Option<Vec<Expr>>, convention| {
        Stmt::from(Call {
            args,
            floats_named: true,
            ..Call::to(0x1000, convention)
        })
    };
    let sysv = |args| call(args, Convention::SysV);
    // sp -= 64; *(sp + 8) = sp + 16; ...; r9 = *(sp + 8)
    let kept = |between: Vec<Stmt>| {
        let mut stmts = vec![set(SP, past(SP, -64)), store(past(SP, 8), past(SP, 16))];
        stmts.extend(between);
        stmts.push(set(9, load(past(SP, 8))));
        end(&function(vec![stmts])).register(9)
    };
    let nothing = || sysv(Some(vec![Expr::number(1)]));
    let address = Value::At(Address::stack(-48));
    assert_eq!(kept(vec![nothing()]), address);
    let global = || Expr::number(0x4000);
    for (what, between) in [
        ("an argument", vec![sysv(Some(vec![past(SP, 32)]))]),
        (
            "the slot's value",
            vec![sysv(Some(vec![load(past(SP, 8))]))],
        ),
        (
            "an argument before",
            vec![sysv(Some(vec![past(SP, 32)])), nothing()],
        ),
        ("a global", vec![store(global(), past(SP, 32)), nothing()]),
        (
            "a pointer",
            vec![store(Expr::reg(3, 64), past(SP, 32)), nothing()],
        ),
        ("unknown arguments", vec![sysv(None)]),
        (
            "arguments on the stack",
            vec![call(Some(Vec::new()), Convention::GoAbi0)],
        ),
    ] {
        assert_eq!(kept(between), Value::MayPoint, "{what}");
    }
}

#[test]
fn an_unknown_case_brings_what_was_known_at_its_switch() {
    for (open, expected) in [
        (false, Value::At(Address::stack(-16))),
        (true, Value::MayPoint),
    ] {
        let switch = Stmt::from(StmtKind::Switch {
            width: 64,
            index: Expr::reg(0, 64),
            cases: vec![(0, 0x10)],
            default: None,
            open,
        });
        let ir = function(vec![
            vec![set(9, past(SP, -8)), switch],
            vec![set(9, past(SP, -16))],
            Vec::new(),
        ]);
        assert_eq!(end(&ir).register(9), expected);
    }
}

#[test]
fn a_hidden_case_does_not_enter_between_a_push_and_its_pop() {
    let down = |by: i64| set(SP, past(SP, -by));
    let switch = Stmt::from(StmtKind::Switch {
        width: 64,
        index: Expr::reg(0, 64),
        cases: vec![(0, 0x10), (1, 0x20)],
        default: None,
        open: true,
    });
    let jump = |target| Stmt::branch(target);
    // Both cases push a number that one pop takes.
    let ir = function(vec![
        vec![down(0x20), set(3, Expr::number(1)), switch],
        vec![down(8), jump(0x30)],
        vec![down(8), set(3, Expr::number(2))],
        vec![down(-8), jump(0x40)],
        vec![],
    ]);
    let frame = Frame::following(&ir.code.blocks, &Cfg::of(&ir), Rules::of(&ir), [3]);
    let height = |block| frame.entry(block).expect("reached").displacement();
    assert_eq!(height(3), Some(-0x28));
    assert_eq!(height(4), Some(-0x20));
    // The case may lead past the pop, where the register is not known then.
    assert_eq!(
        frame.entry(4).unwrap().value(&Expr::reg(3, 64)).number(),
        None
    );
}

#[test]
fn a_block_no_edge_leads_to_is_entered_by_a_hidden_case() {
    let switch = Stmt::from(StmtKind::Switch {
        width: 64,
        index: Expr::reg(0, 64),
        cases: vec![(0, 0x10)],
        default: None,
        open: true,
    });
    let ir = function(vec![
        vec![set(SP, past(SP, -0x20)), switch],
        vec![Stmt::ret(Expr::number(0))],
        vec![set(3, past(SP, 8))],
    ]);
    let frame = Frame::of(&ir);
    assert_eq!(frame.entry(2).expect("entered").displacement(), Some(-0x20));
}

#[test]
fn a_cursor_knows_the_frame_wherever_it_is_asked_first() {
    let ir = function(vec![
        vec![set(SP, past(SP, -16)), set(FP, past(SP, 8))],
        vec![set(FP, past(FP, 1)), set(FP, past(FP, 1))],
    ]);
    let frame = Frame::of(&ir);
    let mut cursor = frame.cursor();
    frame.visit(&ir.code.blocks, |state, place, stmt| {
        if place.position > 0 {
            assert_eq!(cursor.before(place), state);
        }
        cursor.step(place, stmt);
    });
}

#[test]
fn joined_values_are_known_as_far_as_both_are() {
    let places = [Base::Stack, Base::Entry(3), Base::Zero];
    let known: Vec<Value> = places
        .into_iter()
        .flat_map(|base| [0, 8].map(|offset| Value::At(Address { base, offset })))
        .chain([Value::Outside, Value::MayPoint])
        .collect();
    let count = (PART + 1) * (PART + 1) + 1;
    let values = |at: usize, value| {
        let mut values = Values::outside(count);
        values.set(at, value);
        values
    };
    for (one, other) in known
        .iter()
        .flat_map(|one| known.iter().map(move |other| (*one, *other)))
    {
        assert_eq!(
            one.weakened_by(other),
            one.or(other) != one,
            "{one:?} {other:?}"
        );
        for (at, place) in [(2, 2), (2, 5), (PART, 1), (count - 1, 1)] {
            let (mut joined, others) = (values(at, one), values(place, other));
            let before = joined.clone();
            let changed = joined.join(&others);
            assert_eq!(changed, joined != before);
            for place in 0..count {
                assert_eq!(joined.get(place), before.get(place).or(others.get(place)));
            }
            let mut copied = before;
            copied.clone_from(&joined);
            assert_eq!(copied, joined);
        }
    }
}
