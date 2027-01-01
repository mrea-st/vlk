use super::frame::stack_offsets;
use super::*;
use crate::Replies as _;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Call, Cond, RegRef, Stmt, StmtKind};
use vlk_smt::smt::term::{Sort, Term};
use vlk_types::types::Convention;

/// The candidates a check starts with.
fn candidates(application: &Application) -> Vec<Candidate> {
    super::candidates(application, false).0
}

fn assign(index: RegisterIndex, value: Expr) -> Stmt {
    Stmt::assign(RegRef::new(index, 64), value)
}

fn r(index: RegisterIndex) -> Expr {
    Expr::reg(index, 64)
}

fn plus(index: RegisterIndex, k: i64) -> Expr {
    Expr::unfolded(BinOp::Add, r(index), Expr::number(k as u64))
}

fn block(start: u64, stmts: Vec<Stmt>) -> Block {
    Block { start, stmts }
}

fn br(target: u64) -> Stmt {
    Stmt::branch(target)
}

fn ret(value: Expr) -> Stmt {
    Stmt::ret(value)
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 8)
}

/// Stores `value` over the `width` bytes at the term `addr`, whose expression is not known.
fn store_at(side: &mut side::Side, script: &mut crate::Script, addr: Term, value: Term, width: u8) {
    let unknown = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    let place = side.place(script, &unknown, addr, width);
    side.store(script, &place, value);
}

fn call() -> Stmt {
    call_of(Convention::SysV, Some(Vec::new()))
}

fn call_of(convention: Convention, args: Option<Vec<Expr>>) -> Stmt {
    Stmt::from(Call {
        args,
        ..Call::to(0x2000, convention)
    })
}

fn application(before: Vec<Block>, after: Vec<Block>) -> Application {
    Application {
        site: "test",
        tag: String::new(),
        index: Default::default(),
        before,
        after,
        unmodeled: None,
        other_words: false,
        narrowed: None,
        compared: BTreeMap::new(),
        faulting_division: false,
        addressed_saves: false,
        own_return: BTreeMap::new(),
        stack_guard: false,
        frame_disputed: false,
        landing_pads: Vec::new(),
        separated: None,
        narrow_stack: None,
        big_endian: false,
        stack_entries: (4, Default::default()),
        private_frame: None,
        unseen_frame: None,
        private_first: false,
        frame_addresses: Default::default(),
        frames: None,
        convention: vlk_types::types::Convention::SysV,
        entry_alignment: None,
        returned: Some(64),
        narrow_results: BTreeSet::new(),
        single_arguments: BTreeMap::new(),
        declared_calls: BTreeSet::new(),
        passing_by: BTreeSet::new(),
        scratch_reads: BTreeMap::new(),
        narrow_registers: BTreeSet::new(),
        entry_pairs: BTreeMap::new(),
        entry_halves: BTreeMap::new(),
        entry_extensions: BTreeMap::new(),
        typed_parameters: BTreeSet::new(),
        result_extensions: Default::default(),
        constant_reads: BTreeMap::new(),
        loaded: Vec::new(),
        unset_on_entry: BTreeSet::new(),
        variable_arguments: BTreeSet::new(),
        list_fields: Vec::new(),
        spills: None,
        own_arguments: None,
        unreached: BTreeSet::new(),
        first: None,
    }
}

fn verdict(before: Vec<Block>, after: Vec<Block>) -> Verdict {
    check(&application(before, after), 50_000_000, 1_000_000_000)
}

fn returning(before: Vec<Block>, after: Vec<Block>, returned: Option<u32>) -> Verdict {
    assuming(before, after, returned, BTreeSet::new())
}

fn assuming(
    before: Vec<Block>,
    after: Vec<Block>,
    returned: Option<u32>,
    narrow_results: BTreeSet<u64>,
) -> Verdict {
    check(
        &Application {
            returned,
            narrow_results,
            ..application(before, after)
        },
        50_000_000,
        1_000_000_000,
    )
}

fn aligned(
    before: Vec<Block>,
    after: Vec<Block>,
    alignment: Option<vlk_types::types::EntryAlignment>,
) -> Verdict {
    check(
        &Application {
            entry_alignment: alignment.map(|alignment| (4, alignment)),
            ..application(before, after)
        },
        50_000_000,
        1_000_000_000,
    )
}

/// What the check of `application` takes on trust.
fn assumed(application: &Application) -> BTreeSet<Assumption> {
    check_measured(application, 50_000_000, 1_000_000_000, None, None).assumed
}

fn not_proved(verdict: &Verdict) -> bool {
    matches!(verdict, Verdict::NotProved { .. })
}

/// Whether the application is refuted by a state from which its two sides, run by the
/// interpreter, return other values or leave their caller other memory.
fn refuted(application: &Application) -> bool {
    let verdict = check(application, 50_000_000, 1_000_000_000);
    let Verdict::NotProved { state, .. } = &verdict else {
        panic!("no counterexample: {verdict:?}");
    };
    let registers: Vec<(RegisterIndex, u64)> = state
        .split('(')
        .filter_map(|binding| {
            let (name, value) = binding.split_once(" #x")?;
            let register = name.strip_prefix(['s', 'b', 'a'])?.parse().ok()?;
            let value = value.split(')').next()?;
            Some((register, u64::from_str_radix(value, 16).ok()?))
        })
        .collect();
    let setup = vlk_eval::eval::Setup {
        convention: vlk_eval::eval::Convention {
            arguments: application.convention.arguments(),
            clobbered: application.convention.clobbered(),
        },
        registers: &registers,
        ..Default::default()
    };
    let sp = application.stack_entries.0;
    let entered = registers
        .iter()
        .find(|(register, _)| *register == sp && sp != 0)
        .map(|&(_, value)| value);
    // Bytes of the function's own frame are nothing to its caller.
    let own = |address: u64| {
        entered.is_some_and(|entered| {
            let past = address.wrapping_sub(entered) as i64;
            (-0x1000..0).contains(&past) || slots::within(application.spills, past, 1)
        })
    };
    let [old, new] = [&application.before, &application.after].map(|blocks| {
        let mut ir =
            vlk_ir::ir::FunctionIr::single_block(vlk_base::target::Isa::X86_64, Vec::new());
        *ir.code.blocks = blocks.clone();
        ir.addr = blocks[0].start;
        let vlk_eval::eval::Outcome::Return { value, .. } = vlk_eval::eval::run(&ir, &setup) else {
            panic!("the function returns");
        };
        let (_, memory) = vlk_eval::eval::state_after(&ir, &setup).expect("the function runs");
        let left: BTreeMap<u64, u8> = memory
            .into_iter()
            .filter(|&(address, _)| !own(address))
            .collect();
        (value, left)
    });
    old != new
}

#[test]
fn a_value_renamed_across_blocks_is_one_value() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let renamed = |k| {
        verdict(
            vec![
                block(0, vec![assign(10, plus(0, 1)), br(1)]),
                block(1, vec![ret(r(10))]),
            ],
            vec![
                block(0, vec![assign(11, plus(0, k)), br(1)]),
                block(1, vec![ret(r(11))]),
            ],
        )
    };
    assert_eq!(renamed(1), Verdict::Proved);
    assert!(not_proved(&renamed(2)));
}

#[test]
fn a_frame_address_taken_from_another_register_holds_through_a_loop() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A frame address taken from another register, through a loop that
    // keeps both registers or moves one of them.
    let framed = |step: Expr| {
        let body = |addr: Expr| {
            block(
                1,
                vec![
                    store(addr, r(0)),
                    assign(5, step.clone()),
                    Stmt::brif(Cond::Ne, r(1), Expr::number(0), 1),
                ],
            )
        };
        verdict(
            vec![
                block(0, vec![assign(5, plus(4, 8))]),
                body(plus(5, -12)),
                block(2, vec![ret(Expr::number(0))]),
            ],
            vec![
                block(0, vec![assign(5, plus(4, 8))]),
                body(plus(4, -4)),
                block(2, vec![ret(Expr::number(0))]),
            ],
        )
    };
    assert_eq!(framed(r(5)), Verdict::Proved);
    assert!(not_proved(&framed(plus(5, 1))));
}

#[test]
fn a_constant_reaches_the_block_that_returns_it() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let constant = |value: Expr| {
        verdict(
            vec![
                block(0, vec![assign(0, value.clone()), br(1)]),
                block(1, vec![ret(r(0))]),
            ],
            vec![
                block(0, vec![assign(0, value), br(1)]),
                block(1, vec![ret(Expr::number(7))]),
            ],
        )
    };
    assert_eq!(constant(Expr::number(7)), Verdict::Proved);
    assert!(not_proved(&constant(r(1))));
}

#[test]
fn a_call_keeps_only_the_registers_its_convention_keeps() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A call keeps rbx (3) and may change r9 (9).
    let across = |register| {
        verdict(
            vec![
                block(0, vec![assign(register, Expr::number(5)), call()]),
                block(1, vec![ret(r(register))]),
            ],
            vec![
                block(0, vec![assign(register, Expr::number(5)), call()]),
                block(1, vec![ret(Expr::number(5))]),
            ],
        )
    };
    assert_eq!(across(3), Verdict::Proved);
    assert!(not_proved(&across(9)));
}

#[test]
fn a_register_keeps_its_value_where_an_output_takes_what_the_call_changes() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A register a call changes keeps its value when an output takes
    // the change, and does not when none does.
    let routed = |outputs: Vec<vlk_ir::ir::CallOutput>| {
        let mut changing = call();
        if let Some(Call {
            outputs: taken,
            clobbers,
            ..
        }) = changing.call_mut()
        {
            *taken = outputs;
            let mut changed = vlk_types::types::Registers::default();
            changed.insert(0);
            *clobbers = Some(changed);
        }
        verdict(
            vec![
                block(0, vec![assign(10, r(0)), changing.clone()]),
                block(1, vec![ret(r(10))]),
            ],
            vec![block(0, vec![changing]), block(1, vec![ret(r(0))])],
        )
    };
    assert_eq!(
        routed(vec![vlk_ir::ir::CallOutput {
            register: 0,
            dest: RegRef::new(11, 64),
        }]),
        Verdict::Proved
    );
    assert!(not_proved(&routed(Vec::new())));
}

#[test]
fn an_assignment_nothing_reads_may_go() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let dropped = |read| {
        verdict(
            vec![block(0, vec![assign(2, plus(0, 1)), ret(r(read))])],
            vec![block(0, vec![ret(r(read))])],
        )
    };
    assert_eq!(dropped(0), Verdict::Proved);
    assert!(not_proved(&dropped(2)));
}

#[test]
fn bits_nothing_reads_may_be_undefined() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let undefined = |kept: u64| {
        let merged = |high: Expr| {
            Expr::unfolded(
                BinOp::Or,
                Expr::unfolded(BinOp::And, high, Expr::number(!0xff)),
                Expr::unfolded(BinOp::And, r(1), Expr::number(0xff)),
            )
        };
        let returned = ret(Expr::unfolded(BinOp::And, r(2), Expr::number(kept)));
        verdict(
            vec![block(0, vec![assign(2, merged(r(2))), returned.clone()])],
            vec![block(
                0,
                vec![
                    assign(
                        2,
                        merged(Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new())),
                    ),
                    returned,
                ],
            )],
        )
    };
    assert_eq!(undefined(0xff), Verdict::Proved);
    assert!(not_proved(&undefined(0x1ff)));
}

#[test]
fn an_undefined_value_both_sides_assign_is_one_value() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // An undefined value both sides assign alike, stored after a dropped assignment:
    // one value on both sides, also when assigned twice or elsewhere on the rewritten
    // side; not when the original assigns a value there.
    let alike = |times: usize, place: u64| {
        let unknown = |at: u64| Stmt {
            at: Some(at),
            kind: StmtKind::Assign {
                dest: RegRef::new(3, 64),
                value: Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()),
            },
        };
        let tail = block(
            1,
            vec![store(Expr::number(0x1000), r(3)), ret(Expr::number(0))],
        );
        let mut old = vec![assign(8, Expr::number(5))];
        let mut new = Vec::new();
        for _ in 0..times {
            old.push(unknown(0x10));
            new.push(unknown(place));
        }
        old.push(br(1));
        new.push(br(1));
        verdict(vec![block(0, old), tail.clone()], vec![block(0, new), tail])
    };
    assert_eq!(alike(1, 0x10), Verdict::Proved);
    assert_eq!(alike(2, 0x10), Verdict::Proved);
    assert_eq!(alike(1, 0x14), Verdict::Proved);
    let dropped_value = verdict(
        vec![
            block(
                0,
                vec![
                    Stmt {
                        at: Some(0x10),
                        kind: StmtKind::Assign {
                            dest: RegRef::new(3, 64),
                            value: r(9),
                        },
                    },
                    br(1),
                ],
            ),
            block(
                1,
                vec![store(Expr::number(0x1000), r(3)), ret(Expr::number(0))],
            ),
        ],
        vec![
            block(
                0,
                vec![
                    Stmt {
                        at: Some(0x14),
                        kind: StmtKind::Assign {
                            dest: RegRef::new(3, 64),
                            value: Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()),
                        },
                    },
                    br(1),
                ],
            ),
            block(
                1,
                vec![store(Expr::number(0x1000), r(3)), ret(Expr::number(0))],
            ),
        ],
    );
    assert!(not_proved(&dropped_value));
}

#[test]
fn high_bits_a_store_leaves_out_may_go() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // High bits dropped that only a narrow store in another block would
    // read, and a store wide enough to read them.
    let stored = |width: u8| {
        let low = Expr::unfolded(BinOp::And, r(1), Expr::number(1));
        let merged = Expr::unfolded(
            BinOp::Or,
            Expr::unfolded(BinOp::And, r(10), Expr::number(!0xff)),
            low.clone(),
        );
        let tail = block(
            1,
            vec![
                Stmt::store(Expr::number(0x1000), r(10), width),
                ret(Expr::number(0)),
            ],
        );
        verdict(
            vec![block(0, vec![assign(10, merged), br(1)]), tail.clone()],
            vec![block(0, vec![assign(10, low), br(1)]), tail],
        )
    };
    assert_eq!(stored(1), Verdict::Proved);
    assert!(not_proved(&stored(2)));
}

#[test]
fn an_unmodeled_operation_is_one_function_of_its_arguments() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let crc = |second: RegisterIndex| {
        Expr::apply(
            vlk_ir::ir::Operation::Crc32 {
                castagnoli: true,
                bits: 32,
            },
            vec![r(1), r(second)],
        )
    };
    let unmodeled = |second: RegisterIndex| {
        verdict(
            vec![
                block(0, vec![assign(5, crc(3)), br(1)]),
                block(1, vec![ret(r(5))]),
            ],
            vec![
                block(0, vec![assign(6, crc(second)), br(1)]),
                block(1, vec![ret(r(6))]),
            ],
        )
    };
    assert_eq!(unmodeled(3), Verdict::Proved);
    assert!(not_proved(&unmodeled(4)));
}

#[test]
fn a_frame_slot_is_kept_past_a_call_but_for_its_arguments() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A frame slot read back past a call, which leaves the frame above
    // its stack arguments alone when no address of the frame is handed
    // out; and a slot among those arguments, past the six in registers.
    let kept = |private: bool, offset: u64, args: usize| {
        let slot = Expr::unfolded(BinOp::Add, r(4), Expr::number(offset));
        let mut calling = call();
        if let Some(Call { args: taken, .. }) = calling.call_mut() {
            *taken = Some(vec![Expr::number(0); args]);
        }
        let store = Stmt::store(slot.clone(), Expr::number(7), 8);
        let mut application = application(
            vec![block(
                0,
                vec![
                    store.clone(),
                    calling.clone(),
                    assign(2, Expr::load(slot, 8)),
                    ret(r(2)),
                ],
            )],
            vec![block(
                0,
                vec![store, calling, assign(2, Expr::number(7)), ret(r(2))],
            )],
        );
        application.private_frame = private.then_some(4);
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(kept(true, 16, 0), Verdict::Proved);
    assert_eq!(kept(true, 0, 6), Verdict::Proved);
    assert_eq!(kept(true, 16, 8), Verdict::Proved);
    assert!(not_proved(&kept(false, 16, 0)));
    assert!(not_proved(&kept(true, 0, 7)));
    assert!(not_proved(&kept(true, 8, 8)));
}

#[test]
fn a_settled_frame_keeps_its_slot_past_a_call() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The same slot past a call, with the stack pointer of the rewritten
    // side left where the function entered, as a settled frame has it:
    // its slot lies among the call's arguments by that side's count.
    let settled = {
        let slot = |offset| Expr::unfolded(BinOp::Add, r(4), Expr::number(offset));
        let load = |offset| Expr::load(slot(offset), 8);
        let store = |offset| Stmt::store(slot(offset), Expr::number(7), 8);
        let mut calling = call();
        if let Some(Call { args, .. }) = calling.call_mut() {
            *args = Some(vec![Expr::number(0); 3]);
        }
        let mut lowered = calling.clone();
        if let Some(Call { stack_depth, .. }) = lowered.call_mut() {
            *stack_depth = 32;
        }
        let mut application = application(
            vec![block(
                0,
                vec![
                    assign(4, plus(4, -32)),
                    store(40),
                    calling,
                    assign(2, load(40)),
                    assign(4, plus(4, 32)),
                    ret(r(2)),
                ],
            )],
            vec![block(
                0,
                vec![store(8), lowered, assign(2, load(8)), ret(r(2))],
            )],
        );
        application.private_frame = Some(4);
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(settled, Verdict::Proved);
}

#[test]
fn a_settled_call_records_how_far_down_it_was_made() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A slot below the entry past a call made with the stack pointer 32 bytes down: the
    // frame settled, which must record how far down the call was made, then the slot's
    // value taken past the call, which holds only where the settled call records it;
    // else the callee, entered at the entry, may write the slot.
    let below = |depth: u64, forwarded: bool| {
        let slot = |offset: i64| Expr::unfolded(BinOp::Add, r(4), Expr::number(offset as u64));
        let load = |offset| Expr::load(slot(offset), 8);
        let store = |offset| Stmt::store(slot(offset), Expr::number(7), 8);
        let mut settled = call();
        if let Some(Call { stack_depth, .. }) = settled.call_mut() {
            *stack_depth = depth;
        }
        let reloaded = vec![block(
            0,
            vec![store(-24), settled.clone(), assign(2, load(-24)), ret(r(2))],
        )];
        let mut application = if forwarded {
            application(
                reloaded,
                vec![block(
                    0,
                    vec![store(-24), settled, assign(2, Expr::number(7)), ret(r(2))],
                )],
            )
        } else {
            application(
                vec![block(
                    0,
                    vec![
                        assign(4, plus(4, -32)),
                        store(8),
                        call(),
                        assign(2, load(8)),
                        assign(4, plus(4, 32)),
                        ret(r(2)),
                    ],
                )],
                reloaded,
            )
        };
        application.private_frame = Some(4);
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(below(32, false), Verdict::Proved);
    assert!(not_proved(&below(16, false)));
    assert_eq!(below(32, true), Verdict::Proved);
    assert!(not_proved(&below(0, true)));
}

#[test]
fn a_dropped_move_of_the_stack_pointer_around_a_call_is_refuted() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A stack pointer move a pass drops from around a call with the depth the call
    // records left alone enters the callee elsewhere.
    let mut moved = application(
        vec![block(
            0,
            vec![
                assign(4, plus(4, -32)),
                call(),
                assign(4, plus(4, 32)),
                ret(Expr::number(0)),
            ],
        )],
        vec![block(0, vec![call(), ret(Expr::number(0))])],
    );
    moved.stack_entries = (4, [vec![Some(0)], vec![Some(0)]]);
    assert!(not_proved(&check(&moved, 50_000_000, 1_000_000_000)));
}

#[test]
fn a_call_is_entered_with_one_stack_pointer_also_where_no_walk_relates_the_sides() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The stack pointer comes from a register in one block, and a later one calls.
    let calling = |from: Expr| {
        vec![
            block(0, vec![assign(4, from), br(1)]),
            block(1, vec![call(), ret(Expr::number(0))]),
        ]
    };
    let checked = |after| {
        let application = followed(calling(r(5)), calling(after));
        let lost = || vec![Some(0), None];
        assert_eq!(application.stack_entries.1, [lost(), lost()]);
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(
        checked(Expr::unfolded(BinOp::Sub, r(5), Expr::number(0))),
        Verdict::Proved
    );
    let moved = checked(plus(5, -16));
    assert!(matches!(moved, Verdict::Unsure { .. }), "{moved:?}");
}

#[test]
fn a_slot_among_the_arguments_of_a_register_convention_is_the_callees() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A slot among a Go register-convention callee's arguments, which only a caller of
    // that convention keeps clear; and a slot reached through a register holding a frame
    // address, which a kept byte is not read through.
    let go = |caller: Convention, callee: Convention, count: usize, through: bool| {
        let sp = if callee == Convention::Aapcs64 { 31 } else { 4 };
        let slot = Expr::unfolded(BinOp::Add, r(sp), Expr::number(16));
        let address = if through { r(5) } else { slot.clone() };
        let mut calling = call();
        if let Some(Call {
            args, convention, ..
        }) = calling.call_mut()
        {
            *args = Some(vec![Expr::number(0); count]);
            *convention = callee;
        }
        let store = Stmt::store(address.clone(), Expr::number(7), 8);
        let load = Expr::load(address, 8);
        let mut application = application(
            vec![block(
                0,
                vec![
                    assign(5, slot.clone()),
                    store.clone(),
                    calling.clone(),
                    assign(2, load),
                    ret(r(2)),
                ],
            )],
            vec![block(
                0,
                vec![
                    assign(5, slot),
                    store,
                    calling,
                    assign(2, Expr::number(7)),
                    ret(r(2)),
                ],
            )],
        );
        application.private_frame = Some(sp);
        application.convention = caller;
        check(&application, 50_000_000, 1_000_000_000)
    };
    use Convention::{Aapcs64, GoAmd64, SysV};
    assert_eq!(go(GoAmd64, GoAmd64, 3, false), Verdict::Proved);
    assert!(not_proved(&go(SysV, GoAmd64, 3, false)));
    assert!(not_proved(&go(GoAmd64, GoAmd64, 3, true)));
    // On AArch64 the stack carries the ninth argument on, from the stack
    // pointer: ten leave the slot at 16 alone, eleven reach it.
    assert_eq!(go(Aapcs64, Aapcs64, 3, false), Verdict::Proved);
    assert_eq!(go(Aapcs64, Aapcs64, 10, false), Verdict::Proved);
    assert!(not_proved(&go(Aapcs64, Aapcs64, 11, false)));
}

#[test]
fn an_atomic_leaves_the_frame_below_the_entry_alone() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A frame slot read back past an atomic, in the next block, which
    // writes nothing below the stack pointer on entry of a function that
    // moves it only by constants: whether it moves it first, and the slot.
    let atomic = |moved: Option<Expr>, slot: i64, frames: bool| {
        let slot = plus(4, slot);
        let store = Stmt::store(slot.clone(), Expr::number(7), 8);
        let exchange = Stmt::machine(
            vlk_ir::ir::MachineInstruction::Atomic {
                op: vlk_ir::ir::AtomicOp::Exchange,
                width: 8,
                ordering: vlk_ir::ir::Ordering::SeqCst,
            },
            vec![r(1), r(3)],
            vec![RegRef::new(6, 64)],
        );
        let first: Vec<Stmt> = moved
            .into_iter()
            .map(|value| assign(4, value))
            .chain([store, exchange, br(1)])
            .collect();
        let load = Expr::load(slot, 8);
        let mut application = application(
            vec![
                block(0, first.clone()),
                block(1, vec![assign(2, load), ret(r(2))]),
            ],
            vec![
                block(0, first),
                block(1, vec![assign(2, Expr::number(7)), ret(r(2))]),
            ],
        );
        application.private_frame = Some(4);
        application.frames = frames.then(|| Frames {
            before: stack_offsets(&application.before, 4, &[]).expect("offsets"),
            after: stack_offsets(&application.after, 4, &[]).expect("offsets"),
        });
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(atomic(None, -16, true), Verdict::Proved);
    assert!(not_proved(&atomic(None, -16, false)));
    assert_eq!(atomic(Some(plus(4, -32)), 16, true), Verdict::Proved);
    assert!(not_proved(&atomic(Some(plus(4, -32)), 32, true)));
}

#[test]
fn a_call_of_unknown_arguments_leaves_what_the_standard_puts_past_them() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A call of unknown arguments between two `AArch64` standard functions, after the
    // stack pointer moved down by 48: whether a slot at or past the entry stack pointer
    // survives the call.
    let unknown_after = |undefined: &[Expr], slot: u64, caller: Convention, frames: bool| {
        let sp = 31;
        let address = Expr::unfolded(BinOp::Add, r(sp), Expr::number(slot));
        let mut calling = call();
        if let Some(Call {
            args, convention, ..
        }) = calling.call_mut()
        {
            *args = None;
            *convention = Convention::Aapcs64;
        }
        let body = |returned: Expr| {
            let mut stmts = vec![
                assign(sp, plus(sp, -48)),
                store(address.clone(), r(19)),
                calling.clone(),
                assign(19, returned),
                assign(sp, plus(sp, 48)),
                ret(r(19)),
            ];
            let given = undefined.iter().map(|addr| {
                let any = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
                store(addr.clone(), any)
            });
            stmts.splice(2..2, given);
            vec![block(0, stmts)]
        };
        let load = Expr::load(address.clone(), 8);
        let mut application = application(body(load), body(r(19)));
        application.private_frame = Some(sp);
        application.convention = caller;
        application.frames = frames.then(|| Frames {
            before: stack_offsets(&application.before, sp, &[]).expect("offsets"),
            after: stack_offsets(&application.after, sp, &[]).expect("offsets"),
        });
        check(&application, 50_000_000, 1_000_000_000)
    };
    let unknown = |slot, caller, frames| unknown_after(&[], slot, caller, frames);
    assert_eq!(unknown(56, Convention::Aapcs64, true), Verdict::Proved);
    assert_eq!(unknown(48, Convention::Aapcs64, true), Verdict::Proved);
    assert!(not_proved(&unknown(40, Convention::Aapcs64, true)));
    assert!(not_proved(&unknown(56, Convention::Aapcs64, false)));
    assert!(not_proved(&unknown(56, Convention::SysV, true)));
    // The assignments an undefined operand is taken out into move the call along.
    let after_undefined =
        |addr: Expr, slot| unknown_after(&vec![addr; 3], slot, Convention::Aapcs64, true);
    assert_eq!(after_undefined(plus(31, 8), 56), Verdict::Proved);
    assert!(matches!(
        after_undefined(plus(31, 8), 40),
        Verdict::Unsure { .. }
    ));
    // The stack may be where a constant address points, so the store may be to the slot.
    let elsewhere = after_undefined(Expr::number(0x4000), 56);
    assert!(matches!(elsewhere, Verdict::Unsure { .. }), "{elsewhere:?}");
}

#[test]
fn stack_offsets_follow_moves_by_constants_only() {
    let at = |blocks: &[Block]| stack_offsets(blocks, 4, &[]);
    assert_eq!(
        at(&[
            block(0, vec![assign(4, plus(4, -32)), br(2)]),
            block(1, vec![ret(r(0))]),
            block(2, vec![assign(4, plus(4, 32)), ret(r(0))]),
        ]),
        Some(vec![
            vec![Some(0), Some(-32)],
            vec![None],
            vec![Some(-32), Some(0)]
        ])
    );
    assert_eq!(at(&[block(0, vec![assign(4, r(5)), ret(r(0))])]), None);
    assert_eq!(
        at(&[block(
            0,
            vec![
                assign(5, plus(4, -32)),
                assign(4, plus(5, 8)),
                assign(5, r(0)),
                assign(4, r(5)),
            ]
        )]),
        None
    );
    assert_eq!(
        at(&[block(
            0,
            vec![assign(5, plus(4, -32)), assign(4, plus(5, 8)), ret(r(0))]
        )]),
        Some(vec![vec![Some(0), Some(0), Some(-24)]])
    );
    assert_eq!(
        at(&[
            block(
                0,
                vec![
                    Stmt::brif(Cond::Eq, r(0), Expr::number(0), 2),
                    assign(4, plus(4, -8)),
                ],
            ),
            block(2, vec![ret(r(0))]),
        ]),
        None
    );
}

#[test]
fn a_mask_an_earlier_branch_makes_redundant_may_go() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A mask a branch in another block makes redundant: a range the
    // equations cannot state, found from the Horn clauses; and the same
    // mask after a branch that says nothing of the sign.
    let masked = |cond| {
        let low = Expr::reg(1, 32);
        let quarter = Expr::unfolded(BinOp::Shr, low.clone(), Expr::number(2));
        let entry = block(0, vec![Stmt::brif(cond, low, Expr::number(0), 2)]);
        verdict(
            vec![
                entry.clone(),
                block(
                    1,
                    vec![ret(Expr::unfolded(
                        BinOp::And,
                        quarter.clone(),
                        Expr::number(0x1fff_ffff),
                    ))],
                ),
                block(2, vec![ret(Expr::number(0))]),
            ],
            vec![
                entry,
                block(1, vec![ret(quarter)]),
                block(2, vec![ret(Expr::number(0))]),
            ],
        )
    };
    assert_eq!(masked(Cond::Lt), Verdict::Proved);
    assert!(not_proved(&masked(Cond::Eq)));
}

#[test]
fn a_stack_pointer_rounded_down_is_known_from_the_entry_alignment() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Rounding the stack pointer down is a known move when the entry
    // alignment fixes it, and not otherwise.
    let rounded = |alignment| {
        aligned(
            vec![
                block(
                    0,
                    vec![
                        assign(4, plus(4, -8)),
                        assign(
                            4,
                            Expr::unfolded(BinOp::And, r(4), Expr::number(16u64.wrapping_neg())),
                        ),
                        store(r(4), r(0)),
                        br(1),
                    ],
                ),
                block(1, vec![ret(Expr::number(0))]),
            ],
            vec![
                block(0, vec![store(plus(4, -8), r(0)), br(1)]),
                block(1, vec![ret(Expr::number(0))]),
            ],
            alignment,
        )
    };
    let called = vlk_types::types::EntryAlignment {
        residue: 8,
        modulus: 16,
    };
    assert_eq!(rounded(Some(called)), Verdict::Proved);
    assert!(not_proved(&rounded(None)));
    assert!(not_proved(&rounded(Some(
        vlk_types::types::EntryAlignment {
            residue: 0,
            modulus: 16
        }
    ))));
}

#[test]
fn a_loop_with_its_registers_renamed_is_one_loop() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let loop_with = |count: RegisterIndex, index: RegisterIndex, missed: bool| {
        vec![
            block(0, vec![assign(count, r(6)), assign(index, Expr::number(0))]),
            block(
                1,
                vec![
                    store(plus(index, 0), r(7)),
                    assign(index, plus(index, 1)),
                    Stmt::brif(Cond::Ne, r(count), r(if missed { 2 } else { index }), 1),
                ],
            ),
            block(2, vec![ret(r(index))]),
        ]
    };
    assert_eq!(
        verdict(loop_with(1, 2, false), loop_with(4352, 4353, false)),
        Verdict::Proved
    );
    assert!(not_proved(&verdict(
        loop_with(1, 2, false),
        loop_with(4352, 4353, true)
    )));
}

#[test]
fn bits_the_return_type_drops_may_go() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let cut = |returned| {
        returning(
            vec![block(0, vec![ret(r(0))])],
            vec![block(
                0,
                vec![ret(Expr::unfolded(BinOp::And, r(0), Expr::number(0xff)))],
            )],
            returned,
        )
    };
    assert_eq!(cut(Some(8)), Verdict::Proved);
    assert_eq!(cut(None), Verdict::Proved);
    assert!(not_proved(&cut(Some(16))));
}

#[test]
fn a_callee_that_returns_a_narrow_value_clears_the_rest() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let result = |narrow: BTreeSet<u64>| {
        let mut calling = call();
        if let Some(Call { outputs, .. }) = calling.call_mut() {
            *outputs = vec![vlk_ir::ir::CallOutput {
                register: 0,
                dest: RegRef::new(10, 64),
            }];
        }
        assuming(
            vec![block(0, vec![calling.clone()]), block(1, vec![ret(r(10))])],
            vec![
                block(0, vec![calling]),
                block(
                    1,
                    vec![ret(Expr::unfolded(
                        BinOp::And,
                        r(10),
                        Expr::number(0xffff_ffff),
                    ))],
                ),
            ],
            Some(64),
            narrow,
        )
    };
    assert_eq!(result([0x2000].into()), Verdict::Proved);
    assert!(not_proved(&result(BTreeSet::new())));
}

#[test]
fn a_pair_of_narrow_registers_is_one_wide_parameter() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A parameter in two 32-bit registers bound to one variable, which
    // holds what they do only when the registers enter 32 bits wide.
    let paired = |narrow: BTreeSet<RegisterIndex>| {
        let joined = || {
            Expr::unfolded(
                BinOp::Or,
                Expr::unfolded(BinOp::Shl, r(1), Expr::number(32)),
                r(0),
            )
        };
        check(
            &Application {
                narrow_registers: narrow,
                entry_pairs: [(5000, (0, 1))].into(),
                ..application(
                    vec![block(0, vec![ret(joined())])],
                    vec![block(
                        0,
                        vec![
                            assign(
                                0,
                                Expr::unfolded(BinOp::And, r(5000), Expr::number(0xffff_ffff)),
                            ),
                            assign(1, Expr::unfolded(BinOp::Shr, r(5000), Expr::number(32))),
                            ret(joined()),
                        ],
                    )],
                )
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(paired([0, 1].into()), Verdict::Proved);
    assert!(not_proved(&paired(BTreeSet::new())));
}

#[test]
fn a_32_bit_frame_address_is_the_64_bit_one_on_a_narrow_stack() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A 32-bit frame address computed in 32 bits, which a 64-bit one
    // equals only on an architecture whose stack is 32 bits wide.
    let framed32 = |narrow: bool| {
        let low = |expr: Expr| Expr::unfolded(BinOp::And, expr, Expr::number(0xffff_ffff));
        check(
            &Application {
                narrow_stack: narrow.then_some(13),
                stack_entries: (if narrow { 13 } else { 4 }, Default::default()),
                narrow_registers: if narrow { [13].into() } else { BTreeSet::new() },
                ..application(
                    vec![block(
                        0,
                        vec![
                            store(
                                low(Expr::unfolded(BinOp::Add, low(r(13)), Expr::number(16))),
                                r(1),
                            ),
                            ret(Expr::number(0)),
                        ],
                    )],
                    vec![block(
                        0,
                        vec![store(plus(13, 16), r(1)), ret(Expr::number(0))],
                    )],
                )
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(framed32(true), Verdict::Proved);
    assert!(not_proved(&framed32(false)));
}

#[test]
fn a_frame_pointer_of_an_earlier_block_stays_clear_of_the_ends_of_memory() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The same address through a frame pointer set in an earlier block: the
    // second block needs the stack pointer still clear of the address
    // space's ends, which holds where only constants have moved it.
    let later32 = |entries: [Vec<Option<i64>>; 2]| {
        let low = |expr: Expr| Expr::unfolded(BinOp::And, expr, Expr::number(0xffff_ffff));
        let frame = assign(5, low(plus(13, -4)));
        let mut application = application(
            vec![
                block(0, vec![frame.clone(), br(1)]),
                block(
                    1,
                    vec![
                        store(
                            low(Expr::unfolded(
                                BinOp::Add,
                                low(r(5)),
                                Expr::number(-4i64 as u64),
                            )),
                            r(1),
                        ),
                        ret(Expr::number(0)),
                    ],
                ),
            ],
            vec![
                block(0, vec![frame, br(1)]),
                block(1, vec![store(plus(13, -8), r(1)), ret(Expr::number(0))]),
            ],
        );
        application.narrow_stack = Some(13);
        application.narrow_registers = [13].into();
        application.stack_entries = (13, entries);
        check(&application, 50_000_000, 1_000_000_000)
    };
    let unmoved = vec![Some(0), Some(0)];
    assert_eq!(later32([unmoved.clone(), unmoved]), Verdict::Proved);
    assert_eq!(later32([Vec::new(), Vec::new()]), Verdict::Proved);
}

#[test]
fn a_slot_reached_below_pushes_is_the_one_reached_from_the_entry() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A slot one side reaches below pushes in two blocks and the other from the entry:
    // the blocks agree only knowing how far apart the stack pointers start, from
    // the stack entries or the address put over the entry values.
    let pushed = |entries: [Vec<Option<i64>>; 2]| {
        let push = || assign(4, plus(4, -8));
        let mut application = application(
            vec![
                block(0, vec![push(), push(), br(1)]),
                block(1, vec![push(), store(r(4), r(1)), ret(Expr::number(0))]),
            ],
            vec![
                block(0, vec![br(1)]),
                block(1, vec![store(plus(4, -24), r(1)), ret(Expr::number(0))]),
            ],
        );
        application.stack_entries = (4, entries);
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(
        pushed([vec![Some(0), Some(-16)], vec![Some(0), Some(0)]]),
        Verdict::Proved
    );
    assert_eq!(
        pushed([Vec::new(), vec![Some(0), Some(0)]]),
        Verdict::Proved
    );
    let push = || assign(4, plus(4, -8));
    assert!(not_proved(&verdict(
        vec![
            block(0, vec![push(), push(), br(1)]),
            block(1, vec![push(), store(r(4), r(1)), ret(Expr::number(0))]),
        ],
        vec![
            block(0, vec![br(1)]),
            block(1, vec![store(plus(4, -16), r(1)), ret(Expr::number(0))]),
        ],
    )));
}

#[test]
fn a_scratch_register_a_call_passes_by_is_no_argument() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A value moved out of a register a call of unknown floating-point
    // arguments reads unnamed: the same call only when the register holds
    // scratch the call passes by.
    let passed_by = |scratch: BTreeMap<(u64, usize), BTreeSet<RegisterIndex>>| {
        let lanes = || assign(18, Expr::unfolded(BinOp::Add, r(7), Expr::number(1)));
        let mut moved = lanes();
        if let StmtKind::Assign { dest, .. } = &mut moved.kind {
            dest.index = vlk_ir::ir::VARIABLE_BASE;
        }
        let mut application = application(
            vec![block(0, vec![lanes(), call(), ret(Expr::number(0))])],
            vec![block(0, vec![moved, call(), ret(Expr::number(0))])],
        );
        application.scratch_reads = scratch;
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(passed_by([((0, 1), [18].into())].into()), Verdict::Proved);
    assert!(not_proved(&passed_by(BTreeMap::new())));
}

#[test]
fn a_mask_wider_than_a_loaded_byte_may_go_in_a_later_block() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A mask a later block drops from a sum of a register a byte load assigned: the
    // blocks agree only knowing the register keeps within a byte, which no
    // differing expression says.
    let byte = Expr::load(Expr::number(0x4000), 1);
    let within = |load: Expr| {
        let sum = || assign(2, plus(1, 1));
        let application = application(
            vec![
                block(0, vec![assign(1, load.clone()), br(1)]),
                block(
                    1,
                    vec![
                        sum(),
                        ret(Expr::unfolded(BinOp::And, r(2), Expr::number(0x1ff))),
                    ],
                ),
            ],
            vec![
                block(0, vec![assign(1, load), br(1)]),
                block(1, vec![sum(), ret(r(2))]),
            ],
        );
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(within(byte.clone()), Verdict::Proved);
    let Expr::Load { addr, .. } = byte else {
        unreachable!()
    };
    assert!(not_proved(&within(Expr::Load {
        addr,
        width: 2,
        signed: false,
    })));
}

#[test]
fn what_a_call_leaves_in_a_register_it_clobbers_may_be_undefined() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A register a call clobbers, read to keep its upper bits beside a new
    // low byte and then stored: the rewrite reads an undefined value in its
    // place, which may be what the call left.
    let kept = |undefined: bool| {
        let low = |upper: Expr| {
            Expr::unfolded(
                BinOp::Or,
                Expr::unfolded(BinOp::And, upper, Expr::number(!0xff)),
                Expr::number(1),
            )
        };
        let upper = if undefined {
            Expr::Apply {
                op: vlk_ir::ir::Operation::Undefined,
                args: Box::default(),
            }
        } else {
            r(2)
        };
        let stored = |value: Expr| {
            vec![
                call(),
                assign(1, value),
                store(Expr::number(0x4000), r(1)),
                ret(Expr::number(0)),
            ]
        };
        verdict(
            vec![block(0, stored(low(r(1))))],
            vec![block(0, stored(low(upper)))],
        )
    };
    assert_eq!(kept(true), Verdict::Proved);
    assert!(not_proved(&kept(false)));
}

#[test]
fn what_a_call_leaves_is_undefined_through_a_temporary_too() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The same through a temporary lifted code assigns again and again: each
    // assignment pairs with the one in its place on the other side.
    let reused = |first: RegisterIndex, second: RegisterIndex| {
        let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
        let stored = |first: Expr, second: Expr| {
            vec![
                call(),
                assign(20, Expr::load(Expr::number(0x5000), 8)),
                assign(3, r(20)),
                assign(20, Expr::unfolded(BinOp::And, r(3), first)),
                assign(1, r(20)),
                assign(20, Expr::unfolded(BinOp::And, r(3), second)),
                assign(2, r(20)),
                store(Expr::number(0x4000), r(1)),
                store(Expr::number(0x4008), r(2)),
                ret(Expr::number(0)),
            ]
        };
        verdict(
            vec![block(0, stored(r(first), r(second)))],
            vec![block(0, stored(undefined(), undefined()))],
        )
    };
    assert_eq!(reused(1, 2), Verdict::Proved);
    // A register the call keeps holds the value it had, which is no choice.
    assert!(not_proved(&reused(1, 5)));
}

#[test]
fn a_removed_division_is_trusted_not_to_fault() {
    let quotient = || Expr::unfolded(BinOp::DivU, r(1), r(2));
    let slot = || store(plus(4, 8), quotient());
    for faulting_division in [true, false] {
        let application = Application {
            faulting_division,
            ..framed_unfollowed(in_frame(vec![slot()]), in_frame(Vec::new()))
        };
        let Some(Ok(trusted)) = super::dead_stores::check(&application) else {
            panic!("a dead store");
        };
        assert_eq!(
            trusted.contains(&Assumption::FaultingDivision),
            faulting_division
        );
    }
}

#[test]
fn an_argument_one_side_names_narrow_is_on_an_assumption() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let calling = |args| vec![block(0, vec![call_of(Convention::SysV, args), ret(r(0))])];
    let trusts = |width| {
        let named = Some(vec![Expr::reg(7, width)]);
        let application = application(calling(None), calling(named));
        assert_eq!(
            check(&application, 50_000_000, 1_000_000_000),
            Verdict::Proved
        );
        assumed(&application).contains(&Assumption::NarrowArgument)
    };
    assert!(trusts(32));
    assert!(!trusts(64));
}

#[test]
fn reads_of_other_processor_state_give_other_values() {
    use vlk_ir::ir::MachineInstruction::X87Word;
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let read = |status: bool| {
        let dest = RegRef::new(0, 64);
        let word = Stmt::machine(X87Word { status }, Vec::new(), vec![dest]);
        vec![block(0, vec![word.with_origin(Some(0x10)), ret(r(0))])]
    };
    assert_eq!(verdict(read(true), read(true)), Verdict::Proved);
    assert!(not_proved(&verdict(read(true), read(false))));
}

#[test]
fn two_undefined_values_are_not_one_the_original_reads_twice() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    let returned = |read: [Expr; 2], value: Expr| {
        let [first, second] = read;
        let stmts = vec![call(), assign(12, first), assign(13, second), ret(value)];
        vec![block(0, stmts)]
    };
    let compared = |value: Expr| {
        verdict(
            returned([r(1), r(1)], value.clone()),
            returned([undefined(), undefined()], value),
        )
    };
    let same = Expr::select(Cond::Eq, 64, r(12), r(13), Expr::number(1), Expr::number(0));
    assert!(not_proved(&compared(same)));
    assert_eq!(compared(r(12)), Verdict::Proved);
}

#[test]
fn an_undefined_value_copied_on_is_the_originals() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Copies propagated into an expression reading an undefined value: the
    // rewritten side's undefined value may be the original's.
    let propagated = |source: Expr| {
        let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
        let stored = |stmts: Vec<Stmt>| {
            let mut stmts = stmts;
            stmts.extend([store(Expr::number(0x4000), r(12)), ret(Expr::number(0))]);
            stmts
        };
        verdict(
            vec![block(
                0,
                stored(vec![
                    assign(10, source),
                    assign(11, Expr::unfolded(BinOp::And, r(3), r(10))),
                    assign(12, r(11)),
                ]),
            )],
            vec![block(
                0,
                stored(vec![assign(
                    12,
                    Expr::unfolded(BinOp::And, r(3), undefined()),
                )]),
            )],
        )
    };
    assert_eq!(
        propagated(Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new())),
        Verdict::Proved
    );
    assert!(not_proved(&propagated(r(5))));
}

#[test]
fn the_closure_of_a_call_is_compared_wherever_it_is_named() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let closure = Convention::GoAmd64.closure().expect("a register");
    let calling = |args: Option<Vec<Expr>>, closure: Option<Expr>| {
        let call = Call {
            through: Some(r(6)),
            args,
            closure,
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::GoAmd64)
        };
        vec![block(0, vec![call.into(), ret(Expr::number(0))])]
    };
    let unsettled = |closure| calling(None, closure);
    let named = Some(r(closure));
    assert_eq!(
        verdict(unsettled(None), unsettled(named.clone())),
        Verdict::Proved
    );
    assert!(not_proved(&verdict(unsettled(None), unsettled(Some(r(5))))));
    let settled = |args| verdict(unsettled(named.clone()), calling(Some(args), None));
    assert_eq!(settled(vec![r(0), r(closure)]), Verdict::Proved);
    assert!(not_proved(&settled(vec![r(5), r(closure)])));
    assert!(matches!(settled(vec![r(0)]), Verdict::Unchecked(_)));
}

/// Whichever side names what a call passes, both hand its callee the same addresses.
#[test]
fn a_call_named_on_one_side_hands_out_the_frame_on_both() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let closure = Convention::GoAmd64.closure().expect("a register");
    // A slot's address goes out in `register`, and a load through what the call returns may
    // then read the frame.
    let function = |register: RegisterIndex, call: Call, result: Expr| {
        vec![block(
            0x1000,
            vec![
                assign(4, plus(4, -32)),
                assign(register, plus(4, 8)),
                Stmt {
                    at: Some(0x1008),
                    kind: StmtKind::Call(Box::new(call)),
                },
                store(plus(4, 16), r(9)),
                ret(result),
            ],
        )]
    };
    let calling = |args: Option<Vec<Expr>>, closure: Option<Expr>| Call {
        through: Some(r(6)),
        args,
        closure,
        ..Call::new(vlk_types::types::CallKind::Invoke, Convention::GoAmd64)
    };
    let read = || load_of(r(10), 8);
    let checked = |register, old: Call, new: Call, result: Expr| {
        let (before, after) = (
            function(register, old, read()),
            function(register, new, result),
        );
        let mut application = followed(before, after);
        let blocks = frame::with_named_calls(&application.before, &application.after);
        application.frame_addresses[0] = frame::partly_followed(&blocks, 4, false, &[]);
        check(&application, 50_000_000, 1_000_000_000)
    };
    let named = || calling(None, Some(r(closure)));
    assert_eq!(
        checked(closure, calling(None, None), named(), read()),
        Verdict::Proved
    );
    // No argument is handed the slot in the register of the first.
    let settled = || calling(Some(vec![r(closure)]), None);
    assert_eq!(checked(0, named(), settled(), read()), Verdict::Proved);
    let other = load_of(plus(10, 8), 8);
    assert!(not_proved(&checked(0, named(), settled(), other)));
}

#[test]
fn an_undefined_value_beside_an_inlined_copy_is_the_originals() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    let stored = |mut stmts: Vec<Stmt>| {
        stmts.extend([store(Expr::number(0x4000), r(12)), ret(Expr::number(0))]);
        vec![block(0, stmts)]
    };
    let inlined = |op: BinOp| {
        let copied = Expr::unfolded(BinOp::And, r(10), undefined());
        verdict(
            stored(vec![assign(10, Expr::load(r(3), 8)), assign(12, copied)]),
            stored(vec![assign(
                12,
                Expr::unfolded(op, Expr::load(r(3), 8), undefined()),
            )]),
        )
    };
    assert_eq!(inlined(BinOp::And), Verdict::Proved);
    assert!(not_proved(&inlined(BinOp::Or)));
}

#[test]
fn an_undefined_value_is_no_particular_value() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The same undefined upper bits folded away, as `simplify` takes an
    // undefined value as zero: the original's upper bits are any value,
    // which the rewritten value, saying they are zero, does not leave open.
    let folded = |byte: u64| {
        let undefined = Expr::Apply {
            op: vlk_ir::ir::Operation::Undefined,
            args: Box::default(),
        };
        let stored = |value: Expr| {
            vec![
                assign(1, value),
                store(Expr::number(0x4000), r(1)),
                ret(Expr::number(0)),
            ]
        };
        verdict(
            vec![block(
                0,
                stored(Expr::unfolded(
                    BinOp::Or,
                    Expr::unfolded(BinOp::And, undefined, Expr::number(!0xff)),
                    Expr::number(1),
                )),
            )],
            vec![block(0, stored(Expr::number(byte)))],
        )
    };
    assert!(not_proved(&folded(1)));
    assert!(not_proved(&folded(2)));
}

#[test]
fn an_undefined_value_stands_for_no_value_computed_from_one() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // An undefined value in place of an expression that reads one: it may be any
    // value, where the expression keeps to some of them. The reverse, a value for the
    // undefined one, is no choice either.
    let masked = |old: Expr, new: Expr| {
        let stored = |value: Expr| {
            vec![
                assign(1, value),
                store(Expr::number(0x4000), r(1)),
                ret(Expr::number(0)),
            ]
        };
        verdict(vec![block(0, stored(old))], vec![block(0, stored(new))])
    };
    let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    assert_eq!(masked(undefined(), undefined()), Verdict::Proved);
    assert!(not_proved(&masked(
        Expr::unfolded(BinOp::And, undefined(), Expr::number(1)),
        undefined()
    )));
    assert!(not_proved(&masked(undefined(), Expr::number(0))));
}

#[test]
fn what_a_call_left_is_undefined_only_where_no_path_sets_the_register() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let later = |set: bool| {
        let read = |upper: Expr| {
            vec![
                assign(
                    1,
                    Expr::unfolded(
                        BinOp::Or,
                        Expr::unfolded(BinOp::And, upper, Expr::number(!0xff)),
                        Expr::number(1),
                    ),
                ),
                store(Expr::number(0x4000), r(1)),
                ret(Expr::number(0)),
            ]
        };
        let first = |set: bool| {
            let mut stmts = vec![call()];
            if set {
                stmts.push(Stmt::brif(Cond::Eq, r(2), Expr::number(0), 2));
            }
            stmts.push(br(1));
            stmts
        };
        let setting = block(2, vec![assign(1, r(3)), br(1)]);
        let undefined = Expr::Apply {
            op: vlk_ir::ir::Operation::Undefined,
            args: Box::default(),
        };
        verdict(
            vec![block(0, first(set)), block(1, read(r(1))), setting.clone()],
            vec![block(0, first(set)), block(1, read(undefined)), setting],
        )
    };
    assert_eq!(later(false), Verdict::Proved);
    assert!(not_proved(&later(true)));
}

#[test]
fn a_counter_leaves_its_loop_at_the_bound() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A loop counter counting from zero while below 16, which leaves the
    // loop at 16: the blocks agree that it is 16 there only knowing
    // it stays at or below the bound the branch compares it with.
    let counted = |returned: u64| {
        let blocks = |last: Expr| {
            vec![
                block(0, vec![assign(1, Expr::number(0)), br(10)]),
                block(10, vec![Stmt::brif(Cond::Cc, r(1), Expr::number(16), 20)]),
                block(30, vec![ret(last)]),
                block(20, vec![assign(1, plus(1, 1)), br(10)]),
            ]
        };
        let application = application(blocks(r(1)), blocks(Expr::number(returned)));
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(counted(16), Verdict::Proved);
    assert!(not_proved(&counted(15)));
}

#[test]
fn a_copy_of_a_counter_keeps_its_bound() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The counter copied when the loop ends and then overwritten: a later
    // block drops a mask from a sum it computes from the copy only knowing
    // the copy keeps the counter's bound.
    let copied = |mask: u64| {
        let blocks = |last: Expr| {
            vec![
                block(0, vec![assign(1, Expr::number(0)), br(10)]),
                block(10, vec![Stmt::brif(Cond::Cc, r(1), Expr::number(16), 20)]),
                block(
                    30,
                    vec![assign(2, r(1)), assign(1, Expr::number(99)), br(40)],
                ),
                block(40, vec![assign(3, plus(2, 1)), ret(last)]),
                block(20, vec![assign(1, plus(1, 1)), br(10)]),
            ]
        };
        let application = application(
            blocks(Expr::unfolded(BinOp::And, r(3), Expr::number(mask))),
            blocks(r(3)),
        );
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(copied(0x1f), Verdict::Proved);
    assert!(!matches!(copied(0xf), Verdict::Proved));
}

#[test]
fn a_loaded_word_masked_again_is_the_loaded_word() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A 32-bit load masked to its low 32 bits twice, in two blocks, where
    // the rewrite keeps the load alone in another register: the blocks
    // agree only joining the masked registers to the loaded one.
    let extended = |mask: u64| {
        let load = Expr::load(Expr::number(0x4000), 4);
        let before = vec![
            block(
                0,
                vec![
                    assign(1, load.clone()),
                    assign(2, Expr::unfolded(BinOp::And, r(1), Expr::number(mask))),
                    br(10),
                ],
            ),
            block(
                10,
                vec![
                    assign(
                        3,
                        Expr::unfolded(BinOp::And, r(2), Expr::number(0xffff_ffff)),
                    ),
                    br(20),
                ],
            ),
            block(20, vec![ret(r(3))]),
        ];
        let after = vec![
            block(0, vec![assign(5, load), br(10)]),
            block(10, vec![br(20)]),
            block(20, vec![ret(r(5))]),
        ];
        let application = application(before, after);
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(extended(0xffff_ffff), Verdict::Proved);
    assert!(not_proved(&extended(0xffff)));
}

#[test]
fn a_byte_zero_on_both_paths_is_stored_as_zero() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A byte stored after two paths that each leave the register's low
    // byte zero, one testing it and one setting it: the store's block
    // agrees that the byte is zero only from the low bits.
    let zero_byte = |stored: u64| {
        let blocks = |value: Expr| {
            vec![
                block(
                    0,
                    vec![Stmt::brif(
                        Cond::Eq,
                        Expr::unfolded(BinOp::And, r(0), Expr::number(0xff)),
                        Expr::number(0),
                        20,
                    )],
                ),
                block(10, vec![assign(0, Expr::number(0)), br(20)]),
                block(
                    20,
                    vec![
                        Stmt::store(Expr::number(0x4000), value, 1),
                        ret(Expr::number(0)),
                    ],
                ),
            ]
        };
        let application = application(blocks(r(0)), blocks(Expr::number(stored)));
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(zero_byte(0), Verdict::Proved);
    assert!(not_proved(&zero_byte(1)));
}

#[test]
fn a_value_between_equal_bounds_is_the_bound() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A value past a signed check that it is at least 4 and then at most 4
    // unsigned: the last block agrees that it is 4 only knowing the
    // signed bound the first branch leaves.
    let pinned = |returned: u64| {
        let branch = |cond, target| Stmt::brif(cond, r(1), Expr::number(4), target);
        let blocks = |last: Expr| {
            vec![
                block(0, vec![branch(Cond::Lt, 40)]),
                block(10, vec![branch(Cond::Ls, 20)]),
                block(15, vec![ret(Expr::number(0))]),
                block(20, vec![ret(last)]),
                block(40, vec![ret(Expr::number(0))]),
            ]
        };
        let application = application(blocks(r(1)), blocks(Expr::number(returned)));
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(pinned(4), Verdict::Proved);
    assert!(not_proved(&pinned(3)));
}

#[test]
fn a_word_found_not_negative_needs_no_sign_extension() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A 32-bit load a branch checks is not negative: a later block sets the low bit and
    // drops the sign extension only knowing the check's bound; setting the sign bit
    // instead is no such rewrite.
    let nonnegative = |bit: u64| {
        let blocks = |last: Expr| {
            vec![
                block(
                    0,
                    vec![
                        assign(1, Expr::load(Expr::number(0x4000), 4)),
                        Stmt::brif(
                            Cond::Lt,
                            Expr::unfolded(BinOp::And, r(1), Expr::number(0xffff_ffff)),
                            Expr::number(0),
                            40,
                        ),
                    ],
                ),
                block(10, vec![br(20)]),
                block(
                    20,
                    vec![
                        assign(
                            2,
                            Expr::unfolded(BinOp::Or, Expr::reg(1, 32), Expr::number(bit)),
                        ),
                        ret(last),
                    ],
                ),
                block(40, vec![ret(Expr::number(0))]),
            ]
        };
        let application = application(
            blocks(Expr::SignExtend {
                value: Box::new(r(2)),
                width: 4,
            }),
            blocks(r(2)),
        );
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(nonnegative(1), Verdict::Proved);
    assert!(not_proved(&nonnegative(0x8000_0000)));
}

#[test]
fn a_loaded_word_found_not_negative_needs_no_sign_extension() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The same with the low bit set on the whole register: dropping the
    // sign extension also needs the load's upper 32 bits zero, which on an
    // architecture with 64-bit addresses a 32-bit mask candidate says.
    let loaded32 = |bit: u64| {
        let blocks = |last: Expr| {
            vec![
                block(
                    0,
                    vec![
                        assign(1, Expr::load(Expr::number(0x4000), 4)),
                        Stmt::brif(
                            Cond::Lt,
                            Expr::unfolded(BinOp::And, r(1), Expr::number(0xffff_ffff)),
                            Expr::number(0),
                            40,
                        ),
                    ],
                ),
                block(10, vec![br(20)]),
                block(
                    20,
                    vec![
                        assign(1, Expr::unfolded(BinOp::Or, r(1), Expr::number(bit))),
                        ret(last),
                    ],
                ),
                block(40, vec![ret(Expr::number(0))]),
            ]
        };
        let application = application(
            blocks(Expr::SignExtend {
                value: Box::new(r(1)),
                width: 4,
            }),
            blocks(r(1)),
        );
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(loaded32(1), Verdict::Proved);
    assert!(not_proved(&loaded32(0x8000_0000)));
}

#[test]
fn a_result_address_register_is_read_unless_the_callee_takes_none() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A value left in x8 before a call that reads it as a result address
    // unless the callee is known to take none.
    let checked = |calling: Stmt| {
        let application = Application {
            ..application(
                vec![
                    block(0, vec![assign(8, Expr::number(5)), calling.clone()]),
                    block(1, vec![ret(Expr::number(0))]),
                ],
                vec![
                    block(0, vec![calling]),
                    block(1, vec![ret(Expr::number(0))]),
                ],
            )
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    for convention in [Convention::Aapcs64, Convention::AppleArm64] {
        let calling = |target: Option<u64>, clobbers: Option<&[RegisterIndex]>| {
            let mut calling = call();
            if let StmtKind::Call(call) = &mut calling.kind {
                call.convention = convention;
                call.target = target;
                call.through = target.is_none().then(|| Expr::number(0x3000));
                call.clobbers = clobbers.map(|changed| changed.iter().copied().collect());
            }
            calling
        };
        let direct = calling(Some(0x2000), None);
        assert!(not_proved(&checked(direct.clone())));
        let mut known = direct;
        known.call_mut().expect("a call").result_address_known = true;
        assert_eq!(checked(known), Verdict::Proved);
        // Through a pointer, only a function known to keep the register takes none in it.
        for (clobbers, proved) in [
            (Some(&[0, 16, 17, 30][..]), true),
            (Some(&[0, 8, 16, 17, 30]), false),
            (None, false),
        ] {
            let verdict = checked(calling(None, clobbers));
            assert_eq!(verdict == Verdict::Proved, proved, "{verdict:?}");
        }
    }
}

#[test]
fn a_division_by_zero_the_original_has_not_is_refuted() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    assert!(not_proved(&verdict(
        vec![block(0, vec![ret(r(0))])],
        vec![block(
            0,
            vec![
                assign(2, Expr::unfolded(BinOp::DivU, r(0), Expr::number(0))),
                ret(r(0))
            ]
        )],
    )));
}

#[test]
fn a_value_loaded_before_stores_to_other_bytes_is_loaded_after_them() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let checked = |first: Stmt| {
        let blocks = |returned: Expr| {
            vec![
                block(0, vec![assign(0, load_of(plus(4, 8), 8)), br(1)]),
                block(
                    1,
                    vec![first.clone(), store(plus(4, 16), r(1)), ret(returned)],
                ),
            ]
        };
        verdict(blocks(load_of(plus(4, 8), 8)), blocks(r(0)))
    };
    assert_eq!(checked(store(plus(4, 0), r(2))), Verdict::Proved);
    for other in [
        store(plus(4, 12), r(2)),
        store(r(5), r(2)),
        assign(4, plus(4, -16)),
    ] {
        assert!(not_proved(&checked(other)));
    }
}

#[test]
fn a_test_an_earlier_branch_decides_may_go() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The shift count is at most 52 past the branch, so the test of it
    // against 64 is dropped; the count is assigned in the block itself.
    let count = Expr::unfolded(BinOp::Sub, Expr::number(1075), r(1));
    let shifted = |count: Expr| Expr::unfolded(BinOp::Shl, Expr::number(1), count);
    let tested = |count: Expr| {
        Expr::choice(
            Cond::Cc,
            count.clone(),
            Expr::number(64),
            shifted(Expr::unfolded(BinOp::And, count, Expr::number(63))),
            Expr::number(0),
        )
    };
    let blocks = |bound: u64, value: Expr| {
        vec![
            block(
                0,
                vec![Stmt::brif(
                    Cond::Cs,
                    Expr::unfolded(BinOp::Sub, r(1), Expr::number(1023)),
                    Expr::number(bound),
                    2,
                )],
            ),
            block(1, vec![assign(1, count.clone()), assign(0, value)]),
            block(2, vec![ret(r(0))]),
        ]
    };
    assert!(matches!(
        verdict(blocks(52, tested(r(1))), blocks(52, shifted(r(1)))),
        Verdict::Proved
    ));
    assert!(not_proved(&verdict(
        blocks(5000, tested(r(1))),
        blocks(5000, shifted(r(1)))
    )));
}

#[test]
fn a_choice_an_earlier_branch_decides_may_go() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The value for 0 goes where a branch on the way there excludes it.
    let count = || {
        let op = vlk_ir::ir::Operation::CountTrailingZeros(64);
        Expr::apply(op, vec![r(1)])
    };
    let chosen = || Expr::choice(Cond::Eq, r(1), Expr::number(0), Expr::number(7), count());
    let blocks = |excluded: u64, value: Expr| {
        vec![
            block(0, vec![when(Cond::Eq, r(1), excluded, 2)]),
            block(
                1,
                vec![
                    store(plus(4, 16), r(1)),
                    store(r(3), Expr::unfolded(BinOp::Add, value, r(5))),
                ],
            ),
            block(2, vec![ret(r(1))]),
        ]
    };
    let compared = |excluded| verdict(blocks(excluded, chosen()), blocks(excluded, count()));
    assert_eq!(compared(0), Verdict::Proved);
    assert!(not_proved(&compared(1)));
    let application = application(blocks(0, chosen()), blocks(0, count()));
    let (candidates, _) = super::candidates::candidates(&application, true);
    let other = Expr::holds(Cond::Ne, 64, r(1), Expr::number(0));
    assert!(candidates.contains(&(other, Expr::number(1))));
}

#[test]
fn a_test_two_ways_that_meet_decide_may_go() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A value that is two, or no less than `least`, and no more than two.
    let blocks = |least: u64, last: Stmt| {
        let test = |cond, value| Stmt::brif(cond, r(1), Expr::number(value), 3);
        vec![
            block(0, vec![test(Cond::Eq, 2)]),
            block(1, vec![test(Cond::Cs, least)]),
            block(2, vec![ret(Expr::number(0))]),
            block(3, vec![Stmt::brif(Cond::Hi, r(1), Expr::number(2), 6)]),
            block(4, vec![last]),
            block(5, vec![ret(Expr::number(1))]),
            block(6, vec![ret(Expr::number(2))]),
        ]
    };
    let tested = || Stmt::brif(Cond::Ne, r(1), Expr::number(2), 6);
    let decided = || Stmt::brif(Cond::Ne, Expr::number(0), Expr::number(0), 6);
    let compared = |least| verdict(blocks(least, tested()), blocks(least, decided()));
    assert_eq!(compared(3), Verdict::Proved);
    assert!(not_proved(&compared(1)));
    let application = application(blocks(3, tested()), blocks(3, decided()));
    let (candidates, _) = super::candidates::candidates(&application, true);
    let least = Expr::holds(Cond::Cs, 64, r(1), Expr::number(2));
    assert!(candidates.contains(&(least, Expr::number(1))));
}

#[test]
fn a_candidate_a_guessed_model_dropped_is_kept_when_checked_again() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A loop multiplies by a register set before it; the rewrite multiplies
    // by the constant. Abstracted, the two products are unrelated, and a
    // model of that drops the equation the proof needs.
    let blocks = |factor: Expr| {
        vec![
            block(0, vec![assign(10, Expr::number(0x19_660d))]),
            block(
                1,
                vec![
                    assign(
                        0,
                        Expr::unfolded(
                            BinOp::Add,
                            Expr::unfolded(BinOp::Mul, r(0), factor),
                            Expr::number(0x3c6e_f35f),
                        ),
                    ),
                    Stmt::brif(Cond::Ne, r(0), Expr::number(0), 1),
                ],
            ),
            block(2, vec![ret(r(0))]),
        ]
    };
    assert!(matches!(
        verdict(blocks(r(10)), blocks(Expr::number(0x19_660d))),
        Verdict::Proved
    ));
    assert!(not_proved(&verdict(
        blocks(r(10)),
        blocks(Expr::number(0x19_660e))
    )));
}

#[test]
fn a_register_holding_a_constant_through_a_loop_is_the_constant() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A loop multiplies by a register set before it; the rewrite puts the
    // constant in its place and drops a mask the product then needs not.
    let low = |value: Expr| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let digits = Expr::unfolded(BinOp::And, r(2), Expr::number(0x3fff));
    let original = low(Expr::unfolded(BinOp::Mul, digits.clone(), low(r(15))));
    let rewritten = Expr::unfolded(BinOp::Mul, digits, Expr::number(0x147b));
    let blocks = |set: u64, product: Expr| {
        vec![
            block(0, vec![assign(15, Expr::number(set))]),
            block(
                1,
                vec![
                    assign(2, Expr::unfolded(BinOp::Shr, product, Expr::number(17))),
                    Stmt::brif(Cond::Ne, r(2), Expr::number(0), 1),
                ],
            ),
            block(2, vec![ret(r(2))]),
        ]
    };
    assert!(matches!(
        verdict(
            blocks(0x147b, original.clone()),
            blocks(0x147b, rewritten.clone())
        ),
        Verdict::Proved
    ));
    assert!(not_proved(&verdict(
        blocks(0x147c, original),
        blocks(0x147c, rewritten)
    )));
}

#[test]
fn a_copy_one_side_lacks_is_the_masked_original() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A loop counts in a register that holds a byte; the rewrite drops the
    // copy that masks it and reads the counter itself.
    let byte = |value: Expr| Expr::unfolded(BinOp::And, value, Expr::number(0xff));
    let load = Expr::load(plus(4, 0x17), 1);
    let scaled = |index: RegisterIndex| Expr::unfolded(BinOp::Shl, r(index), Expr::number(4));
    let blocks = |next: Expr, copied: bool| {
        let mut body = vec![Stmt::store(
            plus(4, 0x17),
            Expr::unfolded(BinOp::Add, r(10), Expr::number(1)),
            1,
        )];
        if copied {
            body.push(assign(11, byte(r(10))));
        }
        body.push(store(plus(4, 0x20), scaled(if copied { 11 } else { 10 })));
        body.push(assign(10, next));
        body.push(Stmt::brif(Cond::Ne, byte(r(10)), Expr::number(4), 1));
        vec![
            block(0, vec![assign(10, Expr::number(0))]),
            block(1, body),
            block(2, vec![ret(Expr::number(0))]),
        ]
    };
    assert!(matches!(
        verdict(blocks(load.clone(), true), blocks(load, false)),
        Verdict::Proved
    ));
    let wide = Expr::load(plus(4, 0x17), 4);
    assert!(not_proved(&verdict(
        blocks(wide.clone(), true),
        blocks(wide, false)
    )));
}

#[test]
fn a_reply_with_an_error_decides_nothing_and_leaves_the_next_reply_its_own() {
    if !vlk_smt::smt::z3_available("solver replies") {
        return;
    }
    let mut solver = Solver::start().expect("z3");
    let undeclared = "(declare-const x (_ BitVec 8))\n(assert (= y #x00))\n";
    assert!(matches!(
        solver.answer(undeclared, 1_000_000, Strategy::WordLevel, &["x"]),
        Reply::Unknown(_)
    ));
    let refuted = "(declare-const x (_ BitVec 8))\n(assert (= x (bvadd x #x01)))\n";
    assert!(matches!(
        solver.answer(refuted, 1_000_000, Strategy::WordLevel, &[]),
        Reply::Unsat
    ));
    let held = "(declare-const p Bool)\n(assert p)\n";
    assert!(matches!(
        solver.answer(held, 1_000_000, Strategy::WordLevel, &["p"]),
        Reply::Sat(values) if values == [true]
    ));
}

#[test]
fn a_time_limit_leaves_what_it_cuts_short_undecided_and_never_refuted() {
    if !vlk_smt::smt::z3_available("time limit") {
        return;
    }
    let renamed = |k| {
        application(
            vec![
                block(0, vec![assign(10, plus(0, 1)), br(1)]),
                block(1, vec![ret(r(10))]),
            ],
            vec![
                block(0, vec![assign(11, plus(0, k)), br(1)]),
                block(1, vec![ret(r(11))]),
            ],
        )
    };
    let limited = |application: &Application, seconds| {
        check_measured(application, 50_000_000, 1_000_000_000, seconds, None).verdict
    };
    for seconds in [None, Some(600)] {
        assert_eq!(limited(&renamed(1), seconds), Verdict::Proved);
        assert!(not_proved(&limited(&renamed(2), seconds)));
    }
    for k in [1, 2] {
        let Verdict::Unknown { reason, .. } = limited(&renamed(k), Some(0)) else {
            panic!("a verdict without time for a query");
        };
        assert_eq!(reason, "time limit of 0 s");
    }
    // A store that differs only after half a million turns of a loop: the
    // equations refute it at once, and the Horn clauses need more work than
    // their limit leaves them. What the equations found before the limit stands.
    let deep = |stored: Expr| {
        vec![
            block(0, vec![assign(1, Expr::number(0))]),
            block(
                1,
                vec![
                    store(Expr::number(0x1000), stored),
                    assign(1, plus(1, 1)),
                    Stmt::brif(Cond::Ne, r(1), Expr::number(0x10_0000), 1),
                ],
            ),
            block(2, vec![ret(Expr::number(0))]),
        ]
    };
    let refuted = application(
        deep(Expr::number(0)),
        deep(select(
            Cond::Eq,
            r(1),
            Expr::number(0x8_0000),
            Expr::number(1),
            Expr::number(0),
        )),
    );
    // The Horn clauses get a bound on their work far below what they need, which no
    // load of the machine changes.
    assert!(not_proved(
        &check_measured(&refuted, 50_000_000, 1_000_000, None, None).verdict
    ));
    let mut unmodeled = renamed(1);
    unmodeled.unmodeled = Some("the pass changed where exceptions unwind to");
    assert!(matches!(
        limited(&unmodeled, Some(0)),
        Verdict::Unchecked(_)
    ));
}

#[test]
fn the_work_counted_for_a_check_is_the_same_each_time() {
    if !vlk_smt::smt::z3_available("counted work") {
        return;
    }
    let changed = application(
        vec![
            block(0, vec![assign(10, plus(0, 1)), br(1)]),
            block(1, vec![ret(r(10))]),
        ],
        vec![
            block(0, vec![assign(11, plus(0, 2)), br(1)]),
            block(1, vec![ret(r(11))]),
        ],
    );
    let counted = || {
        check_measured(&changed, 50_000_000, 1_000_000_000, None, None)
            .stats
            .units
    };
    let first = counted();
    assert!(first > 0);
    assert_eq!(counted(), first);
    assert_eq!(super::solver::units("(:rlimit 89129)"), Some(89129));
    assert_eq!(super::solver::units("unsat"), None);
}

#[test]
fn a_group_of_invariant_candidates_left_undecided_is_split_rather_than_bounded() {
    if !vlk_smt::smt::z3_available("invariant groups") {
        return;
    }
    // r5 and r6 are sums the two sides write in the other order, which the loop
    // keeps; nothing reads them, and the function returns r0, which both sides
    // leave as it entered. A limit of ten units, and of one for the first
    // attempt at a tenth of it, leaves every query of the word-level and integer
    // strategies undecided, as a hard member leaves a group.
    let function = |swapped: bool| {
        let sum = |a: RegisterIndex, b: RegisterIndex| {
            let (a, b) = if swapped { (b, a) } else { (a, b) };
            Expr::unfolded(BinOp::Add, r(a), r(b))
        };
        vec![
            block(0, vec![assign(5, sum(2, 3)), assign(6, sum(7, 8)), br(1)]),
            block(
                1,
                vec![
                    assign(1, plus(1, -1)),
                    Stmt::brif(Cond::Ne, r(1), Expr::number(0), 1),
                ],
            ),
            block(2, vec![ret(r(0))]),
        ]
    };
    let Check { verdict, .. } = check_measured(
        &application(function(false), function(true)),
        10,
        1_000_000_000,
        None,
        None,
    );
    assert_eq!(verdict, Verdict::Proved);
}

#[test]
fn a_solver_past_its_deadline_stops_a_running_query_and_asks_no_more() {
    if !vlk_smt::smt::z3_available("solver deadline") {
        return;
    }
    let easy = "(declare-const x (_ BitVec 8))\n(assert (= x (bvadd x #x01)))\n";
    // That a product of remainders has the remainder of the product,
    // without a limit on solver work: far longer than the test waits.
    let hard = "(declare-const a (_ BitVec 64))\n(declare-const b (_ BitVec 64))\n\
        (declare-const c (_ BitVec 64))\n\
        (assert (bvult a #x0000000100000000))\n(assert (bvult b #x0000000100000000))\n\
        (assert (bvult #x0000000000000001 c))\n\
        (assert (distinct (bvurem (bvmul (bvurem a c) (bvurem b c)) c) (bvurem (bvmul a b) c)))\n";
    let started = std::time::Instant::now();
    let deadline = started + std::time::Duration::from_secs(2);
    let mut solver = Solver::start_until(Some(deadline)).expect("z3");
    assert!(!solver.expired());
    assert!(matches!(
        solver.answer(easy, 1_000_000, Strategy::WordLevel, &[]),
        Reply::Unsat
    ));
    assert!(matches!(
        solver.answer(hard, u64::from(u32::MAX), Strategy::WordLevel, &[]),
        Reply::Unknown(_)
    ));
    assert!(started.elapsed() < std::time::Duration::from_secs(30));
    assert!(solver.expired());
    assert!(matches!(
        solver.answer(easy, 1_000_000, Strategy::WordLevel, &[]),
        Reply::Unknown(reason) if reason == "time limit"
    ));
    assert!(matches!(
        solver.horn("(check-sat)", 1_000_000),
        Reply::Unknown(reason) if reason == "time limit"
    ));
    assert!(!Solver::start().expect("z3").expired());
}

#[test]
fn a_refutation_whose_state_was_not_looked_for_in_time_is_undecided() {
    if !vlk_smt::smt::z3_available("a refutation out of time") {
        return;
    }
    let refuted = Verdict::NotProved {
        what: "the result".to_owned(),
        state: String::new(),
    };
    let unsure = refuted.clone().unsure("a reason");
    let mut solver = Solver::start().expect("z3");
    assert_eq!(super::in_time(refuted.clone(), &solver, Some(60)), refuted);
    solver.cut_short = true;
    assert!(matches!(
        super::in_time(refuted, &solver, Some(60)),
        Verdict::Unknown { what, .. } if what == "the result"
    ));
    assert_eq!(super::in_time(unsure.clone(), &solver, Some(60)), unsure);
}

#[test]
fn clauses_asked_ahead_are_solved_while_the_solver_answers() {
    if !vlk_smt::smt::z3_available("clauses asked ahead") {
        return;
    }
    let satisfiable = "(set-logic HORN)\n(declare-fun p (Int) Bool)\n\
                       (assert (forall ((x Int)) (=> (= x 0) (p x))))\n\
                       (assert (forall ((x Int)) (=> (and (p x) (< x 0)) false)))\n(check-sat)\n";
    let refuted = "(set-logic HORN)\n(declare-fun p (Int) Bool)\n\
                   (assert (forall ((x Int)) (=> (= x 0) (p x))))\n\
                   (assert (forall ((x Int)) (=> (and (p x) (= x 0)) false)))\n(check-sat)\n";
    let easy = "(declare-const x (_ BitVec 8))\n(assert (= x (bvadd x #x01)))\n";

    let mut solver = Solver::start().expect("z3");
    assert!(!solver.horn_settled() && !solver.horn_awaited());
    solver.horn_ahead(satisfiable, 1_000_000);
    assert!(matches!(
        solver.answer(easy, 1_000_000, Strategy::WordLevel, &[]),
        Reply::Unsat
    ));
    assert!(solver.horn_awaited() && solver.horn_settled());
    assert_eq!(solver.stats.queries[2], 1);
    // The reply is kept as one asked for at once is.
    assert!(matches!(solver.horn(satisfiable, 1_000_000), Reply::Sat(_)));
    assert_eq!(solver.stats.queries[2], 1);

    let mut solver = Solver::start().expect("z3");
    solver.horn_ahead(refuted, 1_000_000);
    assert!(!solver.horn_awaited() && !solver.horn_settled());
    assert!(matches!(solver.horn(refuted, 1_000_000), Reply::Unsat));

    let mut solver = Solver::start().expect("z3");
    solver.horn_ahead(satisfiable, 1_000_000);
    solver.horn_dropped();
    assert!(!solver.horn_awaited());
    assert_eq!(solver.stats.queries[2], 0);
}

#[test]
fn a_solver_that_reports_a_fault_of_its_own_has_not_answered() {
    let fault =
        "ASSERTION VIOLATION\nFile: mbp_arrays.cpp\nLine: 344\nUNEXPECTED CODE WAS REACHED.";
    let lines = |text: &str| -> Vec<String> { text.lines().map(str::to_owned).collect() };
    assert_eq!(solver::whole(&lines("unsat")), Ok("unsat".to_owned()));
    assert_eq!(
        horn::parts("sat\n(\n)\n(:rlimit 7)\n"),
        Some(("sat", "(\n)", 7))
    );
    // Clauses without a model answer the request for one with an error.
    let refuted = "unsat\n(error \"line 9 column 10: model is not available\")\n(:rlimit 7)\n";
    assert_eq!(
        horn::parts(refuted).map(|(answer, ..)| answer),
        Some("unsat")
    );
    for answer in ["sat", "unsat"] {
        for printed in [
            format!("{fault}\n{answer}"),
            format!("{answer}\n{fault}"),
            format!("{answer}\n{fault}\n{answer}"),
        ] {
            assert!(solver::whole(&lines(&printed)).is_err(), "{printed}");
            assert_eq!(horn::parts(&format!("{printed}\n(:rlimit 7)")), None);
        }
        // The process ended before it counted its work.
        assert_eq!(horn::parts(answer), None);
        assert_eq!(horn::parts(&format!("{answer}\n(\n)")), None);
    }
}

#[test]
fn a_solver_past_its_memory_leaves_the_query_undecided_and_answers_the_next() {
    if !vlk_smt::smt::z3_available("solver memory") {
        return;
    }
    let easy = "(declare-const x (_ BitVec 8))\n(assert (= x (bvadd x #x01)))\n";
    // z3 takes more than this for the remainders of 64-bit products.
    let hard = "(declare-const a (_ BitVec 64))\n(declare-const b (_ BitVec 64))\n\
        (declare-const c (_ BitVec 64))\n\
        (assert (distinct (bvurem (bvmul (bvurem a c) (bvurem b c)) c) (bvurem (bvmul a b) c)))\n";
    let started = std::time::Instant::now();
    let mut solver = Solver::start_within(None, 20).expect("z3");
    solver.assumed.insert(Assumption::PlainLoads);
    assert!(matches!(
        solver.answer(hard, u64::from(u32::MAX), Strategy::WordLevel, &[]),
        Reply::Unknown(_)
    ));
    // What the check goes on to prove still rests on what it took on trust before.
    assert!(solver.assumed.contains(&Assumption::PlainLoads));
    assert!(started.elapsed() < std::time::Duration::from_secs(60));
    assert!(matches!(
        solver.answer(easy, 1_000_000, Strategy::WordLevel, &[]),
        Reply::Unsat
    ));
}

fn framed(before: Vec<Block>, after: Vec<Block>) -> Application {
    const SP: RegisterIndex = 4;
    let frames = Frames {
        before: stack_offsets(&before, SP, &[]).expect("the original's stack pointer"),
        after: stack_offsets(&after, SP, &[]).expect("the rewritten stack pointer"),
    };
    Application {
        private_frame: Some(SP),
        frames: Some(frames),
        stack_entries: (SP, Default::default()),
        ..application(before, after)
    }
}

fn frame_load(offset: i64) -> Expr {
    Expr::load(plus(4, offset), 8)
}

fn in_frame(stmts: Vec<Stmt>) -> Vec<Block> {
    let mut all = vec![assign(
        4,
        Expr::unfolded(BinOp::Sub, r(4), Expr::number(32)),
    )];
    all.extend(stmts);
    all.push(assign(4, plus(4, 32)));
    all.push(ret(r(0)));
    vec![block(0x1000, all)]
}

fn removing(before: Vec<Stmt>, after: Vec<Stmt>) -> Application {
    framed(in_frame(before), in_frame(after))
}

fn removal(before: Vec<Stmt>, after: Vec<Stmt>) -> Verdict {
    check(&removing(before, after), 50_000_000, 1_000_000_000)
}

#[test]
fn a_frame_store_nothing_reads_may_go() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    assert_eq!(
        removal(
            vec![store(plus(4, 8), r(1)), assign(0, r(2))],
            vec![assign(0, r(2))]
        ),
        Verdict::Proved
    );
    assert_eq!(
        removal(
            vec![
                store(plus(4, 8), r(1)),
                store(plus(4, 8), r(2)),
                assign(0, frame_load(8))
            ],
            vec![store(plus(4, 8), r(2)), assign(0, frame_load(8))]
        ),
        Verdict::Proved
    );
    assert_eq!(
        removal(vec![store(plus(4, 8), r(1)), call()], vec![call()]),
        Verdict::Proved
    );
}

#[test]
fn stores_left_after_others_go_keep_their_order() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let used = assign(0, Expr::unfolded(BinOp::Add, frame_load(8), frame_load(16)));
    assert_eq!(
        removal(
            vec![
                store(plus(4, 8), r(1)),
                store(plus(4, 16), r(2)),
                store(plus(4, 8), r(2)),
                store(plus(4, 16), r(1)),
                used.clone(),
            ],
            vec![store(plus(4, 8), r(2)), store(plus(4, 16), r(1)), used]
        ),
        Verdict::Proved
    );
}

#[test]
fn a_frame_store_something_may_read_stays_unproved() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let unchecked = |before: Vec<Stmt>, after: Vec<Stmt>| match removal(before, after) {
        Verdict::Unchecked(reason) => reason,
        other => panic!("{other:?}"),
    };
    assert!(refuted(&removing(
        vec![store(plus(4, 8), r(1)), assign(0, frame_load(8))],
        vec![assign(0, frame_load(8))]
    )));
    assert!(refuted(&removing(
        vec![store(plus(4, 8), r(1)), assign(0, frame_load(12))],
        vec![assign(0, frame_load(12))]
    )));
    let half = Stmt::store(plus(4, 8), r(2), 4);
    assert!(refuted(&removing(
        vec![
            store(plus(4, 8), r(1)),
            half.clone(),
            assign(0, frame_load(8))
        ],
        vec![half, assign(0, frame_load(8))]
    )));
    // The caller's frame.
    assert!(refuted(&removing(
        vec![store(plus(4, 32), r(1))],
        Vec::new()
    )));
    assert_eq!(
        unchecked(
            vec![store(plus(4, 8), r(1)), store(r(9), plus(4, 8))],
            vec![store(r(9), plus(4, 8))]
        ),
        "a store was removed from a frame whose addresses are not followed"
    );
    assert_eq!(
        removal(
            vec![store(plus(4, 8), r(1)), assign(5, plus(4, 8))],
            vec![assign(5, plus(4, 8))]
        ),
        Verdict::Proved
    );
    assert_eq!(
        removal(
            vec![
                store(plus(4, 8), r(1)),
                assign(5, plus(4, 8)),
                assign(6, plus(4, 16))
            ],
            vec![assign(5, plus(4, 8)), assign(6, plus(4, 16))]
        ),
        Verdict::Proved
    );
    let read_through = Expr::load(plus(5, 0), 8);
    assert!(refuted(&removing(
        vec![
            store(plus(4, 8), r(1)),
            assign(5, plus(4, 8)),
            assign(0, read_through.clone())
        ],
        vec![assign(5, plus(4, 8)), assign(0, read_through)]
    )));
    let mut unknown = call();
    if let Some(Call { args, .. }) = unknown.call_mut() {
        *args = None;
    }
    assert_eq!(
        unchecked(
            vec![store(plus(4, 8), r(1)), unknown.clone()],
            vec![unknown]
        ),
        "a removed store is followed by a call of unknown arguments"
    );
}

#[test]
fn a_removed_store_is_followed_along_every_branch() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let open = assign(4, Expr::unfolded(BinOp::Sub, r(4), Expr::number(32)));
    let close = || vec![assign(4, plus(4, 32)), ret(r(0))];
    let test = Stmt::brif(Cond::Eq, r(1), Expr::number(0), 0x1020);
    let blocks = |stored: bool, read: bool| {
        let mut first = vec![open.clone()];
        if stored {
            first.push(store(plus(4, 8), r(1)));
        }
        first.push(test.clone());
        let mut taken = Vec::new();
        if read {
            taken.push(assign(0, frame_load(8)));
        }
        taken.extend(close());
        vec![
            block(0x1000, first),
            block(0x1010, close()),
            block(0x1020, taken),
        ]
    };
    let checked = |read: bool| {
        check(
            &framed(blocks(true, read), blocks(false, read)),
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked(false), Verdict::Proved);
    assert_eq!(checked(true), Verdict::Unchecked("a removed store is read"));
}

#[test]
fn a_store_written_over_in_its_block_is_removed_from_any_memory() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Nothing is known of where r1 points.
    let first = |offset: i64| store(plus(1, offset), r(2));
    let verdict = |narrow: bool, removed: Stmt, rest: Vec<Stmt>| {
        let rest = [rest, vec![ret(Expr::unfolded(BinOp::Add, r(0), r(5)))]].concat();
        let before = [vec![removed], rest.clone()].concat();
        let mut application = application(vec![block(0, before)], vec![block(0, rest)]);
        application.narrow_stack = narrow.then_some(13);
        check(&application, 50_000_000, 1_000_000_000)
    };
    let over = || store(plus(1, 8), r(3));
    let halves = |at: i64| {
        vec![
            store_of(plus(1, at + 4), r(3), 4),
            store_of(plus(1, at), r(3), 4),
        ]
    };
    let load = |addr: Expr| Expr::load(addr, 8);
    for rest in [
        vec![over()],
        halves(8),
        vec![assign(5, load(plus(1, 16))), over()],
        vec![store(r(6), r(3)), over()],
    ] {
        assert_eq!(verdict(false, first(8), rest), Verdict::Proved);
    }
    for rest in [
        vec![],
        vec![halves(8)[0].clone()],
        halves(12),
        vec![assign(5, load(plus(1, 15))), over()],
        vec![assign(5, load(r(6))), over()],
        vec![store(r(6), load(plus(1, 8))), over()],
        vec![assign(1, plus(1, 8)), over()],
        vec![store(plus(1, 8), load(plus(1, 8)))],
        vec![call(), over()],
    ] {
        let verdict = verdict(false, first(8), rest.clone());
        assert!(!matches!(verdict, Verdict::Proved), "{rest:?}");
    }
    // Four bytes below r1 and 2^32 - 4 bytes past it are one place only with 32-bit pointers.
    let turned = || vec![store(plus(1, -4), r(3))];
    let far = first((1 << 32) - 4);
    assert_eq!(verdict(true, far.clone(), turned()), Verdict::Proved);
    assert!(!matches!(verdict(false, far, turned()), Verdict::Proved));
}

#[test]
fn a_register_holding_a_frame_address_on_one_way_into_a_loop_is_followed() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // r9 is set to a frame address in the body and is no frame base where
    // the loop starts, as the way in from the entry leaves it unset.
    let head = |read: bool| {
        let mut stmts = Vec::new();
        if read {
            stmts.push(assign(0, r(9)));
        }
        stmts.push(Stmt::brif(Cond::Eq, r(1), Expr::number(0), 0x1030));
        stmts
    };
    let blocks = |stored: bool, read: bool| {
        let mut entry = vec![assign(
            4,
            Expr::unfolded(BinOp::Sub, r(4), Expr::number(32)),
        )];
        if stored {
            entry.push(store(plus(4, 8), r(2)));
        }
        vec![
            block(0x1000, entry),
            block(0x1010, head(read)),
            block(
                0x1020,
                vec![
                    assign(9, plus(4, 16)),
                    store(r(9), r(3)),
                    Stmt::branch(0x1010),
                ],
            ),
            block(0x1030, vec![assign(4, plus(4, 32)), ret(r(0))]),
        ]
    };
    let checked = |read: bool| {
        check(
            &framed(blocks(true, read), blocks(false, read)),
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked(false), Verdict::Proved);
    assert_eq!(
        checked(true),
        Verdict::Unchecked("a store was removed from a frame whose addresses are not followed")
    );
}

#[test]
fn a_save_and_its_reload_may_go_where_the_register_is_not_read_after() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // rbx (3) is one the caller keeps under this convention.
    let saved = || store(plus(4, 8), r(3));
    let reload = || assign(3, frame_load(8));
    let body = || assign(3, plus(1, 1));
    assert_eq!(
        removal(
            vec![saved(), body(), assign(0, r(3)), reload()],
            vec![body(), assign(0, r(3))]
        ),
        Verdict::Proved
    );
    assert!(refuted(&removing(
        vec![saved(), body(), reload(), assign(0, r(3))],
        vec![body(), assign(0, r(3))]
    )));
    assert_eq!(
        removal(vec![saved(), body(), reload()], vec![saved(), body()]),
        Verdict::Proved
    );
    // rax (0) goes to the slot and comes back unchanged, and nothing else reads the slot.
    assert_eq!(
        removal(
            vec![store(plus(4, 8), r(0)), assign(0, frame_load(8))],
            Vec::new()
        ),
        Verdict::Proved
    );
    assert!(refuted(&removing(
        vec![store(plus(4, 8), r(0)), body(), assign(0, frame_load(8))],
        vec![assign(0, r(3))]
    )));
}

#[test]
fn the_registers_an_exception_return_hands_back_are_on_an_assumption() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let checked = |before: Vec<Stmt>, after: Vec<Stmt>| {
        let [before, after] = [before, after].map(|mut stmts| {
            stmts.push(StmtKind::ExceptionReturn.into());
            vec![block(0, stmts)]
        });
        let application = followed(before, after);
        (
            check(&application, 50_000_000, 1_000_000_000),
            assumed(&application).contains(&Assumption::ResumedRegisters),
        )
    };
    let seen = || store(r(1), r(2));
    assert_eq!(
        checked(vec![assign(3, plus(3, 1)), seen()], vec![seen()]),
        (Verdict::Proved, true)
    );
    let saved = vec![
        store(plus(4, -8), r(3)),
        assign(3, plus(1, 1)),
        seen(),
        assign(3, load_of(plus(4, -8), 8)),
    ];
    let kept = vec![assign(3, plus(1, 1)), seen()];
    assert_eq!(checked(saved, kept), (Verdict::Proved, true));
}

#[test]
fn the_register_a_function_returns_through_may_lose_its_reload() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // lr (14) under the 32-bit ARM convention, which calls change.
    let before = in_frame(vec![
        store(plus(4, 8), r(14)),
        call(),
        assign(14, frame_load(8)),
    ]);
    let after = in_frame(vec![call()]);
    let application = |convention| Application {
        convention,
        ..framed(before.clone(), after.clone())
    };
    assert_eq!(
        check(&application(Convention::Aapcs32), 50_000_000, 1_000_000_000),
        Verdict::Proved
    );
    // r12, which calls change too: the convention lets the function leave anything in it,
    // and nothing here reads the slot or the register after the reload.
    let before = in_frame(vec![
        store(plus(4, 8), r(12)),
        call(),
        assign(12, frame_load(8)),
    ]);
    let other = Application {
        convention: Convention::Aapcs32,
        ..framed(before, after)
    };
    assert_eq!(check(&other, 50_000_000, 1_000_000_000), Verdict::Proved);
}

#[test]
fn a_frame_addressed_from_a_frame_pointer_is_followed_too() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // sp -= 32; save r3; r6 = sp; ...; sp = r6; reload r3; sp += 32; return.
    let open = || assign(4, Expr::unfolded(BinOp::Sub, r(4), Expr::number(32)));
    let through = |offset: i64| Expr::load(plus(6, offset), 8);
    let function = |saved: bool, body: Vec<Stmt>| {
        let mut all = vec![open()];
        if saved {
            all.push(store(plus(4, 8), r(3)));
        }
        all.push(assign(6, r(4)));
        all.extend(body);
        all.push(assign(4, r(6)));
        if saved {
            all.push(assign(3, frame_load(8)));
        }
        all.push(assign(4, plus(4, 32)));
        all.push(ret(r(0)));
        vec![block(0x1000, all)]
    };
    let unsaved =
        |body: Vec<Stmt>| framed_unfollowed(function(true, body.clone()), function(false, body));
    let checked = |body: Vec<Stmt>| check(&unsaved(body), 50_000_000, 1_000_000_000);
    assert_eq!(
        checked(vec![store(plus(6, 16), r(1)), assign(0, through(16))]),
        Verdict::Proved
    );
    assert!(refuted(&unsaved(vec![assign(0, through(8))])));
    // A second register set from the frame pointer is followed as well.
    assert_eq!(
        checked(vec![assign(7, plus(6, 16)), assign(0, through(16))]),
        Verdict::Proved
    );
    assert_eq!(
        checked(vec![store(r(9), r(6))]),
        Verdict::Unchecked("a store was removed from a frame whose addresses are not followed")
    );
}

/// An application with each side's stack pointer and frame bases followed
/// as the pass validation follows them.
fn followed(before: Vec<Block>, after: Vec<Block>) -> Application {
    let entries = |blocks: &[Block]| frame::stack_entries(blocks, 4, &[]);
    Application {
        stack_entries: (4, [entries(&before), entries(&after)]),
        frame_addresses: [&before, &after]
            .map(|blocks| frame::partly_followed(blocks, 4, false, &[])),
        ..application(before, after)
    }
}

#[test]
fn a_frame_slot_lies_outside_the_loaded_sections() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A frame slot written, and an entry of the table at 0x3000 read at an index
    // computed from a frame address, moved above the store.
    let entry = Expr::load(
        Expr::unfolded(
            BinOp::Add,
            Expr::number(0x3000),
            Expr::unfolded(
                BinOp::Shl,
                Expr::unfolded(BinOp::And, r(6), Expr::number(0xff)),
                Expr::number(3),
            ),
        ),
        8,
    );
    let function = |read_first: bool| {
        let slot = store(plus(4, 24), r(1));
        let read = assign(0, entry.clone());
        let (first, second) = if read_first {
            (read, slot)
        } else {
            (slot, read)
        };
        vec![block(
            0x1000,
            vec![
                assign(4, plus(4, -32)),
                assign(6, Expr::unfolded(BinOp::Add, r(4), r(3))),
                first,
                second,
                assign(4, plus(4, 32)),
                ret(r(0)),
            ],
        )]
    };
    let checked = |loaded: Vec<(u64, u64)>| {
        check(
            &Application {
                loaded,
                ..followed(function(false), function(true))
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked(vec![(0x2000, 0x4000)]), Verdict::Proved);
    // The table outside the loaded sections may be where the frame is.
    assert!(not_proved(&checked(Vec::new())));
    assert!(not_proved(&checked(vec![(0x5000, 0x6000)])));
}

#[test]
fn a_store_from_outside_misses_the_functions_own_stack_arguments() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let argument = |offset| Expr::load(plus(4, offset), 8);
    let function = |read_first: bool, offset: i64| {
        let given = store(r(7), r(1));
        let read = assign(0, argument(offset));
        let (first, second) = if read_first {
            (read, given)
        } else {
            (given, read)
        };
        vec![block(0x1000, vec![first, second, ret(r(0))])]
    };
    let checked = |offset, own_arguments| {
        check(
            &Application {
                own_arguments,
                ..followed(function(false, offset), function(true, offset))
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked(16, Some((8, 24))), Verdict::Proved);
    assert!(not_proved(&checked(16, None)));
    // Past the arguments is the caller's memory.
    assert!(not_proved(&checked(20, Some((8, 24)))));
    assert!(not_proved(&checked(24, Some((8, 24)))));
}

#[test]
fn a_flag_that_is_not_zero_is_one() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Two ways set a flag in the low byte of r1, which a loop goes on with while it is set.
    let blocks = |most: u64, flag: Expr| {
        let part = |low: Expr| {
            let kept = Expr::unfolded(BinOp::And, r(5), Expr::number(!0xff));
            Expr::unfolded(BinOp::Or, kept, low)
        };
        let low = Expr::select(
            Cond::Eq,
            64,
            r(3),
            Expr::number(0),
            Expr::number(most),
            Expr::number(0),
        );
        let set = Expr::unfolded(BinOp::And, r(1), Expr::number(0xff));
        let less = Expr::unfolded(BinOp::Sub, r(2), Expr::number(1));
        vec![
            block(
                0,
                vec![Stmt::brif(Cond::Eq, r(2), Expr::number(0), 2), br(1)],
            ),
            block(1, vec![assign(1, part(low)), br(3)]),
            block(2, vec![assign(1, Expr::number(1)), br(3)]),
            block(
                3,
                vec![Stmt::brif(Cond::Eq, set, Expr::number(0), 6), br(4)],
            ),
            block(
                4,
                vec![Stmt::brif(Cond::Eq, r(2), Expr::number(7), 6), br(5)],
            ),
            block(5, vec![assign(1, flag), assign(2, less), br(3)]),
            block(6, vec![ret(r(1))]),
        ]
    };
    let checked = |most| verdict(blocks(most, Expr::reg(1, 8)), blocks(most, Expr::number(1)));
    assert_eq!(checked(1), Verdict::Proved);
    assert!(not_proved(&checked(2)));
    // Elsewhere it is found by following the ways, which larger functions have too many of.
    let application = application(blocks(1, Expr::reg(1, 8)), blocks(1, Expr::number(1)));
    let (candidates, _) = super::candidates::candidates(&application, true);
    let most = Expr::holds(Cond::Ls, 64, Expr::reg(1, 8), Expr::number(1));
    assert!(candidates.contains(&(most, Expr::number(1))));
}

#[test]
fn assignments_both_ways_make_may_move_before_the_branch() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The second assignment reads what the first gives.
    let blocks = |before: bool, by: i64| {
        let made = |by: i64| vec![assign(1, r(7)), assign(2, plus(1, by))];
        let block_of = |start, moved: bool, last: Vec<Stmt>| {
            let mut stmts = if moved { made(by) } else { Vec::new() };
            stmts.extend(last);
            block(start, stmts)
        };
        let looped = |slot: u64| {
            vec![
                store(Expr::number(slot), r(2)),
                assign(7, plus(2, 3)),
                Stmt::brif(Cond::Ne, r(7), r(5), 0),
                br(3),
            ]
        };
        vec![
            block_of(
                0,
                before,
                vec![Stmt::brif(Cond::Eq, r(3), Expr::number(1), 2), br(1)],
            ),
            block_of(1, !before, looped(0x4000)),
            block_of(2, !before, looped(0x4010)),
            block(3, vec![ret(r(1))]),
        ]
    };
    let checked = |by| verdict(blocks(false, -1), blocks(true, by));
    assert_eq!(checked(-1), Verdict::Proved);
    assert!(not_proved(&checked(1)));
    let application = application(blocks(false, -1), blocks(true, -1));
    let (candidates, _) = super::candidates::candidates(&application, true);
    assert!(candidates.contains(&(plus(7, -1), r(2))));
}

#[test]
fn a_sum_that_fits_where_a_loop_makes_it_needs_no_mask() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let and = |value: Expr, kept: u64| Expr::unfolded(BinOp::And, value, Expr::number(kept));
    // r1 is a product of what was loaded, and holds any 32 bits after the loop.
    let blocks = |factor: u64, sum: fn(Expr) -> Expr| {
        let product = Expr::unfolded(BinOp::Mul, r(3), Expr::number(factor));
        let added = Expr::unfolded(BinOp::Add, and(r(2), 0xffff_ffff), and(r(1), 0xffff_ffff));
        let upper = Expr::unfolded(BinOp::Shr, sum(added), Expr::number(16));
        let rest = and(upper, 0x1_ffff);
        vec![
            block(
                0,
                vec![
                    assign(3, load_of(r(7), 2)),
                    assign(2, load_of(plus(7, 2), 2)),
                    assign(1, product),
                    br(1),
                ],
            ),
            block(
                1,
                vec![
                    assign(2, rest),
                    assign(6, plus(6, -1)),
                    Stmt::brif(Cond::Ne, r(6), Expr::number(0), 1),
                    br(2),
                ],
            ),
            block(
                2,
                vec![
                    assign(1, and(plus(5, 1), 0xffff_ffff)),
                    store(r(8), r(1)),
                    ret(r(2)),
                ],
            ),
        ]
    };
    let masked = |sum: Expr| Expr::unfolded(BinOp::And, sum, Expr::number(0xffff_ffff));
    let checked = |factor| verdict(blocks(factor, masked), blocks(factor, |sum| sum));
    assert_eq!(checked(0x56c0), Verdict::Proved);
    assert!(not_proved(&checked(0x1_0001)));
}

#[test]
fn a_load_from_outside_misses_the_room_a_caller_leaves() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let function = |saved: bool, offset: i64| {
        // Another change besides the store, which the solver has to compare.
        let doubled = if saved {
            Expr::unfolded(BinOp::Add, r(0), r(0))
        } else {
            Expr::unfolded(BinOp::Shl, r(0), Expr::number(1))
        };
        let mut stmts = vec![assign(4, plus(4, -32))];
        stmts.extend(saved.then(|| store(plus(4, 32 + offset), r(3))));
        stmts.extend([
            assign(0, load_of(r(7), 8)),
            assign(0, doubled),
            store(plus(4, 32 + offset), r(1)),
            ret(r(0)),
        ]);
        vec![block(0x1000, stmts)]
    };
    let checked = |offset, spills| {
        let application = Application {
            spills,
            ..followed(function(true, offset), function(false, offset))
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(8, Some((8, 24))), Verdict::Proved);
    assert_ne!(checked(8, None), Verdict::Proved);
    // Past the room is the caller's memory.
    assert_ne!(checked(20, Some((8, 24))), Verdict::Proved);
}

#[test]
fn a_frame_address_each_side_holds_in_its_own_register_is_one_address() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The original keeps a frame address in r5 and the rewritten one in r9, which
    // the loop reads.
    let function = |register: RegisterIndex, offset: i64| {
        vec![
            block(
                0,
                vec![
                    assign(4, plus(4, -32)),
                    assign(register, plus(4, offset)),
                    br(1),
                ],
            ),
            block(
                1,
                vec![
                    store(r(register), r(1)),
                    assign(1, plus(1, -1)),
                    Stmt::brif(Cond::Ne, r(1), Expr::number(0), 1),
                ],
            ),
            block(2, vec![assign(4, plus(4, 32)), ret(r(0))]),
        ]
    };
    let checked = |offset| {
        let application = followed(function(5, 8), function(9, offset));
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(8), Verdict::Proved);
    assert!(!matches!(checked(40), Verdict::Proved));
}

#[test]
fn a_store_through_an_address_outside_the_frame_leaves_the_frame_slots() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // *p = v + 3; return *p; with p spilled to a frame slot and reloaded.
    let open = || assign(4, plus(4, -32));
    let checked = |prologue: Vec<Stmt>, base: RegisterIndex, spilled: Expr| {
        let pointer = Expr::load(plus(base, 8), 8);
        let sum = Expr::unfolded(BinOp::Add, r(2), Expr::number(3));
        let function = |returned: Expr| {
            let mut stmts = prologue.clone();
            stmts.extend([
                store(plus(base, 8), spilled.clone()),
                store(pointer.clone(), sum.clone()),
                ret(returned),
            ]);
            vec![block(0x1000, stmts)]
        };
        let reloaded = Expr::load(pointer.clone(), 8);
        check(
            &followed(function(reloaded), function(sum.clone())),
            50_000_000,
            1_000_000_000,
        )
    };
    // The slot below the entry stack pointer, from the stack pointer or a
    // frame pointer holding it.
    assert_eq!(checked(vec![open()], 4, r(1)), Verdict::Proved);
    assert_eq!(
        checked(vec![open(), assign(5, r(4))], 5, r(1)),
        Verdict::Proved
    );
    // A slot past the entry stack pointer, which an argument may point to.
    assert!(not_proved(&checked(Vec::new(), 4, r(1))));
    // A frame pointer holding an argument rather than the stack pointer.
    assert!(not_proved(&checked(vec![open(), assign(5, r(3))], 5, r(1))));
    // A slot holding its own address, and one holding an address the
    // function handed out and loads back.
    assert!(not_proved(&checked(
        vec![open(), assign(5, r(4))],
        5,
        plus(5, 8)
    )));
    let handed_out = store(Expr::number(0x1000), plus(5, 8));
    let loaded = Expr::load(Expr::number(0x1000), 8);
    assert!(not_proved(&checked(
        vec![open(), assign(5, r(4)), handed_out],
        5,
        loaded
    )));

    // *p = v; a frame slot written; return *p.
    let past = |slot: i64, escaped: bool| {
        let pointer = if escaped { plus(4, slot) } else { r(1) };
        let function = |returned: Expr| {
            vec![block(
                0x1000,
                vec![
                    open(),
                    assign(6, pointer.clone()),
                    store(r(6), r(2)),
                    store(plus(4, slot), r(3)),
                    ret(returned),
                ],
            )]
        };
        let reloaded = Expr::load(r(6), 8);
        check(
            &followed(function(reloaded), function(r(2))),
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(past(8, false), Verdict::Proved);
    assert!(not_proved(&past(32, false)));
    assert!(not_proved(&past(8, true)));
}

#[test]
fn a_frame_address_computed_in_32_bits_is_a_frame_base_with_32_bit_addresses() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // sp -= 32; p = slot 0; *p = v; q = ((sp & mask) + 16) & mask; return *q,
    // rewritten to read the slot at sp + 16 directly.
    let mask = |value| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let word = |addr| Expr::load(addr, 4);
    let function = |read: Expr| {
        vec![block(
            0x1000,
            vec![
                assign(4, plus(4, -32)),
                assign(0, word(r(4))),
                Stmt::store(Expr::reg(0, 32), Expr::reg(3, 32), 4),
                assign(
                    1,
                    mask(Expr::unfolded(BinOp::Add, mask(r(4)), Expr::number(16))),
                ),
                assign(2, word(read)),
                assign(4, plus(4, 32)),
                ret(r(2)),
            ],
        )]
    };
    let checked = |narrow: bool| {
        let (before, after) = (function(Expr::reg(1, 32)), function(plus(4, 16)));
        let frame_addresses =
            [&before, &after].map(|blocks| frame::partly_followed(blocks, 4, narrow, &[]));
        check(
            &Application {
                narrow_stack: narrow.then_some(4),
                frame_addresses,
                ..followed(before, after)
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked(true), Verdict::Proved);
    // With 64-bit addresses the masked address need not be the slot.
    assert!(not_proved(&checked(false)));
}

#[test]
fn a_select_on_a_frame_address_picks_an_address_outside_the_frame() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // x = (fp & ~0xff) | (c & 0xff), narrowed to c & 0xff where only its low byte is read;
    // p = (x & 0xff) != 0 ? q : s; a frame slot written; return *p.
    let select = |low: Expr| {
        Expr::choice(
            Cond::Ne,
            Expr::unfolded(BinOp::And, low, Expr::number(0xff)),
            Expr::number(0),
            r(2),
            r(3),
        )
    };
    let function = |merged: Expr| {
        vec![
            block(
                0x1000,
                vec![
                    assign(4, plus(4, -32)),
                    assign(7, Expr::unfolded(BinOp::Add, r(4), r(1))),
                    assign(6, merged),
                    assign(0, select(r(6))),
                    br(0x2000),
                ],
            ),
            block(
                0x2000,
                vec![store(plus(4, 8), r(9)), ret(Expr::load(r(0), 8))],
            ),
        ]
    };
    let low = Expr::unfolded(BinOp::And, r(8), Expr::number(0xff));
    let kept = Expr::unfolded(
        BinOp::Or,
        Expr::unfolded(BinOp::And, r(7), Expr::number(!0xff)),
        low.clone(),
    );
    assert_eq!(
        check(
            &followed(function(kept), function(low)),
            50_000_000,
            1_000_000_000,
        ),
        Verdict::Proved
    );
}

#[test]
fn a_stack_pointer_set_from_a_frame_base_places_the_frame_slots() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // *(sp + slot) = *p; *p; return *(sp + slot), rewritten to return the second *p, with
    // the stack pointer moved through another register.
    let checked = |slot: i64| {
        let pointed = Expr::load(r(6), 8);
        let function = |again: Expr, returned: Expr| {
            vec![block(
                0x1000,
                vec![
                    assign(5, plus(4, -32)),
                    assign(4, r(5)),
                    store(plus(4, slot), pointed.clone()),
                    assign(7, again),
                    ret(returned),
                ],
            )]
        };
        check(
            &followed(
                function(pointed.clone(), frame_load(slot)),
                function(pointed.clone(), r(7)),
            ),
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked(8), Verdict::Proved);
    // A slot past the entry stack pointer, which an argument may point to.
    assert!(not_proved(&checked(32)));
}

#[test]
fn a_load_from_a_frame_base_reads_past_stores_at_other_offsets_only() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A slot written, a slot through a frame pointer written, the first read back.
    let checked = |second: i64, returned: Expr| {
        let function = |returned: Expr| {
            vec![block(
                0x1000,
                vec![
                    assign(4, plus(4, -32)),
                    assign(5, plus(4, 16)),
                    store(plus(4, 8), r(1)),
                    store(plus(5, second), r(2)),
                    ret(returned),
                ],
            )]
        };
        check(
            &followed(function(frame_load(8)), function(returned)),
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked(0, r(1)), Verdict::Proved);
    assert_eq!(checked(-8, r(2)), Verdict::Proved);
    assert!(not_proved(&checked(0, r(2))));
    assert!(not_proved(&checked(-4, r(1))));
    assert!(not_proved(&checked(-12, r(1))));
}

#[test]
fn a_frame_handed_to_a_callee_stays_apart_from_addresses_that_cannot_hold_it() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The frame handed to a callee; then a slot and *p written, the slot read back,
    // or *p written, the slot written and *p read back.
    let checked = |pointer: Expr, slot_last: bool| {
        let function = |returned: Expr| {
            let (first, second) = (store(plus(4, 16), r(13)), store(r(6), r(12)));
            let (first, second) = if slot_last {
                (second, first)
            } else {
                (first, second)
            };
            vec![block(
                0x1000,
                vec![
                    assign(4, plus(4, -32)),
                    call_of(Convention::SysV, Some(vec![plus(4, 8)])),
                    assign(6, pointer.clone()),
                    first,
                    second,
                    ret(returned),
                ],
            )]
        };
        let (reloaded, kept) = if slot_last {
            (r(6), r(12))
        } else {
            (plus(4, 16), r(13))
        };
        let reloaded = Expr::load(reloaded, 8);
        check(
            &followed(function(reloaded), function(kept)),
            50_000_000,
            1_000_000_000,
        )
    };
    let loaded = Expr::load(Expr::number(0x1000), 8);
    for slot_last in [false, true] {
        // A register the function entered with, which the callee leaves.
        assert_eq!(checked(r(3), slot_last), Verdict::Proved);
        // An address read from memory, and one the callee returned, after the frame
        // escaped, and the slot's own address.
        assert!(not_proved(&checked(loaded.clone(), slot_last)));
        assert!(not_proved(&checked(r(0), slot_last)));
        assert!(not_proved(&checked(plus(4, 16), slot_last)));
    }
}

fn framed_unfollowed(before: Vec<Block>, after: Vec<Block>) -> Application {
    Application {
        stack_entries: (4, Default::default()),
        ..application(before, after)
    }
}

#[test]
fn the_moves_of_the_stack_pointer_may_go_with_the_saves_they_made_room_for() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let saved = || store(plus(4, 8), r(3));
    let reload = || assign(3, frame_load(8));
    let unframed = |body: Vec<Stmt>| {
        let mut all = body;
        all.push(ret(r(0)));
        vec![block(0x1000, all)]
    };
    let framed_body = |body: Vec<Stmt>| {
        let mut all = vec![saved()];
        all.extend(body);
        all.push(reload());
        in_frame(all)
    };
    let moved = |body: Vec<Stmt>| framed_unfollowed(framed_body(body.clone()), unframed(body));
    let checked = |body: Vec<Stmt>| check(&moved(body), 50_000_000, 1_000_000_000);
    assert_eq!(
        checked(vec![assign(3, plus(1, 1)), call(), assign(0, r(3))]),
        Verdict::Proved
    );
    // The store is to another address once the stack pointer does not move.
    assert!(refuted(&moved(vec![store(plus(4, 16), r(1))])));
    let mut unknown = call();
    if let Some(Call { args, .. }) = unknown.call_mut() {
        *args = None;
    }
    assert!(matches!(checked(vec![unknown]), Verdict::Unchecked(_)));

    // An earlier pass dropped the reload and the last move, which nothing reads.
    let unbalanced = |result: Expr| {
        let opened = vec![block(
            0x1000,
            vec![
                assign(4, plus(4, -8)),
                store(r(4), r(1)),
                assign(0, plus(1, 1)),
                ret(r(0)),
            ],
        )];
        check(
            &framed_unfollowed(opened, unframed(vec![assign(0, result)])),
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(unbalanced(plus(1, 1)), Verdict::Proved);
    assert_ne!(unbalanced(plus(1, 2)), Verdict::Proved);
}

/// A call of the `AArch64` procedure call standard that changes no
/// register: the tests' stack pointer is x4 here.
fn aapcs_call() -> Stmt {
    let mut call = call_of(Convention::Aapcs64, Some(Vec::new()));
    if let Some(Call { clobbers, .. }) = call.call_mut() {
        *clobbers = Some(Default::default());
    }
    call
}

#[test]
fn a_frame_store_a_callee_may_reach_stays() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let unchecked = |before: Vec<Stmt>, after: Vec<Stmt>| match removal(before, after) {
        Verdict::Unchecked(reason) => reason,
        other => panic!("{other:?}"),
    };
    let reached = "a store was removed from a frame whose addresses are not followed";
    assert_eq!(
        unchecked(
            vec![assign(8, plus(4, 8)), store(plus(4, 8), r(1)), aapcs_call()],
            vec![assign(8, plus(4, 8)), aapcs_call()]
        ),
        reached
    );
}

#[test]
fn an_ilp32_callee_writes_only_the_stack_arguments_in_a_32_bit_frame() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A word stored to the frame and read back past a call, the stack pointer
    // followed at `width` bits by a function with 32-bit addresses or not.
    let sp = vlk_arch::arch::riscv64::SP;
    let kept = |convention: Convention, count: usize, slot: i64, width: u8, narrow: bool| {
        let address = Expr::unfolded(BinOp::Add, Expr::reg(sp, width), Expr::number(slot as u64));
        let store = Stmt::store(address.clone(), Expr::number(7), 4);
        let load = Expr::load(address, 4);
        let calling = call_of(convention, Some(vec![Expr::number(0); count]));
        let mut application = application(
            vec![block(
                0,
                vec![store.clone(), calling.clone(), assign(2, load), ret(r(2))],
            )],
            vec![block(
                0,
                vec![store, calling, assign(2, Expr::number(7)), ret(r(2))],
            )],
        );
        application.private_frame = Some(sp);
        application.convention = convention;
        application.narrow_stack = narrow.then_some(sp);
        check(&application, 50_000_000, 1_000_000_000)
    };
    use Convention::{Ilp32, Lp64};
    // Each argument takes at most two of the eight registers, so the fifth
    // and later may reach the stack, eight bytes each at most.
    assert_eq!(kept(Ilp32, 1, 4, 64, true), Verdict::Proved);
    assert_eq!(kept(Ilp32, 4, 0, 64, true), Verdict::Proved);
    assert_eq!(kept(Ilp32, 5, 8, 64, true), Verdict::Proved);
    assert!(not_proved(&kept(Ilp32, 5, 4, 64, true)));
    assert!(not_proved(&kept(Ilp32, 6, 8, 64, true)));
    assert_eq!(kept(Lp64, 1, 4, 64, false), Verdict::Proved);
    assert!(not_proved(&kept(Lp64, 9, 4, 64, false)));
    // A stack pointer read narrower than the addresses is not the frame's.
    assert!(not_proved(&kept(Ilp32, 1, 4, 32, false)));
}

#[test]
fn a_rewrite_undefined_where_the_original_is_defined_is_refused() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let divided = assign(9, Expr::unfolded(BinOp::DivU, r(1), r(2)));
    assert!(matches!(
        returning(
            vec![block(0, vec![ret(r(0))])],
            vec![block(0, vec![divided.clone(), ret(r(0))])],
            None
        ),
        Verdict::NotProved { .. }
    ));
    assert!(matches!(
        returning(
            vec![block(0, vec![assign(3, r(0))])],
            vec![block(0, vec![assign(3, r(0)), divided])],
            None
        ),
        Verdict::NotProved { .. }
    ));
}

#[test]
fn concrete_runs_break_only_equations_some_state_breaks() {
    // r1 is 5 on entering block 1 the first time and 6 the second.
    let blocks = vec![
        block(0, vec![assign(1, Expr::number(5)), br(1)]),
        block(
            1,
            vec![
                assign(1, plus(1, 1)),
                Stmt::brif(Cond::Eq, r(1), Expr::number(6), 1),
                ret(r(1)),
            ],
        ),
    ];
    let candidates = [
        (r(1), r(1)),
        (r(1), Expr::number(5)),
        (Expr::number(5), Expr::number(5)),
    ];
    let broken = samples::broken(&application(blocks.clone(), blocks.clone()), &candidates);
    assert_eq!(broken[1], BTreeSet::from([1]));
    assert_eq!(broken[0], BTreeSet::from([1]));

    let mut undefined = blocks.clone();
    undefined[0].stmts[0] = assign(1, Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()));
    let broken = samples::broken(&application(blocks, undefined), &candidates);
    assert!(broken.iter().all(BTreeSet::is_empty));
}

#[test]
fn concrete_runs_give_an_undefined_value_both_sides_have_one_value() {
    let side = |first: Option<Stmt>| {
        let undefined = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
        let stmts = first.into_iter().chain([assign(1, undefined), br(1)]);
        vec![block(0, stmts.collect()), block(1, vec![ret(r(1))])]
    };
    let candidates = [(r(1), r(1)), (r(1), Expr::number(5)), (r(2), r(2))];
    let application = application(side(Some(assign(2, Expr::number(7)))), side(None));
    let broken = samples::broken(&application, &candidates);
    assert_eq!(broken[1], BTreeSet::from([1, 2]));
}

#[test]
fn a_run_judges_again_what_changed_since_it_last_entered_a_block() {
    // Entering block 1 the second time, r2 and r4 hold what they held the first time;
    // the bytes at r2 differ on the two sides, and so does r3 past its low eight bits.
    let side = |stored: u64, high: u64| {
        vec![
            block(
                0,
                vec![
                    assign(1, Expr::number(0)),
                    assign(2, Expr::number(0x9000)),
                    assign(3, Expr::number(5)),
                    assign(4, Expr::number(5)),
                    store(r(2), Expr::number(0)),
                    br(1),
                ],
            ),
            block(
                1,
                vec![
                    store(r(2), Expr::number(stored)),
                    assign(3, Expr::number(high + 5)),
                    assign(1, plus(1, 1)),
                    Stmt::brif(Cond::Eq, r(1), Expr::number(1), 1),
                    ret(r(1)),
                ],
            ),
        ]
    };
    let low = |index: RegisterIndex| Expr::reg(index, 8);
    let candidates = [
        (load_of(r(2), 8), load_of(r(2), 8)),
        (r(3), r(3)),
        (low(3), low(3)),
        (r(3), r(4)),
        (low(3), r(4)),
        (r(1), Expr::number(0)),
        (r(4), Expr::number(5)),
    ];
    let broken = samples::broken(&application(side(7, 0x100), side(8, 0x200)), &candidates);
    assert_eq!(broken[1], BTreeSet::from([0, 1, 3, 5]));
}

#[test]
fn a_run_judges_no_equation_that_applies_an_undefined_value() {
    let blocks = vec![block(0, vec![assign(1, Expr::number(5)), ret(r(1))])];
    let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    let candidates = [
        (undefined(), Expr::number(5)),
        (r(2), Expr::number(5)),
        (Expr::number(5), undefined()),
    ];
    let broken = samples::broken(&application(blocks.clone(), blocks), &candidates);
    assert_eq!(broken[0], BTreeSet::from([1]));
}

#[test]
fn copies_are_followed_into_undefined_values_without_expanding_unread_values() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    let load = || Expr::load(Expr::number(0x5000), 8);
    // A register doubled again and again would expand to 2^64 nodes.
    let doubled = || {
        let mut stmts = vec![assign(20, load())];
        stmts.extend((0..64).map(|_| assign(20, Expr::unfolded(BinOp::Add, r(20), r(20)))));
        stmts
    };
    let mut old = doubled();
    old.extend([
        assign(10, r(3)),
        assign(1, Expr::unfolded(BinOp::And, r(10), r(4))),
    ]);
    let new = Expr::unfolded(BinOp::And, undefined(), r(4));
    assert_eq!(
        run::through_copies(&old, old.len() - 1, &new),
        Some(vec![3])
    );

    // Each value of a register assigned again is read as it was then.
    let mut old = vec![assign(20, load())];
    old.extend((0..64).map(|_| assign(20, plus(20, 1))));
    old.push(assign(1, Expr::unfolded(BinOp::Or, r(20), r(3))));
    let mut expanded = load();
    for _ in 0..64 {
        expanded = Expr::unfolded(BinOp::Add, expanded, Expr::number(1));
    }
    let new = Expr::unfolded(BinOp::Or, expanded, undefined());
    assert_eq!(
        run::through_copies(&old, old.len() - 1, &new),
        Some(vec![3])
    );
    let new = Expr::unfolded(BinOp::Or, plus(20, 1), undefined());
    assert_eq!(run::through_copies(&old, old.len() - 1, &new), None);

    // A copy of a register assigned since stays a register, and so does a value
    // computed from it.
    let copied = |reassigned: bool| {
        let mut old = vec![assign(10, r(3)), assign(11, plus(10, 1))];
        if reassigned {
            old.push(assign(3, load()));
        }
        old.push(assign(1, Expr::unfolded(BinOp::And, r(11), r(4))));
        run::through_copies(
            &old,
            old.len() - 1,
            &Expr::unfolded(BinOp::And, undefined(), r(4)),
        )
    };
    assert_eq!(copied(true), Some(vec![11]));
    assert_eq!(copied(false), None);

    // The whole check of a block with such a register proves the rewrite.
    let propagated = |source: Expr| {
        let stored = |stmts: Vec<Stmt>| {
            let mut all = doubled();
            all.extend(stmts);
            all.extend([
                store(Expr::number(0x4000), r(12)),
                store(Expr::number(0x4008), r(20)),
                ret(Expr::number(0)),
            ]);
            all
        };
        verdict(
            vec![block(
                0,
                stored(vec![
                    assign(10, source),
                    assign(11, Expr::unfolded(BinOp::And, r(3), r(10))),
                    assign(12, r(11)),
                ]),
            )],
            vec![block(
                0,
                stored(vec![assign(
                    12,
                    Expr::unfolded(BinOp::And, r(3), undefined()),
                )]),
            )],
        )
    };
    assert_eq!(propagated(undefined()), Verdict::Proved);
    assert!(not_proved(&propagated(r(5))));
}

#[test]
fn undefined_bits_handed_on_may_be_anything() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    // A byte written over a register left undefined on one path, defined
    // on the other, and returned through a 32-bit mask in a later block.
    let partial = || {
        Expr::unfolded(
            BinOp::Or,
            Expr::unfolded(BinOp::And, undefined(), Expr::number(!0xff)),
            Expr::number(1),
        )
    };
    let returned = |set: Expr, handed_on: fn(Expr) -> Stmt| {
        let blocks = |set: Expr| {
            vec![
                block(
                    0,
                    vec![Stmt::brif(Cond::Eq, r(2), Expr::number(0), 2), br(1)],
                ),
                block(1, vec![assign(1, set), br(3)]),
                block(2, vec![assign(1, Expr::number(0)), br(3)]),
                block(
                    3,
                    vec![
                        assign(
                            0,
                            Expr::unfolded(BinOp::And, r(1), Expr::number(0xffff_ffff)),
                        ),
                        handed_on(r(0)),
                    ],
                ),
            ]
        };
        verdict(blocks(partial()), blocks(set))
    };
    let ret = |value: Expr| ret(value);
    assert_eq!(returned(Expr::number(1), ret), Verdict::Proved);
    assert_eq!(returned(Expr::number(0x1201), ret), Verdict::Proved);
    assert!(not_proved(&returned(Expr::number(7), ret)));
    let called = |value: Expr| call_of(Convention::SysV, Some(vec![value]));
    assert_eq!(returned(Expr::number(1), called), Verdict::Proved);
    assert!(not_proved(&returned(Expr::number(7), called)));
    let branched = |value: Expr| Stmt::brif(Cond::Eq, value, Expr::number(1), 0);
    assert!(matches!(
        returned(Expr::number(1), branched),
        Verdict::NotProved { what, .. } if what.contains("Brif")
    ));
}

#[test]
fn an_undefined_value_handed_on_pairs_beside_a_store_that_is_removed() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    let handed = |stored: Expr, removed: bool| {
        let mut stmts = vec![
            call_of(Convention::SysV, Some(vec![undefined()])),
            ret(Expr::number(0)),
        ];
        if !removed {
            stmts.insert(0, store(r(3), stored));
        }
        vec![block(0, stmts)]
    };
    let removed = |stored: Expr| verdict(handed(stored.clone(), false), handed(stored, true));
    assert_eq!(removed(Expr::load(r(3), 8)), Verdict::Proved);
    assert_ne!(removed(Expr::number(1)), Verdict::Proved);
    assert_ne!(removed(undefined()), Verdict::Proved);
    // The value of a store.
    let kept = |removed: bool| {
        let mut stmts = vec![store(r(4), undefined()), ret(Expr::number(0))];
        if !removed {
            stmts.insert(0, store(r(3), Expr::load(r(3), 8)));
        }
        vec![block(0, stmts)]
    };
    assert_eq!(verdict(kept(false), kept(true)), Verdict::Proved);
}

#[test]
fn only_what_undefined_bits_reach_may_be_anything() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    // r1 is undefined; a value computed from it is returned.
    let returned = |old: Expr, new: u64| {
        let side = |value: Expr| vec![block(0, vec![assign(1, undefined()), ret(value)])];
        verdict(side(old), side(Expr::number(new)))
    };
    let op = |op, rhs: Expr| Expr::unfolded(op, r(1), rhs);
    let number = Expr::number;
    for (old, reached, missed) in [
        (op(BinOp::Mul, number(2)), 6, 1),
        (op(BinOp::Mul, number(12)), 4, 2),
        (op(BinOp::Add, number(5)), 0, u64::MAX),
        (op(BinOp::Shl, number(4)), 0x30, 0x38),
        (op(BinOp::Shr, number(60)), 15, 16),
        (op(BinOp::And, number(6)), 4, 1),
        (op(BinOp::Or, number(6)), 7, 1),
        (op(BinOp::Xor, r(1)), 0, 1),
        (op(BinOp::Sub, r(1)), 0, 1),
        // Other bits of it in each part.
        (
            Expr::unfolded(
                BinOp::Or,
                op(BinOp::And, number(!0xff)),
                op(BinOp::And, number(1)),
            ),
            0x1201,
            2,
        ),
        (
            Expr::unfolded(BinOp::And, op(BinOp::And, r(6)), number(1)),
            0,
            1,
        ),
        (
            Expr::select(Cond::Eq, 64, r(1), number(3), number(1), number(0)),
            1,
            2,
        ),
        (
            Expr::select(Cond::Cc, 64, r(1), number(0), number(1), number(0)),
            0,
            1,
        ),
    ] {
        assert_eq!(returned(old.clone(), reached), Verdict::Proved, "{old:?}");
        // Every value is reached by a sum.
        if missed != u64::MAX {
            assert!(not_proved(&returned(old.clone(), missed)), "{old:?}");
        }
    }
    // Each of several results on its own.
    let both = |value: Expr| Expr::apply(vlk_ir::ir::Operation::Results, vec![value, r(6)]);
    let old = op(BinOp::And, number(6));
    assert_eq!(
        verdict(
            vec![block(
                0,
                vec![assign(1, undefined()), ret(both(old.clone()))]
            )],
            vec![block(0, vec![ret(both(number(4)))])],
        ),
        Verdict::Proved
    );
    assert!(not_proved(&verdict(
        vec![block(0, vec![assign(1, undefined()), ret(both(old))])],
        vec![block(0, vec![ret(both(number(1)))])],
    )));
    // One of them undefined, where the other is not.
    let results = |first: Expr, second: Expr| {
        Expr::apply(vlk_ir::ir::Operation::Results, vec![first, second])
    };
    let left = |value: Expr| vec![block(0, vec![assign(1, undefined()), ret(value)])];
    let old = left(results(r(6), r(1)));
    assert_eq!(
        verdict(old.clone(), left(results(r(6), undefined()))),
        Verdict::Proved
    );
    assert!(not_proved(&verdict(old, left(results(undefined(), r(1))))));
    let side = |value: Expr| vec![block(0, vec![assign(1, undefined()), ret(value)])];
    let given = assumed(&application(side(r(1)), side(number(0))));
    assert!(given.contains(&Assumption::UndefinedApart));
}

#[test]
fn samples_are_models_of_the_query() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let mut solver = Solver::start().expect("z3");
    let declared = "(declare-const a0 (_ BitVec 64))\n(declare-const b0 (_ BitVec 64))\n\
                    (define-fun d0 () Bool (= b0 a0))\n\
                    (define-fun d1 () Bool (bvult a0 (_ bv2 64)))\n";
    let pinned = format!("{declared}(assert (and d0 (= a0 (_ bv7 64))))\n");
    for seed in 0..8 {
        assert_eq!(
            solver.sample(&pinned, 5_000_000, &["d0", "d1"], seed),
            Some(vec![true, false])
        );
    }
    let contradicted = format!("{declared}(assert (and d0 (not d0)))\n");
    assert_eq!(solver.sample(&contradicted, 5_000_000, &["d0"], 0), None);
    // The sampling process keeps a query between samples and takes another in between.
    let other = format!("{declared}(assert (and (not d0) (= a0 (_ bv1 64))))\n");
    for seed in 0..4 {
        assert_eq!(
            solver.sample(&other, 5_000_000, &["d0", "d1"], seed),
            Some(vec![false, true])
        );
        assert_eq!(
            solver.sample(&pinned, 5_000_000, &["d0", "d1"], seed),
            Some(vec![true, false])
        );
        assert_eq!(
            solver.sample(&pinned, 5_000_000, &["d0", "d1"], seed + 8),
            Some(vec![true, false])
        );
    }
    // Sampling leaves the solver's own process able to use the tactics
    // that refuse unsat cores.
    let free = "(declare-const b1 (_ BitVec 64))\n\
                (define-fun d2 () Bool (= ((_ extract 7 0) b1) #x01))\n(assert d2)\n";
    assert!(matches!(
        solver.values(free, 5_000_000, Strategy::WordLevel, &["d2"]),
        Reply::Sat(values) if values == [true]
    ));
}

#[test]
fn slow_computations_are_abstracted_alike() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    use super::abstraction::abstracted;
    let declared = "(set-option :produce-models true)\n\
                    (declare-const a1 (_ BitVec 64))\n(declare-const b1 (_ BitVec 64))\n\
                    (declare-const h (_ BitVec 64))\n";
    let product = |x: &str| {
        format!(
            "(fp.to_ieee_bv (fp.mul RNE ((_ to_fp 11 53) ((_ extract 63 0) {x})) \
             ((_ to_fp 11 53) h)))"
        )
    };
    let integer = |x: &str| {
        format!(
            "(let ((operand0 {})) (ite (fp.isNaN ((_ to_fp 11 53) operand0)) (_ bv0 64) \
             ((_ fp.to_sbv 64) RTZ (fp.roundToIntegral RTZ ((_ to_fp 11 53) operand0)))))",
            product(x)
        )
    };
    let alike = format!(
        "{declared}(define-fun d0 () Bool (= b1 a1))\n\
         (define-fun d1 () Bool (= {} {}))\n(assert (and d0 (not d1)))\n",
        integer("b1"),
        integer("a1")
    );
    let text = abstracted(&alike).expect("an abstraction");
    assert!(!text.contains("fp."), "{text}");
    let mut solver = Solver::start().expect("z3");
    assert!(matches!(
        solver.answer(&text, 5_000_000, Strategy::WordLevel, &[]),
        Reply::Unsat
    ));
    let less = format!("{declared}(assert (fp.lt ((_ to_fp 11 53) a1) ((_ to_fp 11 53) a1)))\n");
    assert!(matches!(
        solver.answer(&less, 5_000_000, Strategy::WordLevel, &[]),
        Reply::Unsat
    ));
    let text = abstracted(&less).expect("an abstraction");
    assert!(matches!(
        solver.answer(&text, 5_000_000, Strategy::WordLevel, &[]),
        Reply::Sat(_)
    ));
    assert!(matches!(
        solver.values(&less, 5_000_000, Strategy::WordLevel, &[]),
        Reply::Unsat
    ));
    let named = format!(
        "{declared}(define-fun d0 () Bool (fp.lt ((_ to_fp 11 53) a1) ((_ to_fp 11 53) a1)))\n\
         (assert d0)\n"
    );
    assert!(matches!(
        solver.values(&named, 5_000_000, Strategy::WordLevel, &["d0"]),
        Reply::Sat(values) if values == [true]
    ));
    assert!(solver.guessed);
    solver.exact = true;
    assert!(matches!(
        solver.values(&named, 5_000_000, Strategy::WordLevel, &["d0"]),
        Reply::Unsat
    ));
    let commuted = "(declare-const a0 (_ BitVec 64))\n(declare-const b0 (_ BitVec 64))\n\
                    (define-fun d0 () Bool (= (bvmul a0 b0) (bvmul b0 a0)))\n(assert (not d0))\n";
    assert!(matches!(
        solver.values(commuted, 5_000_000, Strategy::WordLevel, &["d0"]),
        Reply::Unsat
    ));
    let doubled = "(declare-const a0 (_ BitVec 64))\n(declare-const b0 (_ BitVec 64))\n\
                   (define-fun d0 () Bool (= (bvmul a0 b0) #x0000000000000006))\n(assert d0)\n";
    assert!(matches!(
        solver.values(doubled, 5_000_000, Strategy::WordLevel, &["d0"]),
        Reply::Sat(values) if values == [true]
    ));
    let products = "(declare-const a0 (_ BitVec 64))\n(declare-const b0 (_ BitVec 64))\n\
                    (declare-const c0 (_ BitVec 64))\n\
                    (assert (and (= a0 b0) (not (= (bvmul a0 (bvsdiv c0 a0)) \
                    (bvmul b0 (bvsdiv c0 b0))))))\n";
    let text = abstracted(products).expect("an abstraction");
    assert!(
        !text.contains("bvmul") && !text.contains("bvsdiv"),
        "{text}"
    );
    assert!(matches!(
        solver.answer(&text, 5_000_000, Strategy::WordLevel, &[]),
        Reply::Unsat
    ));
    let commuted = "(declare-const a0 (_ BitVec 64))\n(declare-const b0 (_ BitVec 64))\n\
                    (assert (not (= (bvmul a0 b0) (bvmul b0 a0))))\n";
    let text = abstracted(commuted).expect("an abstraction");
    assert!(matches!(
        solver.answer(&text, 5_000_000, Strategy::WordLevel, &[]),
        Reply::Sat(_)
    ));
    assert_eq!(
        abstracted(
            "(declare-const a0 (_ BitVec 64))\n(assert (= (bvmul a0 #x0000000000000003) a0))\n"
        ),
        None
    );
    assert_eq!(
        abstracted("(declare-const a0 (_ BitVec 64))\n(assert true)\n"),
        None
    );
}

#[test]
fn a_product_takes_the_constants_the_query_states_its_operands_to_be() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    use super::abstraction::abstracted;
    // The product of c0 and a0 has no constant operand, so that something is abstracted.
    let query = |facts: &str, operand: &str| {
        format!(
            "(declare-const a0 (_ BitVec 64))\n(declare-const b0 (_ BitVec 64))\n\
             (declare-const c0 (_ BitVec 64))\n\
             (define-fun d0 () (_ BitVec 64) (bvand b0 #x00000000ffffffff))\n\
             (define-fun d1 () Bool {facts})\n\
             (assert (and (and true d1) (= (bvmul c0 a0) a0) \
             (not (= (bvmul a0 {operand}) (bvmul a0 (_ bv40 64))))))\n"
        )
    };
    let mut solver = Solver::start().expect("z3");
    let mut proved = |facts: &str, operand: &str| {
        let text = abstracted(&query(facts, operand)).expect("an abstraction");
        let reply = solver.answer(&text, 5_000_000, Strategy::WordLevel, &[]);
        matches!(reply, Reply::Unsat)
    };
    let low = "(bvand b0 #x00000000ffffffff)";
    assert!(proved("(= b0 (_ bv40 64))", "b0"));
    assert!(proved("(= (_ bv40 64) b0)", "b0"));
    assert!(proved(&format!("(= {low} (_ bv40 64))"), low));
    assert!(proved(&format!("(= {low} (_ bv40 64))"), "d0"));
    assert!(!proved("(= b0 (_ bv41 64))", "b0"));
    assert!(!proved("(or (= b0 (_ bv40 64)) (= a0 b0))", "b0"));
    assert!(!proved("(not (= b0 (_ bv40 64)))", "b0"));
}

#[test]
fn a_product_by_a_constant_is_abstracted_with_the_others_on_request() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    use super::abstraction::{abstracted, abstracted_wholly};
    let mut solver = Solver::start().expect("z3 starts");
    // One side multiplies by a value its bounds prove constant, the other by the constant.
    let folded = "(declare-const a0 (_ BitVec 64))\n(declare-const b0 (_ BitVec 64))\n\
                  (assert (and (bvule b0 #x0000000000000007) (bvuge b0 #x0000000000000007) \
                  (not (= (bvmul a0 b0) (bvmul a0 #x0000000000000007)))))\n";
    let partly = abstracted(folded).expect("an abstraction");
    assert!(partly.contains("bvmul"), "{partly}");
    assert!(matches!(
        solver.answer(&partly, 5_000_000, Strategy::WordLevel, &[]),
        Reply::Sat(_)
    ));
    let wholly = abstracted_wholly(folded).expect("an abstraction");
    assert!(!wholly.contains("bvmul"), "{wholly}");
    assert!(matches!(
        solver.answer(&wholly, 5_000_000, Strategy::WordLevel, &[]),
        Reply::Unsat
    ));
    // A product by a constant is not one of another constant.
    let other = "(declare-const a0 (_ BitVec 64))\n\
                 (assert (not (= (bvmul a0 #x0000000000000007) (bvmul a0 #x0000000000000009))))\n";
    assert_eq!(abstracted(other), None);
    let wholly = abstracted_wholly(other).expect("an abstraction");
    assert!(matches!(
        solver.answer(&wholly, 5_000_000, Strategy::WordLevel, &[]),
        Reply::Sat(_)
    ));
    assert_eq!(
        abstracted_wholly(
            "(declare-const a0 (_ BitVec 64))\n(declare-const b0 (_ BitVec 64))\n\
             (assert (not (= (bvmul a0 b0) (bvmul b0 a0))))\n"
        ),
        None
    );
    solver.wholly = true;
    assert!(matches!(
        solver.values(folded, 5_000_000, Strategy::WordLevel, &[]),
        Reply::Unsat
    ));
}

#[test]
fn loads_read_the_constant_data_at_computed_addresses() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let load = |addr| Expr::load(addr, 2);
    let before = vec![block(
        0,
        vec![
            assign(1, Expr::number(0x1010)),
            assign(
                1,
                load(Expr::unfolded(BinOp::Add, r(1), Expr::number(0x10))),
            ),
            ret(r(1)),
        ],
    )];
    let folded = |value| vec![block(0, vec![ret(Expr::number(value))])];
    let with = |after, reads: &[(u64, u8)]| {
        let mut application = application(before.clone(), after);
        application.constant_reads = reads.iter().copied().collect();
        check(&application, 50_000_000, 1_000_000_000)
    };
    let data = [(0x1020, 0x34), (0x1021, 0x12)];
    assert_eq!(with(folded(0x1234), &data), Verdict::Proved);
    assert!(not_proved(&with(folded(0x1235), &data)));
    assert!(not_proved(&with(folded(0x1234), &[])));
    // Memory beyond the data stays unknown.
    assert!(not_proved(&with(folded(0x1234), &data[..1])));
    assert_eq!(
        with(vec![block(0, vec![ret(load(Expr::number(0x1020)))])], &data),
        Verdict::Proved
    );
    // A store landing on the data leaves it as it is.
    let stored = vec![block(
        0,
        vec![
            store(r(0), Expr::number(0)),
            ret(load(Expr::number(0x1020))),
        ],
    )];
    let mut application = application(
        stored,
        vec![block(
            0,
            vec![store(r(0), Expr::number(0)), ret(Expr::number(0x1234))],
        )],
    );
    application.constant_reads = data.into_iter().collect();
    assert_eq!(
        check(&application, 50_000_000, 1_000_000_000),
        Verdict::Proved
    );
}

#[test]
fn concrete_runs_read_the_constant_data_the_solver_assumes() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A constant read before a loop, folded, and summed in it: the equation
    // over the sum at the loop holds only with memory holding the data.
    let looping = |first: Expr| {
        vec![
            block(
                0,
                vec![
                    assign(1, first),
                    store(Expr::number(0x1020), r(4)),
                    Stmt::brif(Cond::Eq, r(2), Expr::number(0), 0x20),
                ],
            ),
            block(
                0x10,
                vec![
                    assign(1, Expr::unfolded(BinOp::Add, r(1), r(3))),
                    assign(2, Expr::unfolded(BinOp::Sub, r(2), Expr::number(1))),
                    Stmt::brif(Cond::Ne, r(2), Expr::number(0), 0x10),
                ],
            ),
            block(0x20, vec![ret(r(1))]),
        ]
    };
    let load = Expr::load(Expr::number(0x1020), 2);
    let data: BTreeMap<u64, u8> = [(0x1020, 0x12), (0x1021, 0x34)].into_iter().collect();
    let with = |value, big_endian| {
        let mut application = application(looping(load.clone()), looping(Expr::number(value)));
        application.constant_reads = data.clone();
        application.big_endian = big_endian;
        let candidates = vec![(r(1), r(1))];
        let broken = samples::broken(&application, &candidates);
        (
            broken.iter().all(BTreeSet::is_empty),
            check(&application, 50_000_000, 1_000_000_000),
        )
    };
    let (kept, verdict) = with(0x3412, false);
    assert!(kept);
    assert_eq!(verdict, Verdict::Proved);
    let (kept, verdict) = with(0x1234, true);
    assert!(kept);
    assert_eq!(verdict, Verdict::Proved);
    let (kept, verdict) = with(0x1234, false);
    assert!(!kept);
    assert!(not_proved(&verdict));
}

#[test]
fn literals_fold_from_fixed_code_bytes_only() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    use vlk_base::target::Isa;
    use vlk_loader::loader::{Image, Section};
    const CODE: u64 = 0x1000;
    const DATA: u64 = 0x2000;
    let mut bytes: Vec<u8> = (0..0x20).collect();
    bytes.extend([0x11, 0x22, 0x33, 0x44]);
    let mut image = Image::from_code(Isa::Arm32, CODE, bytes);
    image.sections[0].size = 0x20;
    image.sections[0].file_size = 0x20;
    image.sections.push(Section {
        name: ".data".to_owned(),
        vaddr: DATA,
        size: 4,
        file_offset: Some(0x20),
        file_size: 4,
        executable: false,
        loaded: true,
        read_only: false,
    });
    image.literal_sections.push(CODE..CODE + 0x20);
    image.literal_relocations.insert(CODE + 0x18);
    super::super::constant_data(
        image
            .fixed_data()
            .into_iter()
            .map(|(start, bytes)| (start, bytes.to_vec()))
            .collect(),
    );
    let read = |address| vec![ret(Expr::load(Expr::number(address), 4))];
    let with = |address, value| {
        let mut ir = vlk_ir::ir::FunctionIr::single_block(Isa::Arm32, read(address));
        vlk_analysis::lift::constant_data::fold_constant_data(&mut ir, &image);
        let folded = ir.code.blocks[0].stmts != read(address);
        let before = vec![block(0, read(address))];
        let after = vec![block(0, vec![ret(Expr::number(value))])];
        let mut application = application(before.clone(), after.clone());
        application.constant_reads = super::super::constant_reads(before.iter().chain(&after));
        (folded, check(&application, 50_000_000, 1_000_000_000))
    };
    // Read-only code bytes no relocation writes are the same on every run.
    let (folded, verdict) = with(CODE + 0x14, 0x1716_1514);
    assert!(folded);
    assert_eq!(verdict, Verdict::Proved);
    // The loader writes a relocated word, and the program writable data.
    for address in [CODE + 0x18, DATA] {
        let (folded, verdict) = with(address, image.value(image.read_vaddr(address, 4).unwrap()));
        assert!(!folded);
        assert!(not_proved(&verdict));
    }
    super::super::constant_data(Vec::new());
}

#[test]
fn a_loop_whose_copies_are_coalesced_is_one_loop() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The original computes a step in r66 and copies it to r67; the rewrite
    // keeps the step, its negation and the chosen value all in r58, and
    // the masked base and its address in r60.
    let at = |stmt: Stmt, address: u64| stmt.with_origin(Some(address));
    let total = Expr::load(Expr::number(0x5000), 8);
    let blocks = |coalesced: bool| {
        let pick = |a: RegisterIndex, b: RegisterIndex| if coalesced { a } else { b };
        let (step, copy, negated, base, address) = (
            pick(58, 66),
            pick(58, 67),
            pick(58, 70),
            pick(60, 69),
            pick(60, 72),
        );
        let mut split = vec![at(assign(step, plus(65, -0x200)), 0x10)];
        if !coalesced {
            split.push(at(assign(67, r(66)), 0x14));
        }
        split.push(at(
            assign(
                base,
                Expr::unfolded(
                    BinOp::And,
                    Expr::unfolded(BinOp::Sar, r(step), Expr::number(63)),
                    r(65),
                ),
            ),
            0x18,
        ));
        split.push(at(Stmt::brif(Cond::Cc, r(53), r(56), 9), 0x1c));
        let mut choose = vec![at(
            assign(
                negated,
                Expr::unfolded(BinOp::Sub, Expr::number(0), r(copy)),
            ),
            0x20,
        )];
        if !coalesced {
            choose.push(at(assign(57, r(53)), 0x22));
        }
        choose.extend([
            at(assign(71, Expr::unfolded(BinOp::Sub, r(53), r(56))), 0x24),
            at(
                assign(
                    58,
                    Expr::choice(Cond::Gt, r(negated), r(71), r(71), r(negated)),
                ),
                0x28,
            ),
            at(assign(address, plus(base, 0x4f_0c00)), 0x2c),
        ]);
        if !coalesced {
            choose.push(at(assign(59, r(56)), 0x2e));
        }
        choose.extend([at(Stmt::brif(Cond::Eq, r(52), r(address), 4), 0x30)]);
        let mut step_back = vec![
            at(
                assign(60, Expr::unfolded(BinOp::Add, total.clone(), r(58))),
                0x40,
            ),
            at(store(Expr::number(0x5000), r(60)), 0x44),
            at(
                assign(56, Expr::unfolded(BinOp::Add, r(58), r(pick(56, 59)))),
                0x48,
            ),
        ];
        if !coalesced {
            step_back.push(at(assign(53, r(57)), 0x4c));
        }
        step_back.push(br(1));
        vec![
            block(0, vec![assign(56, Expr::number(0)), br(1)]),
            block(
                1,
                vec![
                    assign(65, total.clone()),
                    Stmt::brif(Cond::Hi, r(65), Expr::number(0x200), 9),
                ],
            ),
            block(2, split),
            block(3, choose),
            block(5, vec![store(plus(4, 0x18), r(58)), br(4)]),
            block(4, step_back),
            block(9, vec![ret(r(56))]),
        ]
    };
    assert!(matches!(
        verdict(blocks(false), blocks(true)),
        Verdict::Proved
    ));
}

#[test]
fn a_run_starts_with_the_frame_apart_from_what_the_registers_and_memory_hold() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A slot read back past stores through an argument, which the frame
    // assumption keeps away from it, however small the argument starts.
    let slot = || plus(4, 8);
    let function = |reloaded: Expr| {
        let mut stmts = vec![assign(4, plus(4, -0x18)), store(slot(), r(1))];
        stmts.extend((0..8).map(|word| store(plus(7, 8 * word), Expr::number(0))));
        stmts.extend([assign(2, reloaded), br(0x20)]);
        vec![
            block(0x10, stmts),
            block(0x20, vec![assign(4, plus(4, 0x18)), ret(r(2))]),
        ]
    };
    let reloaded = Expr::load(slot(), 8);
    let application = followed(function(reloaded), function(r(1)));
    let broken = samples::broken(&application, &[(r(2), r(2))]);
    assert!(broken.iter().all(BTreeSet::is_empty));
    assert_eq!(
        check(&application, 50_000_000, 1_000_000_000),
        Verdict::Proved
    );
}

#[test]
fn both_sides_read_one_memory_after_a_store_only_its_obligations_allow() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let load = |addr: Expr| Expr::load(addr, 8);
    let stored = |addr: Expr, value: Expr, here: bool| {
        let side = |store: Stmt| {
            let (first, then) = if here {
                (vec![store, assign(3, load(r(2))), br(1)], ret(r(3)))
            } else {
                (vec![store, br(1)], ret(load(r(2))))
            };
            vec![block(0, first), block(1, vec![then])]
        };
        verdict(
            side(self::store(r(2), plus(1, 1))),
            side(self::store(addr, value)),
        )
    };
    for here in [false, true] {
        assert_eq!(
            stored(
                r(2),
                Expr::unfolded(BinOp::Sub, r(1), Expr::number(!0)),
                here
            ),
            Verdict::Proved
        );
        for wrong in [
            stored(r(2), plus(1, 2), here),
            stored(plus(2, 8), plus(1, 1), here),
        ] {
            let Verdict::NotProved { what, .. } = &wrong else {
                panic!("{wrong:?}")
            };
            assert!(what.contains("Store"), "{what}");
        }
    }
}

#[test]
fn equations_of_registers_read_later_are_inferred_and_others_are_not_needed() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let function = |assigned: i64, returned: RegisterIndex| {
        vec![
            block(
                0,
                vec![assign(5, plus(1, assigned)), assign(6, plus(1, 1)), br(1)],
            ),
            block(1, vec![Stmt::brif(Cond::Eq, r(2), Expr::number(0), 2)]),
            block(
                2,
                vec![assign(2, plus(2, -1)), assign(7, r(returned)), br(1)],
            ),
        ]
    };
    let returning = |returned: RegisterIndex| {
        let mut blocks = function(1, returned);
        blocks[1].stmts.push(ret(r(7)));
        let mut after = function(2, returned);
        after[1].stmts.push(ret(r(7)));
        verdict(blocks, after)
    };
    assert_eq!(returning(6), Verdict::Proved);
    assert!(not_proved(&returning(5)));
}

#[test]
fn a_register_a_memory_candidate_reads_keeps_its_equation() {
    // The register r2 is read before the second block only.
    let blocks = vec![
        block(0, vec![assign(3, r(2)), br(1)]),
        block(1, vec![ret(r(3))]),
    ];
    let application = application(blocks.clone(), blocks);
    let loaded = Expr::load(r(2), 8);
    let without = vec![(r(2), r(2)), (r(5), r(5))];
    let with = vec![(r(2), r(2)), (r(5), r(5)), (loaded.clone(), loaded)];
    assert_eq!(
        read(&application, &without),
        vec![BTreeSet::from([0]), BTreeSet::new()]
    );
    assert_eq!(
        read(&application, &with),
        vec![BTreeSet::from([0, 2]), BTreeSet::from([0, 2])]
    );
}

#[test]
fn a_frame_address_written_as_nested_offsets_is_followed_on_both_sides() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A slot written and *p, the slot or *p read back, with the stack pointer
    // moved on the original side and the move folded into the addresses on the
    // rewritten side.
    let load = |addr: Expr| Expr::load(addr, 8);
    let nested = Expr::unfolded(BinOp::Add, plus(4, -16), Expr::number(8));
    let checked = |slot_read: bool, stored: Expr| {
        let read = |slot: Expr| if slot_read { load(slot) } else { load(r(2)) };
        let before = vec![block(
            0,
            vec![
                assign(4, plus(4, -16)),
                store(plus(4, 8), r(1)),
                store(r(2), r(3)),
                ret(read(plus(4, 8))),
            ],
        )];
        let after = vec![block(
            0,
            vec![
                store(nested.clone(), stored),
                store(r(2), r(3)),
                ret(read(nested.clone())),
            ],
        )];
        check(&followed(before, after), 50_000_000, 1_000_000_000)
    };
    for slot_read in [false, true] {
        assert_eq!(checked(slot_read, r(1)), Verdict::Proved);
        assert!(not_proved(&checked(slot_read, r(5))));
    }
}

#[test]
fn clauses_are_satisfied_only_by_relations_that_keep_each_of_them() {
    if !vlk_smt::smt::z3_available("relations of Horn clauses") {
        return;
    }
    let clauses = "(set-logic HORN)\n(declare-fun p ((_ BitVec 8)) Bool)\n\
                   (assert (forall ((x (_ BitVec 8))) (=> (= x #x00) (p x))))\n\
                   (assert (forall ((x (_ BitVec 8))) (=> (and (p x) (bvult x #x10)) (p (bvadd x #x01)))))\n\
                   (assert (forall ((x (_ BitVec 8))) (=> (and (p x) (= x #x11)) false)))\n(check-sat)\n";
    let replies = |body: &str| {
        let model = format!("((define-fun p ((x (_ BitVec 8))) Bool {body}))");
        let query = horn::relations::broken(clauses, &model, 1_000_000).expect("relations");
        let mut solver = Solver::start().expect("z3");
        let queries: Vec<&str> = query.split("(reset)\n").skip(1).collect();
        assert_eq!(queries.len(), 3);
        queries
            .into_iter()
            .map(|query| {
                let (query, _) = query.split_once("(check-sat").expect("a check");
                let reply = solver.answer(query, 1_000_000, Strategy::WordLevel, &[]);
                matches!(reply, Reply::Unsat)
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(replies("(bvule x #x10)"), [true, true, true]);
    // Relations z3 has given: nothing holds, though the start does.
    assert_eq!(replies("false"), [false, true, true]);
    assert_eq!(replies("(bvule x #x0f)"), [true, false, true]);
    assert_eq!(replies("true"), [true, true, false]);
    for model in [
        "",
        "()",
        "((declare-fun p ((_ BitVec 8)) Bool))",
        "((define-fun p",
    ] {
        let query = horn::relations::broken(clauses, model, 1_000_000);
        assert!(query.is_none_or(|query| !query.contains("define-fun p")));
    }
}

#[test]
fn a_relation_outside_cycles_is_what_its_clauses_say_whatever_z3_gives() {
    let byte = "(_ BitVec 8)";
    let clauses = |last: &str| {
        format!(
            "(set-logic HORN)\n(declare-fun p ({byte}) Bool)\n(declare-fun q ({byte}) Bool)\n\
             (declare-fun e () Bool)\n\
             (assert (forall ((x {byte})) (=> (= x #x00) (p x))))\n\
             (assert (forall ((x {byte})) (=> (p x) (=> (bvult x #x10) (p (bvadd x #x01))))))\n\
             (assert (forall ((x {byte})) (=> (p x) (q (bvadd x #x01)))))\n\
             (assert (forall ((y {byte})) (=> (and (q y) (= y #x05)) e)))\n\
             (assert (forall ((y {byte})) (=> (and e (q y) {last}) false)))\n(check-sat)\n"
        )
    };
    let model = format!("((define-fun p ((x {byte})) Bool (bvule x #x10)))");
    let query =
        |last: &str| horn::relations::broken(&clauses(last), &model, 1_000_000).expect("relations");
    // The two clauses of the cycle and the one that nothing may fulfil.
    assert_eq!(query("true").matches("(reset)").count(), 3);
    // Without the relation of the cycle, or with a clause of another form that names one z3
    // did not give.
    let cycle = clauses("true");
    assert_eq!(horn::relations::broken(&cycle, "()", 1_000_000), None);
    let other = cycle.replace("(check-sat)", "(assert (or (q #x01) e))\n(check-sat)");
    assert_eq!(horn::relations::broken(&other, &model, 1_000_000), None);
    if !vlk_smt::smt::z3_available("relations of Horn clauses") {
        return;
    }
    let mut solver = Solver::start().expect("z3");
    let mut holds = |last: &str| {
        let query = query(last);
        query.split("(reset)\n").skip(1).all(|query| {
            let (query, _) = query.split_once("(check-sat").expect("a check");
            let reply = solver.answer(query, 1_000_000, Strategy::WordLevel, &[]);
            matches!(reply, Reply::Unsat)
        })
    };
    assert!(holds("(bvugt y #x11)"));
    assert!(!holds("(= y #x11)"));
}

#[test]
fn horn_clauses_take_products_as_values_equal_where_their_arguments_are() {
    use super::abstraction::opaque_clause;
    if !vlk_smt::smt::z3_available("horn clause abstraction") {
        return;
    }
    let clauses = |step: &str| {
        let step = opaque_clause(step).expect("an abstraction");
        assert!(!step.contains("bvmul"), "{step}");
        format!(
            "(set-logic HORN)\n(declare-fun p ((_ BitVec 64) (_ BitVec 64)) Bool)\n\
             (assert (forall ((x (_ BitVec 64))) (p x x)))\n{step}\
             (assert (forall ((b (_ BitVec 64)) (a (_ BitVec 64))) \
             (=> (and (p b a) (distinct b a)) false)))\n(check-sat)\n"
        )
    };
    let step = |rewritten: &str| {
        format!(
            "(assert (forall ((b (_ BitVec 64)) (a (_ BitVec 64)) (y (_ BitVec 64)) \
             (z (_ BitVec 64))) (=> (and (p b a) (= y z)) (p (bvmul b y) {rewritten}))))\n"
        )
    };
    let mut solver = Solver::start().expect("z3");
    // Both sides multiply equal values: the products are equal however they are computed.
    assert!(matches!(
        solver.horn(&clauses(&step("(bvmul a z)")), 10_000_000),
        Reply::Sat(_)
    ));
    // The rewritten side multiplies other values, which the original does not
    // tell apart without knowing the product.
    assert!(!matches!(
        solver.horn(&clauses(&step("(bvmul y a)")), 10_000_000),
        Reply::Sat(_)
    ));
    // An operand bound by a `let` is equal where what it stands for is, and the clause
    // states that outside the `let`.
    for bound in [
        "(let ((t a) (u z)) (let ((t (bvadd t #x0000000000000000))) (bvmul t u)))",
        "(let ((t y)) (bvmul (let ((t a)) t) z))",
    ] {
        assert!(
            matches!(
                solver.horn(&clauses(&step(bound)), 10_000_000),
                Reply::Sat(_)
            ),
            "{bound}"
        );
    }
    assert!(!matches!(
        solver.horn(
            &clauses(&step("(let ((t y)) (let ((u z)) (bvmul t a)))")),
            10_000_000
        ),
        Reply::Sat(_)
    ));
    assert_eq!(
        opaque_clause("(assert (forall ((x (_ BitVec 8))) (=> (= x (bvmul x #x02)) false)))"),
        None
    );
}

fn load_of(addr: Expr, width: u8) -> Expr {
    Expr::load(addr, width)
}

fn store_of(addr: Expr, value: Expr, width: u8) -> Stmt {
    Stmt::store(addr, value, width)
}

fn select(cond: Cond, lhs: Expr, rhs: Expr, then: Expr, els: Expr) -> Expr {
    Expr::choice(cond, lhs, rhs, then, els)
}

/// A side with `m` as memory.
fn loading() -> (crate::Script, side::Side) {
    use crate::{MEMORY, Script};
    let mut script = Script::default();
    let memory = script.declare("m", MEMORY);
    let side = side::Side::new(
        &script.terms,
        "b",
        &std::rc::Rc::default(),
        memory,
        (64, false),
        &std::rc::Rc::default(),
    );
    (script, side)
}

/// The definitions `term` needs, but those of memory and what only they need.
fn needed_text(script: &crate::Script, term: Term) -> String {
    let mut text = String::new();
    let mut seen = BTreeSet::new();
    let mut work = vec![term];
    while let Some(term) = work.pop() {
        if let Some(&index) = script.named.get(&term) {
            let body = script.definitions[index].body;
            if script.terms.sort(body) != Sort::Memory && seen.insert(index) {
                text.push_str(&format!("{} {}\n", script.text(term), script.text(body)));
                work.push(body);
            }
        }
        work.extend(&script.terms.node(term).args);
    }
    text
}

/// The address `past` bytes from `base`.
fn past(script: &crate::Script, base: Term, past: u64) -> Term {
    let t = &script.terms;
    t.apply("bvadd", &[base, t.constant(past)])
}

#[test]
fn horn_clauses_read_a_load_that_compares_addresses_from_the_memory_at_it() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let (mut script, mut side) = loading();
    let (p, x) = (side.term(&mut script, 1), side.term(&mut script, 2));
    let addr = past(&script, p, 8);
    store_at(&mut side, &mut script, addr, x, 8);
    for (addr, width) in [(r(5), 8), (r(5), 4), (plus(1, 8), 8)] {
        let term = side.read(&mut script, &load_of(addr.clone(), width)).term;
        let index = script.named[&term];
        // The body the clauses take is the load's value in every model, shown a byte at a
        // time, which takes the solver a small part of the work the whole value does.
        let horn = script.body(index, true);
        for byte in 0..8 {
            let t = &script.terms;
            let parts = [term, horn].map(|value| t.extract(value, 8 * byte + 7, 8 * byte));
            let (query, _) = script.query(t.test("distinct", &parts));
            let mut z3 = std::process::Command::new("z3")
                .args(["-in", "-smt2"])
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .spawn()
                .expect("z3");
            let mut stdin = z3.stdin.take().expect("stdin");
            std::io::Write::write_all(
                &mut stdin,
                format!("(set-option :rlimit 50000000)\n{query}(check-sat)\n").as_bytes(),
            )
            .expect("write the query");
            drop(stdin);
            let printed = z3.wait_with_output().expect("z3 output").stdout;
            assert_eq!(
                String::from_utf8_lossy(&printed).trim(),
                "unsat",
                "{addr:?}, byte {byte}: {query}"
            );
        }
    }
}

#[test]
fn the_size_of_a_load_past_stores_is_bounded() {
    let size = |stores: usize, nested: bool| {
        let (mut script, mut side) = loading();
        let (p, x) = (side.term(&mut script, 1), side.term(&mut script, 2));
        for k in 0..stores {
            let addr = past(&script, p, 8 * k as u64);
            store_at(&mut side, &mut script, addr, x, 8);
        }
        let addr = if nested { load_of(r(5), 8) } else { r(5) };
        let term = side.read(&mut script, &load_of(addr, 8)).term;
        needed_text(&script, term).len()
    };
    let most = size(side::COMPARED, false);
    assert!(size(side::COMPARED, true) <= 3 * most);
    for stores in [side::COMPARED + 1, 3 * side::COMPARED] {
        assert!(size(stores, false) < most);
    }
}

#[test]
fn a_load_past_more_stores_than_the_bound_keeps_the_bytes_decided_above_them() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let (mut script, mut side) = loading();
    let (p, q, x, y) = (
        side.term(&mut script, 1),
        side.term(&mut script, 5),
        side.term(&mut script, 2),
        side.term(&mut script, 3),
    );
    for k in 0..=side::COMPARED {
        let addr = past(&script, q, 8 * k as u64);
        store_at(&mut side, &mut script, addr, y, 8);
    }
    store_at(&mut side, &mut script, p, x, 4);
    let term = side.read(&mut script, &load_of(r(1), 8)).term;
    // Its upper half is the memory every store leaves, which is the load's value too.
    let t = &script.terms;
    let read = |byte: u64| t.select(side.memory, past(&script, p, byte));
    let expected = t.concat(&[read(7), read(6), read(5), read(4), t.extract(x, 31, 0)]);
    assert_equal(&script, term, expected);
}

/// Asserts that z3 finds `term` equal to `expected` in every model of `script`.
fn assert_equal(script: &crate::Script, term: Term, expected: Term) {
    let (query, _) = script.query(script.terms.test("distinct", &[term, expected]));
    let mut z3 = std::process::Command::new("z3")
        .args(["-in", "-smt2"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("z3");
    let mut stdin = z3.stdin.take().expect("stdin");
    std::io::Write::write_all(&mut stdin, format!("{query}(check-sat)\n").as_bytes())
        .expect("write the query");
    drop(stdin);
    let printed = z3.wait_with_output().expect("z3 output").stdout;
    assert_eq!(String::from_utf8_lossy(&printed).trim(), "unsat", "{query}");
}

#[test]
fn a_load_compared_with_a_store_at_another_base_reads_what_memory_holds() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let at = |side: &mut side::Side, script: &mut crate::Script, index, k: i64| {
        let base = side.term(script, index);
        past(script, base, k as u64)
    };
    for (stored, k, width) in [(4, 8, 4), (6, -5, 2), (4, -3, 1)] {
        for (loaded, l, size) in [(5, 3, 4), (5, -7, 2), (6, 0, 2)] {
            let (mut script, mut side) = loading();
            let x = side.term(&mut script, 2);
            let addr = at(&mut side, &mut script, stored, k);
            store_at(&mut side, &mut script, addr, x, width);
            let term = side.read(&mut script, &load_of(plus(loaded, l), size)).term;
            let addr = at(&mut side, &mut script, loaded, l);
            let t = &script.terms;
            let bytes: Vec<Term> = (0..u64::from(size))
                .rev()
                .map(|byte| t.select(side.memory, past(&script, addr, byte)))
                .collect();
            let expected = t.zero_extend(t.concat(&bytes), 64 - 8 * u32::from(size));
            assert_equal(&script, term, expected);
        }
    }
}

#[test]
fn a_load_takes_each_byte_from_the_last_store_that_may_write_it() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let checked = |stores: Vec<Stmt>, read: Expr, returned: Expr| {
        let function = |value: Expr| {
            let mut stmts = stores.clone();
            stmts.push(ret(value));
            vec![block(0x1000, stmts)]
        };
        verdict(function(load_of(read, 8)), function(returned))
    };
    let around = || vec![store(plus(1, 8), r(2)), store(plus(1, 16), r(3))];
    assert_eq!(checked(around(), plus(1, 8), r(2)), Verdict::Proved);
    assert!(not_proved(&checked(around(), plus(1, 8), r(3))));
    // Half of each store.
    let halves = Expr::unfolded(
        BinOp::Or,
        Expr::unfolded(BinOp::Shr, r(2), Expr::number(32)),
        Expr::unfolded(BinOp::Shl, r(3), Expr::number(32)),
    );
    assert_eq!(checked(around(), plus(1, 12), halves), Verdict::Proved);
    assert!(not_proved(&checked(around(), plus(1, 12), r(2))));
    // The low half and the high half of one store.
    let half = |offset, value: Expr| {
        let function = |value| vec![block(0x1000, [around(), vec![ret(value)]].concat())];
        verdict(function(load_of(plus(1, offset), 4)), function(value))
    };
    let low = Expr::unfolded(BinOp::And, r(2), Expr::number(0xffff_ffff));
    assert_eq!(half(8, low.clone()), Verdict::Proved);
    assert_eq!(
        half(12, Expr::unfolded(BinOp::Shr, r(2), Expr::number(32))),
        Verdict::Proved
    );
    assert!(not_proved(&half(12, low)));
    // A store through another register may write the bytes.
    let other = vec![store(plus(1, 8), r(2)), store(r(5), r(3))];
    assert!(not_proved(&checked(other, plus(1, 8), r(2))));
    assert_eq!(
        checked(
            vec![store(plus(1, 8), r(2)), store(plus(1, 8), r(3))],
            plus(1, 8),
            r(3)
        ),
        Verdict::Proved
    );
}

#[test]
fn a_load_past_a_store_through_another_register_reads_what_the_addresses_decide() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Both load, store and load again; the rewrite picks one of the two values by the
    // distance from the store's address to the load's.
    let hoisted = |returned: Expr| {
        let before = vec![block(
            0x1000,
            vec![
                assign(6, load_of(r(5), 8)),
                store(r(1), r(2)),
                ret(load_of(r(5), 8)),
            ],
        )];
        let after = vec![block(
            0x1000,
            vec![
                assign(6, load_of(r(5), 8)),
                store(r(1), r(2)),
                ret(returned),
            ],
        )];
        verdict(before, after)
    };
    let distance = || Expr::unfolded(BinOp::Sub, r(5), r(1));
    let after_store = || load_of(r(5), 8);
    let below = |els: Expr| select(Cond::Cc, distance(), Expr::number(8), after_store(), els);
    let above = |els: Expr| {
        select(
            Cond::Hi,
            distance(),
            Expr::number(8u64.wrapping_neg()),
            after_store(),
            els,
        )
    };
    // Apart from the stored bytes on both sides, the load reads memory as it was.
    assert_eq!(hoisted(below(above(r(6)))), Verdict::Proved);
    assert!(not_proved(&hoisted(r(6))));
    // Starting in the stored bytes, or before them and reaching into them.
    assert!(not_proved(&hoisted(above(r(6)))));
    assert!(not_proved(&hoisted(below(r(6)))));

    let read = |big_endian: bool, stored: u8, width: u8, returned: Expr| {
        let function = |value: Expr| {
            vec![block(
                0x1000,
                vec![store_of(r(1), r(2), stored), ret(value)],
            )]
        };
        let mut application = application(function(load_of(r(5), width)), function(returned));
        application.big_endian = big_endian;
        check(&application, 50_000_000, 1_000_000_000)
    };
    for big_endian in [false, true] {
        // At the store's address, the stored value, and only there.
        let at = |cond| select(cond, r(5), r(1), r(2), load_of(r(5), 8));
        assert_eq!(read(big_endian, 8, 8, at(Cond::Eq)), Verdict::Proved);
        assert!(not_proved(&read(big_endian, 8, 8, at(Cond::Ne))));
        // Half of it, four bytes in.
        let half = Expr::unfolded(
            BinOp::And,
            Expr::unfolded(
                if big_endian { BinOp::Or } else { BinOp::Shr },
                r(2),
                Expr::number(if big_endian { 0 } else { 32 }),
            ),
            Expr::number(0xffff_ffff),
        );
        let inside = select(Cond::Eq, r(5), plus(1, 4), half, load_of(r(5), 4));
        assert_eq!(read(big_endian, 8, 4, inside), Verdict::Proved);
        // A load wider than the store: the stored half, and memory past it.
        let low = Expr::unfolded(BinOp::And, r(2), Expr::number(0xffff_ffff));
        let (stored_half, kept_half) = if big_endian {
            (
                Expr::unfolded(BinOp::Shl, low, Expr::number(32)),
                0xffff_ffff,
            )
        } else {
            (low, 0xffff_ffff_0000_0000)
        };
        let wider = Expr::unfolded(
            BinOp::Or,
            Expr::unfolded(BinOp::And, load_of(r(5), 8), Expr::number(kept_half)),
            stored_half,
        );
        let wider = select(Cond::Eq, r(5), r(1), wider, load_of(r(5), 8));
        assert_eq!(read(big_endian, 4, 8, wider), Verdict::Proved);
    }
}

#[test]
fn a_big_endian_load_over_narrower_stores_is_their_values_joined() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let isa = vlk_base::target::Isa::PowerPc;
    let sp = vlk_arch::arch::stack_pointer(isa);
    let slot = |offset| Expr::unfolded(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let stores = vec![
        store_of(slot(0x10), r(3), 4),
        store_of(slot(0x14), r(4), 2),
        store_of(slot(0x16), r(5), 2),
    ];
    let mut stmts = stores.clone();
    stmts.push(ret(load_of(slot(0x10), 8)));
    let mut ir = vlk_ir::ir::FunctionIr::single_block(isa, stmts);
    ir.big_endian = true;
    let before = ir.code.blocks.to_vec();
    vlk_analysis::passes::memory::forward_stored_values(&mut ir);
    assert!(!ir.render().contains("load"), "{}", ir.render());
    let against = |after: Vec<Block>| {
        let mut application = application(before.clone(), after);
        application.big_endian = true;
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(against(ir.code.blocks.to_vec()), Verdict::Proved);
    // The words in the other order.
    let low = |register| Expr::unfolded(BinOp::And, r(register), Expr::number(0xffff_ffff));
    let mut swapped = stores;
    swapped.push(ret(Expr::unfolded(
        BinOp::Or,
        Expr::unfolded(BinOp::Shl, low(4), Expr::number(32)),
        low(3),
    )));
    let start = before[0].start;
    assert!(not_proved(&against(vec![block(start, swapped)])));
}

#[test]
fn a_store_compared_with_part_of_a_load_starts_at_that_part() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The newer store gives the load's low bytes; the older one, through another register,
    // may give some of the others.
    let function = |newer: u8, hoist: bool, returned: Expr| {
        let mut stmts = Vec::new();
        if hoist {
            stmts.push(assign(6, load_of(r(5), 8)));
        }
        stmts.extend([
            store(r(1), r(2)),
            store_of(r(5), r(3), newer),
            ret(returned),
        ]);
        vec![block(0x1000, stmts)]
    };
    let masked = |value: Expr, mask: u64| Expr::unfolded(BinOp::And, value, Expr::number(mask));
    let or = |a: Expr, b: Expr| Expr::unfolded(BinOp::Or, a, b);
    // Four bytes past the load's address, the older store gives the high four bytes.
    let starts = or(
        Expr::unfolded(BinOp::Shl, r(2), Expr::number(32)),
        masked(r(3), 0xffff_ffff),
    );
    assert_eq!(
        verdict(
            function(4, false, load_of(r(5), 8)),
            function(
                4,
                false,
                select(Cond::Eq, r(1), plus(5, 4), starts, load_of(r(5), 8))
            )
        ),
        Verdict::Proved
    );
    // Two bytes before it, the older store gives bytes two to five from its own four to
    // seven, and memory keeps the last two.
    let shifted = or(
        or(
            masked(r(3), 0xffff),
            Expr::unfolded(
                BinOp::Shl,
                Expr::unfolded(BinOp::Shr, r(2), Expr::number(32)),
                Expr::number(16),
            ),
        ),
        masked(r(6), 0xffff_0000_0000_0000),
    );
    let before = function(2, true, load_of(r(5), 8));
    let after = |value: Expr| {
        function(
            2,
            true,
            select(Cond::Eq, r(1), plus(5, -2), value, load_of(r(5), 8)),
        )
    };
    assert_eq!(verdict(before.clone(), after(shifted)), Verdict::Proved);
    assert!(not_proved(&verdict(
        before,
        after(or(
            masked(r(3), 0xffff),
            Expr::unfolded(BinOp::Shl, r(2), Expr::number(16))
        ))
    )));
}

#[test]
fn a_store_through_another_frame_base_gives_the_slot_it_writes() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A frame pointer set in one block; in the next, a slot written through it and read
    // back through the stack pointer, whose terms there share no base.
    let checked = |read: i64, returned: Expr| {
        let function = |returned: Expr| {
            vec![
                block(
                    0x1000,
                    vec![assign(4, plus(4, -32)), assign(5, plus(4, 16)), br(0x2000)],
                ),
                block(0x2000, vec![store_of(plus(5, -8), r(3), 4), ret(returned)]),
            ]
        };
        check(
            &followed(function(load_of(plus(4, read), 2)), function(returned)),
            50_000_000,
            1_000_000_000,
        )
    };
    let bytes = |shift: u64| {
        Expr::unfolded(
            BinOp::And,
            Expr::unfolded(BinOp::Shr, r(3), Expr::number(shift)),
            Expr::number(0xffff),
        )
    };
    assert_eq!(checked(8, bytes(0)), Verdict::Proved);
    assert_eq!(checked(10, bytes(16)), Verdict::Proved);
    assert!(not_proved(&checked(9, bytes(0))));
    assert!(not_proved(&checked(12, bytes(16))));
}

#[test]
fn a_store_into_constant_data_leaves_the_bytes_a_load_reads_there() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let data = [(0x1020, 0x34), (0x1021, 0x12)];
    // A byte stored through r0 and read back through `read`.
    let checked = |read: Expr, returned: Expr| {
        let function = |value: Expr| {
            vec![block(
                0,
                vec![store_of(r(0), Expr::number(0), 1), ret(value)],
            )]
        };
        let mut application = application(function(load_of(read, 1)), function(returned));
        application.constant_reads = data.into_iter().collect();
        check(&application, 50_000_000, 1_000_000_000)
    };
    let held = select(
        Cond::Eq,
        r(0),
        Expr::number(0x1020),
        Expr::number(0x34),
        select(
            Cond::Eq,
            r(0),
            Expr::number(0x1021),
            Expr::number(0x12),
            Expr::number(0),
        ),
    );
    assert_eq!(checked(r(0), held.clone()), Verdict::Proved);
    assert!(not_proved(&checked(r(0), Expr::number(0))));
    // Through another register, where the two addresses are equal.
    let other = |value: Expr| select(Cond::Eq, r(1), r(0), value, load_of(r(1), 1));
    assert_eq!(checked(r(1), other(held)), Verdict::Proved);
    assert!(not_proved(&checked(r(1), other(Expr::number(0)))));
}

#[test]
fn a_frame_reached_only_through_its_bases_stays_apart_from_callees() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A frame pointer copied from the stack pointer, a slot written, a call, and the slot
    // read back through the frame pointer.
    let checked = |argument: Option<Expr>, leaked: bool| {
        let function = |returned: Expr| {
            let mut stmts = vec![
                assign(4, plus(4, -32)),
                assign(5, r(4)),
                store(plus(4, 8), r(3)),
            ];
            if leaked {
                stmts.push(store(r(2), r(5)));
            }
            stmts.push(call_of(
                Convention::SysV,
                Some(argument.clone().into_iter().collect()),
            ));
            stmts.push(ret(returned));
            vec![block(0x1000, stmts)]
        };
        let (before, after) = (function(load_of(plus(5, 8), 8)), function(r(3)));
        let frames = Frames {
            before: stack_offsets(&before, 4, &[]).expect("the original's stack pointer"),
            after: stack_offsets(&after, 4, &[]).expect("the rewritten stack pointer"),
        };
        check(
            &Application {
                private_frame: private_frame(&before, &[], 4),
                frames: Some(frames),
                ..followed(before, after)
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked(None, false), Verdict::Proved);
    assert_eq!(checked(Some(r(2)), false), Verdict::Proved);
    // The frame handed to the callee, directly or through memory.
    assert!(not_proved(&checked(Some(plus(5, 8)), false)));
    assert!(not_proved(&checked(None, true)));
}

#[test]
fn loads_read_through_stores_translate_to_integers() {
    // Every kind of byte a load takes: from a store at the same base, compared with a store
    // through another register, and from memory before them.
    let (mut script, mut side) = loading();
    let (p, x, y) = (
        side.term(&mut script, 1),
        side.term(&mut script, 2),
        side.term(&mut script, 3),
    );
    let addr = past(&script, p, 8);
    store_at(&mut side, &mut script, addr, x, 8);
    store_at(&mut side, &mut script, y, x, 4);
    let loads: Vec<Term> = [plus(1, 4), plus(1, 10), r(5)]
        .into_iter()
        .map(|addr| side.read(&mut script, &load_of(addr, 8)).term)
        .collect();
    let t = &script.terms;
    let (query, _) = script.query(t.not(t.equal(loads[0], loads[2])));
    assert!(crate::integer::translate(&query).is_some(), "{query}");
    let (query, _) = script.query(t.not(t.equal(loads[1], loads[2])));
    assert!(crate::integer::translate(&query).is_some());
}

#[test]
fn a_pointer_and_index_in_other_registers_load_the_same() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The rewrite keeps a loop's pointer and index in registers of its own, as splitting
    // variables does, and the loop stores through another base before each load.
    let load = |addr: Expr| Expr::load(addr, 1);
    let blocks = |pointer: RegisterIndex, index: RegisterIndex, first: u64| {
        vec![
            block(
                0,
                vec![
                    assign(pointer, r(1)),
                    assign(index, Expr::number(first)),
                    br(1),
                ],
            ),
            block(
                1,
                vec![
                    store(r(6), r(2)),
                    assign(3, load(Expr::unfolded(BinOp::Add, r(pointer), r(index)))),
                    store(plus(6, 8), r(3)),
                    assign(index, plus(index, 1)),
                    Stmt::brif(Cond::Ne, r(index), Expr::number(16), 1),
                ],
            ),
            block(2, vec![ret(r(3))]),
        ]
    };
    assert_eq!(
        verdict(blocks(10, 9, 0), blocks(20, 21, 0)),
        Verdict::Proved
    );
    assert!(!matches!(
        verdict(blocks(10, 9, 0), blocks(20, 21, 1)),
        Verdict::Proved
    ));
}

#[test]
fn an_address_both_sides_split_differently_is_one_address() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The original keeps a pointer past a table and loads at a small constant from it;
    // the rewrite loads from the table's start at the whole constant. Each loop pass
    // stores through another pointer first.
    let load = |addr: Expr| Expr::load(addr, 8);
    let table = Expr::unfolded(BinOp::Mul, r(2), Expr::number(8));
    let blocks = |entry: Vec<Stmt>, at: Expr| {
        vec![
            block(0, [entry, vec![br(1)]].concat()),
            block(
                1,
                vec![
                    store(r(6), r(4)),
                    assign(3, load(at)),
                    store(plus(6, 8), r(3)),
                    assign(6, plus(6, 16)),
                    Stmt::brif(Cond::Ne, r(3), Expr::number(0), 1),
                ],
            ),
            block(2, vec![ret(r(3))]),
        ]
    };
    let checked = |offset: i64| {
        verdict(
            blocks(
                vec![assign(
                    1,
                    Expr::unfolded(BinOp::Add, table.clone(), Expr::number(0x10000)),
                )],
                plus(1, 520),
            ),
            blocks(vec![assign(9, table.clone())], plus(9, offset)),
        )
    };
    assert_eq!(checked(0x10000 + 520), Verdict::Proved);
    assert!(!matches!(checked(0x10000 + 528), Verdict::Proved));
}

#[test]
fn a_partial_write_keeps_the_other_bits_equal() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The low byte the loop writes last is never read before the head
    // writes it again; the bits above it, which a narrow store reads, stay
    // the same on both sides.
    let high = Expr::number(!0xff);
    let partial = |low: Expr| {
        assign(
            14,
            Expr::unfolded(
                BinOp::Or,
                Expr::unfolded(BinOp::And, r(14), high.clone()),
                Expr::unfolded(BinOp::And, low, Expr::number(0xff)),
            ),
        )
    };
    let function = |last: Stmt| {
        vec![
            block(
                0,
                vec![
                    partial(r(1)),
                    Stmt::store(Expr::number(0x1000), r(14), 4),
                    Stmt::brif(Cond::Eq, r(2), Expr::number(0), 2),
                ],
            ),
            block(
                1,
                vec![last, assign(1, plus(1, 3)), assign(2, plus(2, -1)), br(0)],
            ),
            block(2, vec![ret(Expr::number(0))]),
        ]
    };
    let checked = |after| verdict(function(partial(r(3))), after);
    assert_eq!(
        checked(function(assign(
            14,
            Expr::unfolded(BinOp::And, r(14), high.clone())
        ))),
        Verdict::Proved
    );
    assert!(not_proved(&checked(function(assign(
        14,
        Expr::unfolded(BinOp::And, r(14), Expr::number(!0x1ff))
    )))));
}

#[test]
fn a_dropped_copy_no_instruction_gave_leaves_the_result() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let at = |stmt: Stmt, address: u64| stmt.with_origin(Some(address));
    // A copy the rewrite drops, which no instruction gave, sits between
    // statements both sides keep.
    let before = vec![
        block(0, vec![assign(14, r(0)), br(1)]),
        block(
            1,
            vec![
                at(
                    assign(10, Expr::unfolded(BinOp::Sub, r(14), Expr::number(2))),
                    0x10,
                ),
                assign(11, r(10)),
                at(assign(12, Expr::unfolded(BinOp::And, r(14), r(10))), 0x12),
                ret(r(12)),
            ],
        ),
    ];
    let after = |constant: u64| {
        vec![
            block(0, vec![assign(15, r(0)), br(1)]),
            block(
                1,
                vec![
                    at(
                        assign(
                            20,
                            Expr::unfolded(BinOp::Sub, r(15), Expr::number(constant)),
                        ),
                        0x10,
                    ),
                    at(assign(12, Expr::unfolded(BinOp::And, r(15), r(20))), 0x12),
                    ret(r(12)),
                ],
            ),
        ]
    };
    assert_eq!(verdict(before.clone(), after(2)), Verdict::Proved);
    assert!(not_proved(&verdict(before, after(3))));
}

#[test]
fn a_copy_an_instruction_loses_leaves_what_it_computes() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let at = |stmt: Stmt, address: u64| stmt.with_origin(Some(address));
    // One instruction computes a value and copies another, and the rewrite
    // drops the copy: the computed values still pair, and with them what
    // they read on entry.
    let before = vec![
        block(0, vec![assign(14, r(0)), assign(16, r(1)), br(1)]),
        block(
            1,
            vec![
                assign(9, Expr::unfolded(BinOp::Xor, r(14), r(16))),
                at(assign(10, Expr::unfolded(BinOp::Sub, r(14), r(16))), 0x10),
                at(assign(11, r(9)), 0x10),
                ret(Expr::unfolded(BinOp::Add, r(10), r(11))),
            ],
        ),
    ];
    let after = |constant: u64| {
        vec![
            block(
                0,
                vec![
                    assign(15, r(0)),
                    assign(17, plus(1, constant as i64 - 2)),
                    br(1),
                ],
            ),
            block(
                1,
                vec![
                    assign(9, Expr::unfolded(BinOp::Xor, r(15), r(17))),
                    at(assign(20, Expr::unfolded(BinOp::Sub, r(15), r(17))), 0x10),
                    ret(Expr::unfolded(BinOp::Add, r(20), r(9))),
                ],
            ),
        ]
    };
    assert_eq!(verdict(before.clone(), after(2)), Verdict::Proved);
    assert!(not_proved(&verdict(before, after(3))));
}

#[test]
fn a_dropped_32_bit_copy_of_a_value_that_fits_keeps_the_loop_equal() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // x = (a & m) >> 5; loop { y = *(0x5000 + x * 4); if y & 1 return 1; t = x & m;
    // u = y & m; if u != b { x = t & m; continue } return x }, where coalescing
    // drops t, u and the copy back.
    const M: u64 = 0xffff_ffff;
    let masked = |index: RegisterIndex| Expr::unfolded(BinOp::And, r(index), Expr::number(M));
    let function = |copies: bool| {
        let (t, u) = if copies { (12, 13) } else { (10, 11) };
        let mut tail = Vec::new();
        if copies {
            tail.push(assign(12, masked(10)));
            tail.push(assign(13, masked(11)));
        }
        tail.push(Stmt::brif(Cond::Ne, masked(u), r(9), 1));
        vec![
            block(
                0,
                vec![
                    assign(
                        10,
                        Expr::unfolded(
                            BinOp::And,
                            Expr::unfolded(BinOp::Shr, masked(0), Expr::number(5)),
                            Expr::number(M),
                        ),
                    ),
                    br(2),
                ],
            ),
            block(
                1,
                if copies {
                    vec![assign(10, masked(t))]
                } else {
                    Vec::new()
                },
            ),
            block(
                2,
                vec![
                    assign(
                        11,
                        Expr::load(
                            Expr::unfolded(
                                BinOp::Add,
                                Expr::number(0x5000),
                                Expr::unfolded(BinOp::Mul, r(10), Expr::number(4)),
                            ),
                            4,
                        ),
                    ),
                    Stmt::brif(
                        Cond::Ne,
                        Expr::unfolded(BinOp::And, r(11), Expr::number(1)),
                        Expr::number(0),
                        5,
                    ),
                ],
            ),
            block(3, tail),
            block(4, vec![ret(r(10))]),
            block(5, vec![ret(Expr::number(1))]),
        ]
    };
    assert_eq!(verdict(function(true), function(false)), Verdict::Proved);
}

#[test]
fn a_split_parameter_stored_and_read_back_keeps_the_equations_of_its_halves() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A 64-bit parameter whose halves a loop steps and stores, a second loop
    // folding the stored words back: on the rewritten side the halves come from
    // the variable, which the original never reads. The loops' equations of the
    // halves hold on entry only through those relating each half to it.
    let w = |index| Expr::reg(index, 32);
    let set = |index, width, value| Stmt::assign(RegRef::new(index, width), value);
    let and = |value| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let add = |lhs, rhs| Expr::unfolded(BinOp::Add, lhs, rhs);
    let word = |addr| Expr::load(addr, 4);
    let put = |addr, value| Stmt::store(addr, value, 4);
    let until = |lhs, rhs, target| Stmt::brif(Cond::Ne, lhs, rhs, target);
    let step = Expr::unfolded(BinOp::Mul, w(0), Expr::number(1_664_525));
    let body = |entry: Vec<Stmt>| {
        let mut entry = entry;
        entry.extend([
            set(28, 64, plus(28, -512)),
            set(4352, 32, r(28)),
            set(4353, 32, plus(28, 512)),
        ]);
        vec![
            block(0, entry),
            block(
                0x10,
                vec![
                    set(
                        4356,
                        32,
                        Expr::unfolded(BinOp::Shr, step.clone(), Expr::number(32)),
                    ),
                    set(4357, 32, step.clone()),
                    put(w(4352), w(0)),
                    put(and(add(w(4352), Expr::number(4))), w(1)),
                    set(0, 64, and(add(w(4357), Expr::number(1_013_904_223)))),
                    set(4352, 32, add(w(4352), Expr::number(8))),
                    set(
                        1,
                        64,
                        and(add(
                            and(add(
                                w(4356),
                                Expr::unfolded(BinOp::Mul, w(1), Expr::number(1_664_525)),
                            )),
                            Expr::choice(Cond::Cc, w(0), w(4357), Expr::number(1), Expr::number(0)),
                        )),
                    ),
                    until(w(4352), w(4353), 0x10),
                ],
            ),
            block(
                0x20,
                vec![
                    set(4359, 64, Expr::number(0)),
                    set(4360, 64, Expr::number(0)),
                    set(4361, 32, r(28)),
                ],
            ),
            block(
                0x30,
                vec![
                    set(4362, 64, word(w(4361))),
                    set(4363, 64, word(and(add(w(4361), Expr::number(4))))),
                    set(4361, 32, add(w(4361), Expr::number(8))),
                    set(4360, 64, and(Expr::unfolded(BinOp::Xor, w(4360), w(4363)))),
                    set(4359, 64, and(Expr::unfolded(BinOp::Xor, w(4359), w(4362)))),
                    until(w(4361), w(4353), 0x30),
                ],
            ),
            block(
                0x40,
                vec![
                    set(28, 64, plus(28, 512)),
                    ret(Expr::unfolded(
                        BinOp::Or,
                        w(4359),
                        Expr::unfolded(BinOp::Shl, w(4360), Expr::number(32)),
                    )),
                ],
            ),
        ]
    };
    let split = |high: Expr| {
        let after = body(vec![
            assign(
                0,
                Expr::unfolded(BinOp::And, r(4192), Expr::number(0xffff_ffff)),
            ),
            assign(1, high),
        ]);
        let before = body(Vec::new());
        let frame_addresses =
            [&before, &after].map(|blocks| frame::partly_followed(blocks, 28, true, &[]));
        let entries = vec![Some(0), Some(-512), Some(-512), Some(-512), Some(-512)];
        check(
            &Application {
                narrow_stack: Some(28),
                stack_entries: (28, [entries.clone(), entries]),
                frame_addresses,
                convention: vlk_types::types::Convention::Ilp32,
                entry_alignment: Some((
                    28,
                    vlk_types::types::EntryAlignment {
                        residue: 0,
                        modulus: 16,
                    },
                )),
                narrow_registers: (0..31)
                    .filter(|register| ![15, 28].contains(register))
                    .collect(),
                entry_pairs: [(4192, (0, 1))].into(),
                ..application(before, after)
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(
        split(Expr::unfolded(BinOp::Shr, r(4192), Expr::number(32))),
        Verdict::Proved
    );
    assert!(not_proved(&split(Expr::unfolded(
        BinOp::And,
        r(4192),
        Expr::number(0xffff_ffff)
    ))));
}

/// A loop that walks a pointer to an end made from a count, rewritten to
/// count its passes: the pointer is the start plus the step times the
/// counter on the other side, and the counter stays below its bound.
#[test]
fn a_pointer_walk_rewritten_to_a_count_is_proved_through_its_step_relation() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let mask = 0x0fff_ffff_ffff_ffff;
    let sum = |load: Expr| assign(12, Expr::unfolded(BinOp::Add, r(12), load));
    let load = |addr: Expr| Expr::load(addr, 8);
    let exit = |lhs: Expr, rhs: Expr| Stmt::brif(Cond::Ne, lhs, rhs, 1);
    let start = vec![
        assign(12, Expr::number(0)),
        assign(10, plus(0, 8)),
        assign(
            11,
            Expr::unfolded(
                BinOp::Add,
                Expr::unfolded(BinOp::Shl, r(1), Expr::number(4)),
                r(10),
            ),
        ),
    ];
    let before = vec![
        block(0, start.clone()),
        block(
            1,
            vec![
                sum(load(r(10))),
                assign(10, plus(10, 16)),
                exit(r(10), r(11)),
            ],
        ),
        block(2, vec![ret(r(12))]),
    ];
    let counted = |bound: Expr| {
        let mut entry = start.clone();
        entry.push(assign(13, Expr::number(0)));
        let at = Expr::unfolded(
            BinOp::Add,
            r(10),
            Expr::unfolded(BinOp::Shl, r(13), Expr::number(4)),
        );
        vec![
            block(0, entry),
            block(
                1,
                vec![sum(load(at)), assign(13, plus(13, 1)), exit(r(13), bound)],
            ),
            block(2, vec![ret(r(12))]),
        ]
    };
    let bound = Expr::unfolded(
        BinOp::Add,
        Expr::unfolded(
            BinOp::And,
            Expr::unfolded(BinOp::Sub, r(1), Expr::number(1)),
            Expr::number(mask),
        ),
        Expr::number(1),
    );
    assert_eq!(verdict(before.clone(), counted(bound)), Verdict::Proved);
    // Without the mask the count runs past where the pointer wraps.
    assert!(not_proved(&verdict(before, counted(r(1)))));
}

fn extended_entry(
    before: &[Block],
    after: &[Block],
    entry_extensions: BTreeMap<RegisterIndex, vlk_types::types::Extension>,
) -> Verdict {
    check(
        &Application {
            convention: Convention::Lp64,
            entry_extensions,
            ..application(before.to_vec(), after.to_vec())
        },
        50_000_000,
        1_000_000_000,
    )
}

const WORD: vlk_types::types::Extension = vlk_types::types::Extension {
    bits: 32,
    width: 64,
    signed: true,
};

fn sign_extended_word(index: RegisterIndex) -> Expr {
    Expr::SignExtend {
        value: Box::new(Expr::reg(index, 32)),
        width: 4,
    }
}

/// The ABI has the caller extend a declared narrow integer, so a function
/// enters with that register equal to its extended low bits: reading it so
/// is proved under the fact, and only under it.
#[test]
fn an_argument_the_abi_extends_enters_extended() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let before = vec![block(0, vec![ret(r(1))])];
    let after = vec![block(0, vec![ret(sign_extended_word(1))])];
    assert_eq!(
        extended_entry(&before, &after, [(1, WORD)].into()),
        Verdict::Proved
    );
    assert!(not_proved(&extended_entry(
        &before,
        &after,
        BTreeMap::new()
    )));
    // An unsigned byte is zero-extended: its low byte alone is no sign.
    let byte = vlk_types::types::Extension {
        bits: 8,
        width: 64,
        signed: false,
    };
    let zero = vec![block(0, vec![assign(1, Expr::reg(1, 8)), ret(r(1))])];
    assert_eq!(
        extended_entry(&before, &zero, [(1, byte)].into()),
        Verdict::Proved
    );
    let sign = vec![block(
        0,
        vec![
            assign(
                1,
                Expr::SignExtend {
                    value: Box::new(Expr::reg(1, 8)),
                    width: 1,
                },
            ),
            ret(r(1)),
        ],
    )];
    assert!(not_proved(&extended_entry(
        &before,
        &sign,
        [(1, byte)].into()
    )));
    // The fact is the argument's, not that of another register.
    assert!(not_proved(&extended_entry(
        &before,
        &after,
        [(2, WORD)].into()
    )));
}

/// An extension to 32 bits fixes the low word alone: the word of a
/// halfword argument reads as its sign extension, the whole register does
/// not.
#[test]
fn an_extension_to_a_word_leaves_the_bits_above_it_open() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let half = vlk_types::types::Extension {
        bits: 16,
        width: 32,
        signed: true,
    };
    let extended = || {
        Expr::bin(
            vlk_ir::ir::BinOp::And,
            Expr::SignExtend {
                value: Box::new(Expr::reg(1, 16)),
                width: 2,
            },
            Expr::number(0xffff_ffff),
        )
    };
    let word = vec![block(0, vec![ret(Expr::reg(1, 32))])];
    let read = vec![block(0, vec![ret(extended())])];
    assert_eq!(
        extended_entry(&word, &read, [(1, half)].into()),
        Verdict::Proved
    );
    let whole = vec![block(0, vec![ret(r(1))])];
    assert!(not_proved(&extended_entry(
        &whole,
        &read,
        [(1, half)].into()
    )));
}

/// A callee declared to return a narrow integer extends it, so the result
/// a call leaves equals its extended low bits, for that callee alone.
#[test]
fn a_result_the_abi_extends_leaves_the_call_extended() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let call = Stmt::from(Call {
        outputs: vec![vlk_ir::ir::CallOutput {
            register: 0,
            dest: RegRef::new(0, 64),
        }],
        ..Call::to(0x2000, Convention::Lp64).with_args(Vec::new())
    });
    let before = vec![block(0, vec![call.clone(), ret(r(0))])];
    let after = vec![block(0, vec![call, ret(sign_extended_word(0))])];
    let checked = |callees: BTreeMap<u64, vlk_types::types::Extension>| {
        check(
            &Application {
                convention: Convention::Lp64,
                result_extensions: vlk_ir::ir::ResultExtensions {
                    callees,
                    sites: BTreeMap::new(),
                },
                ..application(before.clone(), after.clone())
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked([(0x2000, WORD)].into()), Verdict::Proved);
    assert!(not_proved(&checked(BTreeMap::new())));
    assert!(not_proved(&checked([(0x3000, WORD)].into())));
}

/// A call through a pointer declared to return a narrow integer leaves its
/// result extended, known by the call's address.
#[test]
fn a_call_through_a_declared_pointer_leaves_its_result_extended() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let call = Stmt {
        at: Some(0x40),
        kind: StmtKind::Call(Box::new(Call {
            through: Some(r(5)),
            args: Some(Vec::new()),
            outputs: vec![vlk_ir::ir::CallOutput {
                register: 0,
                dest: RegRef::new(0, 64),
            }],
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::Lp64)
        })),
    };
    let before = vec![block(0, vec![call.clone(), ret(r(0))])];
    let after = vec![block(0, vec![call, ret(sign_extended_word(0))])];
    let checked = |sites: BTreeMap<u64, vlk_types::types::Extension>| {
        check(
            &Application {
                convention: Convention::Lp64,
                result_extensions: vlk_ir::ir::ResultExtensions {
                    callees: BTreeMap::new(),
                    sites,
                },
                ..application(before.clone(), after.clone())
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked([(0x40, WORD)].into()), Verdict::Proved);
    assert!(not_proved(&checked([(0x44, WORD)].into())));
}

/// The bound a loop of 16-byte steps counted up to an `int` argument has:
/// the steps that fit, `((n - 1) & (2^60 - 1)) + 1`, is `n` itself once the
/// loop is entered only for a positive `n` and the argument is
/// sign-extended, as it is below 2^31; without the fact the whole register
/// may be as large as 2^63 - 1, and the steps wrap.
#[test]
fn a_count_from_an_extended_argument_bounds_the_loop_without_a_mask() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let guard = Stmt::brif(Cond::Ge, Expr::number(0), r(1), 2);
    let fitting = Expr::unfolded(
        BinOp::Add,
        Expr::unfolded(
            BinOp::And,
            Expr::unfolded(BinOp::Sub, r(1), Expr::number(1)),
            Expr::number(0x0fff_ffff_ffff_ffff),
        ),
        Expr::number(1),
    );
    let function = |bound: Expr| {
        vec![
            block(0, vec![guard.clone()]),
            block(1, vec![ret(bound)]),
            block(2, vec![ret(Expr::number(0))]),
        ]
    };
    let (before, after) = (function(fitting), function(r(1)));
    assert_eq!(
        extended_entry(&before, &after, [(1, WORD)].into()),
        Verdict::Proved
    );
    assert!(not_proved(&extended_entry(
        &before,
        &after,
        BTreeMap::new()
    )));
}

/// The loop of a pointer walk whose count is an `int` argument, entered
/// only when the count is positive, rewritten to a counter bounded by the
/// count: the argument stays extended through the loop, so the counter stays
/// below 2^31 and the pointer never wraps; without the fact the whole
/// register may be as large as 2^63 - 1, past where the pointer wraps.
#[test]
fn a_loop_counted_to_an_extended_argument_walks_as_its_pointer_does() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let sum = |load: Expr| assign(12, Expr::unfolded(BinOp::Add, r(12), load));
    let load = |addr: Expr| Expr::load(addr, 8);
    let exit = |lhs: Expr, rhs: Expr| Stmt::brif(Cond::Ne, lhs, rhs, 2);
    let guard = Stmt::brif(Cond::Ge, Expr::number(0), r(1), 3);
    let start = vec![
        assign(12, Expr::number(0)),
        assign(10, plus(0, 8)),
        assign(
            11,
            Expr::unfolded(
                BinOp::Add,
                Expr::unfolded(BinOp::Shl, r(1), Expr::number(4)),
                r(10),
            ),
        ),
    ];
    let before = vec![
        block(0, vec![guard.clone()]),
        block(1, start.clone()),
        block(
            2,
            vec![
                sum(load(r(10))),
                assign(10, plus(10, 16)),
                exit(r(10), r(11)),
            ],
        ),
        block(3, vec![ret(r(12))]),
    ];
    let mut entry = start;
    entry.push(assign(13, Expr::number(0)));
    let at = Expr::unfolded(
        BinOp::Add,
        r(10),
        Expr::unfolded(BinOp::Shl, r(13), Expr::number(4)),
    );
    let after = vec![
        block(0, vec![guard]),
        block(1, entry),
        block(
            2,
            vec![sum(load(at)), assign(13, plus(13, 1)), exit(r(13), r(1))],
        ),
        block(3, vec![ret(r(12))]),
    ];
    assert_eq!(
        extended_entry(&before, &after, [(1, WORD)].into()),
        Verdict::Proved
    );
    assert!(not_proved(&extended_entry(
        &before,
        &after,
        BTreeMap::new()
    )));
}

/// A call of the `SysV` convention leaving its result, in rax, in `dest`.
fn call_into(dest: RegisterIndex, args: Option<Vec<Expr>>) -> Stmt {
    let mut call = call_of(Convention::SysV, args);
    if let Some(Call { outputs, .. }) = call.call_mut() {
        outputs.push(vlk_ir::ir::CallOutput {
            register: 0,
            dest: RegRef::new(dest, 64),
        });
    }
    call
}

#[test]
fn a_call_may_leave_its_result_in_another_register_on_each_side() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let before = vec![block(0, vec![call_into(0, Some(Vec::new())), ret(r(0))])];
    let renamed = vec![block(
        0,
        vec![call_into(variable, Some(Vec::new())), ret(r(variable))],
    )];
    assert_eq!(verdict(before.clone(), renamed), Verdict::Proved);
    // The register the result came in keeps what it held on the rewritten side.
    let stale = vec![block(
        0,
        vec![call_into(variable, Some(Vec::new())), ret(r(0))],
    )];
    assert!(not_proved(&verdict(before, stale)));
}

#[test]
fn arguments_one_side_names_are_compared_with_the_registers_the_other_reads() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let before = vec![block(
        0,
        vec![assign(7, r(3)), call_into(0, None), ret(r(0))],
    )];
    let named = vec![block(
        0,
        vec![assign(7, r(3)), call_into(0, Some(vec![r(3)])), ret(r(0))],
    )];
    assert_eq!(verdict(before.clone(), named), Verdict::Proved);
    let other = vec![block(
        0,
        vec![assign(7, r(3)), call_into(0, Some(vec![r(5)])), ret(r(0))],
    )];
    assert!(not_proved(&verdict(before.clone(), other)));
    // The registers past the named arguments are still compared.
    let dropped = vec![block(
        0,
        vec![
            assign(7, r(3)),
            assign(6, Expr::number(0)),
            call_into(0, Some(vec![r(3)])),
            ret(r(0)),
        ],
    )];
    assert!(not_proved(&verdict(before, dropped)));
}

#[test]
fn a_register_masked_wider_than_what_it_holds_keeps_within_what_it_holds() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A byte loaded and masked to 32 bits before a loop, in which it is
    // masked to 32 bits again on one path and zero on the other: where the
    // paths join, the rewrite drops a byte mask of it in a 64-bit sum
    // compared with a 64-bit value. The sum may wrap, so the two agree only
    // knowing the register holds a byte at the loop's head, which the 32-bit
    // masks alone do not say.
    let dropped = |loaded: u8| {
        let load = |addr: u64, width: u8| Expr::load(Expr::number(addr), width);
        let word = |value: Expr| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
        let blocks = |operand: Expr| {
            vec![
                block(0, vec![assign(1, word(load(0x4000, loaded)))]),
                block(
                    5,
                    vec![Stmt::brif(Cond::Eq, load(0x5000, 8), Expr::number(0), 20)],
                ),
                block(10, vec![assign(2, word(r(1))), br(30)]),
                block(20, vec![assign(2, Expr::number(0)), br(30)]),
                block(
                    30,
                    vec![
                        Stmt::brif(Cond::Ls, r(5), Expr::unfolded(BinOp::Add, operand, r(6)), 5),
                        ret(Expr::number(0)),
                    ],
                ),
            ]
        };
        let application = application(
            blocks(Expr::unfolded(BinOp::And, r(2), Expr::number(0xff))),
            blocks(r(2)),
        );
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(dropped(1), Verdict::Proved);
    assert!(not_proved(&dropped(2)));
}

/// A loop that runs while memory at 0x4000 holds a nonzero value, `body` its
/// pass and `exit` its end, after `entry`.
fn masked_loop(entry: Vec<Stmt>, body: Vec<Stmt>, exit: Vec<Stmt>) -> Vec<Block> {
    vec![
        block(0, [entry, vec![br(1)]].concat()),
        block(
            1,
            vec![Stmt::brif(
                Cond::Eq,
                load_of(Expr::number(0x4000), 8),
                Expr::number(0),
                3,
            )],
        ),
        block(2, [body, vec![br(1)]].concat()),
        block(3, exit),
    ]
}

#[test]
fn a_counter_a_dropped_mask_read_keeps_within_the_bits_its_writes_set() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A 32-bit counter whose final value, copied under a 32-bit mask, or one on
    // another path, is compared after a join; the rewrite drops the copy, as the
    // counter already fits, and keeps the counter in the copy's place.
    let low = |value: Expr| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let until = |address: u64, target: u64| {
        Stmt::brif(
            Cond::Eq,
            load_of(Expr::number(address), 8),
            Expr::number(0),
            target,
        )
    };
    let function = |copy: RegisterIndex, ending: Vec<Stmt>| {
        vec![
            block(0, vec![assign(1, Expr::number(0)), until(0x5000, 4)]),
            block(1, vec![until(0x4000, 3)]),
            block(
                2,
                vec![
                    assign(
                        1,
                        low(Expr::unfolded(BinOp::Add, low(r(1)), Expr::number(1))),
                    ),
                    br(1),
                ],
            ),
            block(3, [ending, vec![br(5)]].concat()),
            block(4, vec![assign(copy, Expr::number(1)), br(5)]),
            block(
                5,
                vec![Stmt::brif(Cond::Cc, r(2), r(copy), 6), ret(Expr::number(0))],
            ),
            block(6, vec![ret(Expr::number(1))]),
        ]
    };
    let before = function(3, vec![assign(3, low(r(1)))]);
    let after = function(1, Vec::new());
    assert_eq!(verdict(before, after), Verdict::Proved);
}

#[test]
fn a_register_keeps_its_narrow_range_on_the_side_that_holds_only_narrow_values() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A byte summed through a copy under a byte mask; the rewrite drops the copy and
    // reuses the byte's register for a 16-bit value after the loop.
    let low = |value: Expr| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let byte = assign(5, low(load_of(Expr::number(0x5000), 1)));
    let wide = |index: RegisterIndex| assign(index, low(load_of(Expr::number(0x6000), 2)));
    let before = masked_loop(
        vec![byte.clone()],
        vec![
            assign(6, Expr::unfolded(BinOp::And, r(5), Expr::number(0xff))),
            assign(7, Expr::unfolded(BinOp::Add, r(7), r(6))),
            byte.clone(),
        ],
        vec![wide(8), ret(Expr::unfolded(BinOp::Add, r(7), r(8)))],
    );
    let after = masked_loop(
        vec![byte.clone()],
        vec![assign(7, Expr::unfolded(BinOp::Add, r(7), r(5))), byte],
        vec![wide(5), ret(Expr::unfolded(BinOp::Add, r(7), r(5)))],
    );
    assert_eq!(verdict(before, after), Verdict::Proved);
}

#[test]
fn an_argument_register_the_declaration_does_not_take_enters_holding_nothing() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A byte set into the low bits of rdx, which the function then returns whole;
    // the rewrite reads the rest of rdx as undefined.
    let set_low = |rest: Expr| {
        assign(
            2,
            Expr::unfolded(
                BinOp::Or,
                Expr::unfolded(BinOp::And, rest, Expr::number(!0xff)),
                Expr::number(1),
            ),
        )
    };
    let undefined = Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    let verdict = |unset: BTreeSet<RegisterIndex>| {
        let mut application = application(
            vec![block(0, vec![set_low(r(2)), ret(r(2))])],
            vec![block(0, vec![set_low(undefined.clone()), ret(r(2))])],
        );
        application.unset_on_entry = unset;
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(verdict([2].into()), Verdict::Proved);
    // A register the declaration takes holds the caller's argument.
    assert!(not_proved(&verdict(BTreeSet::new())));
}

#[test]
fn a_pointer_loop_counted_by_its_trip_count_leaves_where_it_did() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // for (p = base; p != base + n * 16; p += 16) read *p, for n > 0; the rewrite
    // counts i from 0 up to the trip count ((n - 1) & (2^60 - 1)) + 1 instead.
    let (base, n, p, end, i) = (4354, 4356, 4359, 4358, 4365);
    let element = |at: Expr| assign(4360, load_of(at, 8));
    // Each pass of an outer loop reads another array's base and length.
    let function = |head: Vec<Stmt>, body: Vec<Stmt>| {
        vec![
            block(
                0,
                vec![
                    assign(base, load_of(plus(1, 8), 8)),
                    assign(n, load_of(plus(1, 16), 8)),
                    Stmt::brif(Cond::Eq, r(n), Expr::number(0), 3),
                ],
            ),
            block(1, head),
            block(2, body),
            block(
                3,
                vec![
                    assign(1, load_of(r(1), 8)),
                    Stmt::brif(Cond::Ne, r(1), Expr::number(0), 0),
                ],
            ),
            block(4, vec![ret(r(4360))]),
        ]
    };
    let entry = vec![
        assign(
            end,
            Expr::unfolded(
                BinOp::Add,
                Expr::unfolded(BinOp::Shl, r(n), Expr::number(4)),
                r(base),
            ),
        ),
        assign(p, r(base)),
    ];
    let before = function(
        entry.clone(),
        vec![
            element(r(p)),
            assign(p, plus(p, 16)),
            Stmt::brif(Cond::Ne, r(p), r(end), 2),
        ],
    );
    let count = Expr::unfolded(
        BinOp::Add,
        Expr::unfolded(
            BinOp::And,
            Expr::unfolded(BinOp::Sub, r(n), Expr::number(1)),
            Expr::number((1 << 60) - 1),
        ),
        Expr::number(1),
    );
    let after = function(
        [entry, vec![assign(i, Expr::number(0))]].concat(),
        vec![
            element(Expr::unfolded(
                BinOp::Add,
                r(base),
                Expr::unfolded(BinOp::Shl, r(i), Expr::number(4)),
            )),
            assign(i, plus(i, 1)),
            Stmt::brif(Cond::Ne, r(i), count, 2),
        ],
    );
    let application = application(before, after);
    assert_eq!(
        check(&application, 50_000_000, 1_000_000_000),
        Verdict::Proved
    );
}

#[test]
fn an_unmodeled_operation_in_a_store_or_branch_is_one_function_on_both_sides() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let crc = |value: Expr| {
        Expr::apply(
            vlk_ir::ir::Operation::Crc32 {
                castagnoli: true,
                bits: 32,
            },
            vec![r(1), value],
        )
    };
    let branch = |value: Expr| Stmt::brif(Cond::Eq, crc(value), Expr::number(0), 2);
    let function = |copy: Expr, value: Expr| {
        vec![
            block(
                0,
                vec![
                    assign(3, copy),
                    store(r(5), crc(value.clone())),
                    branch(value),
                ],
            ),
            block(1, vec![ret(Expr::number(0))]),
            block(2, vec![ret(Expr::number(1))]),
        ]
    };
    let before = function(r(2), r(2));
    let copied = function(r(2), r(3));
    assert_eq!(verdict(before.clone(), copied), Verdict::Proved);
    // Applied to another value, it may give another result.
    let other = function(r(2), r(4));
    assert!(not_proved(&verdict(before, other)));
}

#[test]
fn a_landing_pad_may_find_any_value_where_the_unwinder_restores_none() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A register set before a call that throws is handed to another in the landing pad.
    let checked = |set: RegisterIndex, before: Expr, after: Expr| {
        let function = |handed: Expr| {
            let mut call = call();
            call.at = Some(0x10);
            let handing = call_of(Convention::SysV, Some(vec![handed]));
            vec![
                block(
                    0,
                    vec![assign(set, Expr::number(5)), call, ret(Expr::number(0))],
                ),
                block(0x40, vec![handing, ret(Expr::number(0))]),
            ]
        };
        let mut application = application(function(before), function(after));
        application.landing_pads = vec![(0x40, vec![(0, 0x20)])];
        check(&application, 50_000_000, 1_000_000_000)
    };
    // rsi (6) is lost, so that the original may hand on what the rewrite does.
    assert_eq!(checked(6, r(6), Expr::number(5)), Verdict::Proved);
    assert!(not_proved(&checked(6, Expr::number(5), r(6))));
    // rbx (3) is restored.
    assert_eq!(checked(3, r(3), Expr::number(5)), Verdict::Proved);
    assert!(not_proved(&checked(3, r(3), Expr::number(6))));
}

#[test]
fn a_call_that_throws_goes_on_in_its_landing_pad() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let throwing = |saved: RegisterIndex, value: u64, pad: Expr| {
        let mut call = call();
        if let Stmt {
            at,
            kind: StmtKind::Call(_),
        } = &mut call
        {
            *at = Some(0x10);
        }
        vec![
            block(
                0,
                vec![
                    assign(saved, Expr::number(value)),
                    call,
                    ret(Expr::number(0)),
                ],
            ),
            block(0x40, vec![ret(pad)]),
        ]
    };
    let unwinding = |before, after| {
        let mut application = application(before, after);
        application.landing_pads = vec![(0x40, vec![(0, 0x20)])];
        check(&application, 50_000_000, 1_000_000_000)
    };
    // A register the callee preserves holds in the landing pad what it held at the call.
    let before = throwing(3, 5, r(3));
    assert_eq!(
        unwinding(before.clone(), throwing(12, 5, r(12))),
        Verdict::Proved
    );
    assert!(not_proved(&unwinding(before, throwing(3, 6, r(3)))));
    // The exception is the one the unwinder hands both sides.
    let exception = r(vlk_ir::ir::EXCEPTION);
    assert_eq!(
        unwinding(throwing(3, 5, exception.clone()), throwing(3, 5, exception)),
        Verdict::Proved
    );
    // A register the call changes holds nothing to rely on in the pad, unless the
    // pad sets it before it goes on where the call does.
    let joining = |set: bool, read: Expr| {
        let mut call = call();
        if let Stmt {
            at,
            kind: StmtKind::Call(_),
        } = &mut call
        {
            *at = Some(0x10);
        }
        let setting = set.then(|| assign(2, Expr::number(7)));
        vec![
            block(0, vec![call, br(0x60)]),
            block(0x40, setting.into_iter().chain([br(0x60)]).collect()),
            block(
                0x60,
                vec![
                    assign(1, read),
                    store(Expr::number(0x4000), r(1)),
                    ret(r(1)),
                ],
            ),
        ]
    };
    let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    let joined = |set| unwinding(joining(set, r(2)), joining(set, undefined()));
    assert_eq!(joined(false), Verdict::Proved);
    assert!(not_proved(&joined(true)));
    // A pad outside the blocks leaves the application unchecked.
    let mut outside = application(throwing(3, 5, r(3)), throwing(3, 5, r(3)));
    outside.landing_pads = vec![(0x80, vec![(0, 0x20)])];
    assert!(matches!(
        check(&outside, 50_000_000, 1_000_000_000),
        Verdict::Unchecked(_)
    ));
}

#[test]
fn a_landing_pad_finds_no_value_in_a_register_callees_may_change() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The callee never returns, so its summary has no register changed; xmm0 (18), which
    // the pad's call may read, is what the unwinder leaves there all the same.
    let throwing = |written: RegisterIndex, pad: Expr| {
        let mut call = call();
        call.at = Some(0x10);
        let StmtKind::Call(callee) = &mut call.kind else {
            panic!("a call");
        };
        callee.clobbers = Some(vlk_types::types::Registers::from_low(0));
        callee.floats_named = true;
        vec![
            block(
                0,
                vec![
                    assign(written, r(1)),
                    store(r(5), r(written)),
                    call,
                    Stmt::trap(),
                ],
            ),
            block(0x40, vec![ret(pad)]),
        ]
    };
    let unwinding = |before, after| {
        let mut application = application(before, after);
        application.landing_pads = vec![(0x40, vec![(0, 0x20)])];
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(
        unwinding(throwing(18, r(18)), throwing(12, r(18))),
        Verdict::Proved
    );
    // rbx (3) is restored.
    assert!(not_proved(&unwinding(
        throwing(3, r(3)),
        throwing(12, r(3))
    )));
}

#[test]
fn a_landing_pad_finds_the_exception_where_an_argument_was_passed() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // rax holds 8 at the call, which never returns, so its summary has no register changed.
    let throwing = |pad: Vec<Stmt>| {
        let mut call = call();
        call.at = Some(0x10);
        let StmtKind::Call(callee) = &mut call.kind else {
            panic!("a call");
        };
        callee.clobbers = Some(vlk_types::types::Registers::from_low(0));
        vec![
            block(0, vec![assign(0, Expr::number(8)), call, Stmt::trap()]),
            block(0x40, pad),
        ]
    };
    let unwinding = |before, after| {
        let mut application = application(throwing(before), throwing(after));
        application.landing_pads = vec![(0x40, vec![(0, 0x20)])];
        check(&application, 50_000_000, 1_000_000_000)
    };
    let exception = || r(vlk_ir::ir::EXCEPTION);
    let received = || vec![assign(0, exception()), ret(r(0))];
    assert_eq!(
        unwinding(received(), vec![ret(exception())]),
        Verdict::Proved
    );
    let argument = || vec![ret(Expr::number(8))];
    let refuted = unwinding(received(), argument());
    assert!(not_proved(&refuted), "{refuted:?}");
    let kept = unwinding(vec![ret(r(0))], argument());
    assert!(not_proved(&kept), "{kept:?}");
}

#[test]
fn a_landing_pad_starts_with_the_arguments_pushed_for_the_call_taken_off() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The original moves the stack pointer: sub rsp, 0x20; push; push; call f;
    // add rsp, 0x10; ret, its pad reading the frame through the stack pointer.
    // The rewrite keeps the stack pointer still and reads the same slot by its
    // distance from the entry.
    let moves = |by: i64| assign(4, Expr::unfolded(BinOp::Add, r(4), Expr::number(by as u64)));
    let invoke = |pushed: u64| {
        let mut call = call();
        call.at = Some(0x10);
        if let Some(call) = call.call_mut() {
            call.pushed_args = pushed;
        }
        call
    };
    let before = |pushed: u64| {
        vec![
            block(
                0,
                vec![
                    moves(-0x20),
                    store(r(4), r(1)),
                    moves(-8),
                    store(r(4), r(2)),
                    moves(-8),
                    store(r(4), r(3)),
                    invoke(pushed),
                    moves(0x10),
                    moves(0x20),
                    ret(Expr::number(0)),
                ],
            ),
            block(0x40, vec![ret(load_of(r(4), 8))]),
        ]
    };
    let after = vec![
        block(
            0,
            vec![
                store(plus(4, -0x20), r(1)),
                store(plus(4, -0x28), r(2)),
                store(plus(4, -0x30), r(3)),
                {
                    let mut settled = invoke(0);
                    if let Some(Call { stack_depth, .. }) = settled.call_mut() {
                        *stack_depth = 0x30;
                    }
                    settled
                },
                ret(Expr::number(0)),
            ],
        ),
        block(0x40, vec![ret(load_of(plus(4, -0x20), 8))]),
    ];
    let unwinding = |pushed| {
        let pads = vec![(0x40, vec![(0, 0x20)])];
        let entries = |blocks: &[Block]| {
            stack_offsets(blocks, 4, &pads)
                .map(|offsets| {
                    offsets
                        .iter()
                        .map(|block| block.first().copied().flatten())
                        .collect()
                })
                .unwrap_or_default()
        };
        let mut application = application(before(pushed), after.clone());
        application.stack_entries = (4, [entries(&application.before), entries(&after)]);
        application.landing_pads = pads.clone();
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(unwinding(0x10), Verdict::Proved);
    // Without arguments pushed, the pad would read where the second push stored.
    assert!(not_proved(&unwinding(0)));
}

#[test]
fn stores_one_side_adds_or_removes_in_its_private_frame_are_its_own() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let checked = |before: Vec<Block>, after: Vec<Block>| {
        let frames = Frames {
            before: stack_offsets(&before, 4, &[]).expect("the original's stack pointer"),
            after: stack_offsets(&after, 4, &[]).expect("the rewritten stack pointer"),
        };
        check(
            &Application {
                private_frame: private_frame(&before, &[], 4),
                frames: Some(frames),
                ..followed(before, after)
            },
            50_000_000,
            1_000_000_000,
        )
    };
    let entered = || assign(4, plus(4, -32));
    // A slot written in one block and read back in the next, across a call, kept in a
    // register instead.
    let spilled = vec![
        block(0, vec![entered(), store(plus(4, 8), r(3)), call(), br(1)]),
        block(1, vec![ret(load_of(plus(4, 8), 8))]),
    ];
    let promoted = vec![
        block(0, vec![entered(), call(), br(1)]),
        block(1, vec![ret(r(3))]),
    ];
    assert_eq!(checked(spilled.clone(), promoted), Verdict::Proved);
    // A slot read back after its store went reads what the frame held on entry.
    let unstored = vec![
        block(0, vec![entered(), call(), br(1)]),
        block(1, vec![ret(load_of(plus(4, 8), 8))]),
    ];
    let verdict = checked(spilled, unstored);
    assert!(not_proved(&verdict), "{verdict:?}");
    // A callee writes the bytes below its stack pointer.
    let below = vec![block(
        0,
        vec![
            entered(),
            store(plus(4, -8), r(3)),
            call(),
            ret(load_of(plus(4, -8), 8)),
        ],
    )];
    let kept = vec![block(0, vec![entered(), call(), ret(r(3))])];
    assert!(not_proved(&checked(below, kept)));
    // A frame that escapes is one memory for both sides, which code that runs later reads.
    let leaked = |stored: bool, after: &[Stmt]| {
        let mut stmts = vec![entered(), store(r(2), r(4))];
        if stored {
            stmts.push(store(plus(4, 8), r(1)));
        }
        stmts.extend_from_slice(after);
        stmts.push(ret(r(3)));
        vec![block(0, stmts)]
    };
    let removed = |after: &[Stmt]| checked(leaked(true, after), leaked(false, after));
    assert_eq!(removed(&[call()]), Verdict::Unchecked(REACHED));
    assert_eq!(removed(&[]), Verdict::Proved);
}

#[test]
fn vector_data_loaded_before_a_branch_is_no_float_argument_of_a_call_past_it() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Sixteen bytes loaded into xmm0 and stored elsewhere, then a call that names no
    // floating-point argument past a branch; splitting variables renames xmm0.
    let checked = |high: i64, low: RegisterIndex, high_register: RegisterIndex| {
        let side = |low_register: RegisterIndex, high_half: RegisterIndex| {
            vec![
                block(
                    0,
                    vec![
                        assign(low_register, load_of(plus(5, -48), 8)),
                        assign(high_half, load_of(plus(5, high), 8)),
                        store(Expr::number(0x9000), r(low_register)),
                        store(Expr::number(0x9008), r(high_half)),
                        Stmt::brif(Cond::Eq, r(1), Expr::number(0), 0x20),
                    ],
                ),
                block(0x10, vec![ret(r(0))]),
                block(
                    0x20,
                    vec![call_of(Convention::SysV, Some(Vec::new())), ret(r(0))],
                ),
            ]
        };
        let before = side(18, 19);
        let after = side(low, high_register);
        check(
            &Application {
                scratch_reads: scratch_reads(&before, &[], vlk_base::target::Isa::X86_64),
                ..application(before, after)
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked(-40, 4352, 4353), Verdict::Proved);
    // Halves from bytes that do not adjoin may be a scalar the callee reads.
    assert!(not_proved(&checked(-32, 4352, 4353)));
}

#[test]
fn a_result_address_register_the_call_names_or_goes_through_is_no_unnamed_read() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // x8 renamed to x9, as splitting variables does, where the call goes through it or
    // names it as the result address it passes last.
    let calling = |register: RegisterIndex, through: bool| {
        let mut call = call_of(
            Convention::Aapcs64,
            Some(if through {
                vec![r(0)]
            } else {
                vec![r(0), r(register)]
            }),
        );
        if let Some(Call {
            through: by,
            target,
            ..
        }) = call.call_mut()
            && through
        {
            *by = Some(r(register));
            *target = None;
        }
        call
    };
    let checked = |value: Expr, through: bool| {
        let before = vec![block(
            0,
            vec![assign(8, value.clone()), calling(8, through), ret(r(0))],
        )];
        let after = vec![block(
            0,
            vec![assign(9, value), calling(9, through), ret(r(0))],
        )];
        check(
            &Application {
                scratch_reads: scratch_reads(&before, &[], vlk_base::target::Isa::AArch64),
                ..application(before, after)
            },
            50_000_000,
            1_000_000_000,
        )
    };
    assert_eq!(checked(Expr::number(0x3000), true), Verdict::Proved);
    assert_eq!(checked(plus(4, 8), false), Verdict::Proved);
    // A value in x8 the call neither names nor goes through is what the callee reads.
    let before = vec![block(
        0,
        vec![assign(8, Expr::number(5)), calling(0, false), ret(r(0))],
    )];
    let after = vec![block(
        0,
        vec![assign(9, Expr::number(5)), calling(0, false), ret(r(0))],
    )];
    let verdict = check(
        &Application {
            scratch_reads: scratch_reads(&before, &[], vlk_base::target::Isa::AArch64),
            ..application(before, after)
        },
        50_000_000,
        1_000_000_000,
    );
    assert!(not_proved(&verdict), "{verdict:?}");
}

#[test]
fn a_slot_a_callee_of_unknown_arguments_may_read_leaves_the_check_unsure() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let checked = |before: Vec<Block>, after: Vec<Block>| {
        let frames = Frames {
            before: stack_offsets(&before, 4, &[]).expect("the original's stack pointer"),
            after: stack_offsets(&after, 4, &[]).expect("the rewritten stack pointer"),
        };
        check(
            &Application {
                private_frame: private_frame(&before, &[], 4),
                frames: Some(frames),
                convention: Convention::Aapcs64,
                ..followed(before, after)
            },
            50_000_000,
            1_000_000_000,
        )
    };
    let unknown = || {
        let mut call = aapcs_call();
        if let Some(Call { args, .. }) = call.call_mut() {
            *args = None;
        }
        call
    };
    // A register saved at the stack pointer, where the callee would find a stack
    // argument, and restored past the call; the rewritten side saves nothing.
    let saved = vec![block(
        0,
        vec![
            assign(4, plus(4, -16)),
            store(r(4), r(19)),
            unknown(),
            assign(19, load_of(r(4), 8)),
            assign(4, plus(4, 16)),
            ret(r(19)),
        ],
    )];
    let elided = vec![block(
        0,
        vec![
            assign(4, plus(4, -16)),
            unknown(),
            assign(4, plus(4, 16)),
            ret(r(19)),
        ],
    )];
    let verdict = checked(saved.clone(), elided);
    assert!(matches!(verdict, Verdict::Unsure { .. }), "{verdict:?}");
    // A difference elsewhere is still not proved.
    let changed = vec![block(
        0,
        vec![
            assign(4, plus(4, -16)),
            store(r(4), r(19)),
            unknown(),
            assign(19, load_of(r(4), 8)),
            assign(4, plus(4, 16)),
            ret(Expr::number(0)),
        ],
    )];
    assert!(not_proved(&checked(saved, changed)));
}

#[test]
fn a_callee_writes_the_slots_the_original_has_below_its_stack_pointer() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let checked = |before: Vec<Block>, after: Vec<Block>| {
        let frames = Frames {
            before: stack_offsets(&before, 4, &[]).expect("the original's stack pointer"),
            after: stack_offsets(&after, 4, &[]).expect("the rewritten stack pointer"),
        };
        check(
            &Application {
                private_frame: private_frame(&before, &[], 4),
                frames: Some(frames),
                ..followed(before, after)
            },
            50_000_000,
            1_000_000_000,
        )
    };
    let entered = || assign(4, plus(4, -32));
    // The original moves its stack pointer below a slot it reads back across a call, and
    // stores to another it never reads; the rewritten side addresses the slot from the
    // entry stack pointer, moves it no more and drops the dead store.
    let moved = |stored: i64| {
        vec![block(
            0,
            vec![
                entered(),
                store(plus(4, stored), r(3)),
                store(plus(4, 16), r(2)),
                call(),
                ret(load_of(plus(4, 8), 8)),
            ],
        )]
    };
    let settled = |stored: i64| {
        let mut call = call();
        if let Some(Call { stack_depth, .. }) = call.call_mut() {
            *stack_depth = 32;
        }
        vec![block(
            0,
            vec![
                store(plus(4, stored), r(3)),
                call,
                ret(load_of(plus(4, -24), 8)),
            ],
        )]
    };
    assert_eq!(checked(moved(8), settled(-24)), Verdict::Proved);
    // The frame bases place the stack pointer at the call where the stack offsets the
    // memory both sides share takes are not followed, as with exclusive accesses.
    let mut deep = call();
    if let Some(Call { stack_depth, .. }) = deep.call_mut() {
        *stack_depth = 32;
    }
    let promoted = vec![block(0, vec![deep, ret(r(3))])];
    let unfollowed = Application {
        private_frame: private_frame(&moved(8), &[], 4),
        ..followed(moved(8), promoted)
    };
    assert_eq!(
        check(&unfollowed, 50_000_000, 1_000_000_000),
        Verdict::Proved
    );
    // A settled slot other than the one read back.
    assert!(not_proved(&checked(moved(8), settled(-16))));
    // A slot below the original's stack pointer is the callee's, wherever the rewritten
    // side has its own.
    let below = vec![block(
        0,
        vec![
            entered(),
            store(plus(4, -8), r(3)),
            call(),
            ret(load_of(plus(4, -8), 8)),
        ],
    )];
    let kept = vec![block(0, vec![store(plus(4, -40), r(3)), call(), ret(r(3))])];
    assert!(not_proved(&checked(below, kept)));
}

#[test]
fn a_call_leaves_the_frame_until_an_address_of_it_is_handed_out() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let handing = || call_of(Convention::SysV, Some(vec![plus(4, 16)]));
    let checked = |calls: Vec<Stmt>| {
        let function = |returned: Expr| {
            let entry = vec![assign(4, plus(4, -32)), store(plus(4, 8), r(3))];
            let leave = vec![assign(3, returned), handing(), ret(r(3))];
            vec![block(0, [entry, calls.clone(), leave].concat())]
        };
        let (before, after) = (function(load_of(plus(4, 8), 8)), function(r(3)));
        let entries = frame::partly_followed(&before, 4, false, &[]).expect("followed");
        let application = Application {
            private_frame: private_frame(&before, &[], 4),
            private_first: frame::private_first(&before, &entries, 4),
            ..followed(before, after)
        };
        assert_eq!(application.private_frame, None);
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(vec![call()]), Verdict::Proved);
    assert!(not_proved(&checked(vec![handing(), call()])));
    // Memory may hold the address, which the callee finds there.
    let stored = store(r(12), plus(4, 16));
    assert!(not_proved(&checked(vec![stored.clone(), call()])));
    // Other threads write only where they have an address too.
    let acquired = |addr: Expr| {
        Stmt::machine(
            vlk_ir::ir::MachineInstruction::Atomic {
                op: vlk_ir::ir::AtomicOp::Load,
                width: 8,
                ordering: vlk_ir::ir::Ordering::Acquire,
            },
            vec![addr],
            vec![RegRef::new(0, 64)],
        )
    };
    let elsewhere = || acquired(Expr::number(0x5000));
    assert_eq!(checked(vec![elsewhere()]), Verdict::Proved);
    assert!(not_proved(&checked(vec![handing(), elsewhere()])));
    assert!(not_proved(&checked(vec![stored, elsewhere()])));
    // None is handed out by one the function keeps in its frame, until it is read from there.
    let kept = store(plus(4, 0), plus(4, 16));
    assert_eq!(checked(vec![kept.clone(), elsewhere()]), Verdict::Proved);
    let read = acquired(plus(4, 0));
    assert!(not_proved(&checked(vec![kept.clone(), read])));
    let pointed = acquired(load_of(plus(4, 0), 8));
    assert!(not_proved(&checked(vec![kept, pointed])));
}

#[test]
fn a_slot_read_back_past_a_call_or_a_store_is_related_between_blocks() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let checked = |between: Stmt, returned: Expr| {
        let function = |returned: Expr| {
            vec![
                block(
                    0,
                    vec![assign(4, plus(4, -32)), store(plus(4, 8), r(3)), br(1)],
                ),
                block(1, vec![between.clone(), ret(returned)]),
            ]
        };
        let (before, after) = (function(load_of(plus(4, 8), 8)), function(returned));
        let entries = frame::partly_followed(&before, 4, false, &[]).expect("followed");
        let application = Application {
            private_frame: private_frame(&before, &[], 4),
            private_first: frame::private_first(&before, &entries, 4),
            ..followed(before, after)
        };
        let related = candidates(&application).contains(&(load_of(plus(4, 8), 8), r(3)));
        (related, check(&application, 50_000_000, 1_000_000_000))
    };
    for between in [call(), store(r(2), r(7))] {
        assert_eq!(checked(between.clone(), r(3)), (true, Verdict::Proved));
        assert!(not_proved(&checked(between, r(5)).1));
    }
    let (related, verdict) = checked(store(plus(4, 8), r(7)), r(3));
    assert!(!related && not_proved(&verdict));
}

#[test]
fn a_slot_filled_from_another_is_related_to_what_that_one_holds() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let first = || plus(4, 16);
    let second = || plus(4, 8);
    let checked = |returned: Expr| {
        let function = |returned: Expr| {
            vec![
                block(
                    0,
                    vec![assign(4, plus(4, -32)), store(first(), r(3)), call(), br(1)],
                ),
                block(1, vec![store(second(), load_of(first(), 8)), call(), br(2)]),
                block(2, vec![ret(returned)]),
            ]
        };
        let (before, after) = (function(load_of(second(), 8)), function(returned));
        let entries = frame::partly_followed(&before, 4, false, &[]).expect("followed");
        let application = Application {
            private_first: frame::private_first(&before, &entries, 4),
            ..followed(before, after)
        };
        let related = candidates(&application).contains(&(load_of(first(), 8), r(3)));
        (related, check(&application, 50_000_000, 1_000_000_000))
    };
    assert_eq!(checked(r(3)), (true, Verdict::Proved));
    assert!(not_proved(&checked(r(5)).1));
}

#[test]
fn the_private_frame_is_slots_where_every_run_of_accesses_fits_a_register() {
    let separated = |stmts: Vec<Stmt>, after: Vec<Stmt>| {
        let (before, after) = (vec![block(0, stmts)], vec![block(0, after)]);
        slots::separated(&Application {
            private_frame: private_frame(&before, &[], 4),
            ..followed(before, after)
        })
    };
    let entered = || assign(4, plus(4, -32));
    let signed = Expr::Load {
        addr: Box::new(plus(4, 8)),
        width: 4,
        signed: true,
    };
    let narrow = Stmt::store(plus(4, 8), r(3), 4);
    let function = vec![entered(), narrow.clone(), ret(signed)];
    let apart = separated(function.clone(), function).expect("slots");
    let register = apart.separated.as_ref().expect("slots").slots[0].register;
    assert_eq!(
        apart.separated.as_ref().expect("slots").slots,
        [slots::Slot {
            register,
            offset: -24,
            width: 4
        }]
    );
    assert_eq!(
        apart.before[0].stmts[1..],
        [
            Stmt::assign(RegRef::new(register, 32), r(3)),
            ret(Expr::SignExtend {
                value: Box::new(Expr::reg(register, 32)),
                width: 4
            })
        ]
    );
    // Accesses that share bytes are of one slot.
    let overlapping = vec![entered(), narrow.clone(), ret(load_of(plus(4, 6), 4))];
    let apart = separated(overlapping.clone(), overlapping).expect("slots");
    let [
        slots::Slot {
            offset: -26,
            width: 6,
            ..
        },
    ] = apart.separated.expect("slots").slots[..]
    else {
        panic!("one slot");
    };
    // More than a register holds, or bytes past the entry stack pointer, stay in memory.
    let long = vec![
        entered(),
        narrow.clone(),
        store(plus(4, 11), r(3)),
        ret(r(3)),
    ];
    assert!(separated(long.clone(), long).is_none());
    let straddling = vec![entered(), ret(load_of(plus(4, 28), 8))];
    assert!(separated(straddling.clone(), straddling).is_none());
    // As does a frame the rewritten side hands out.
    let kept = vec![entered(), narrow.clone(), ret(Expr::number(0))];
    let leaked = vec![entered(), narrow, store(r(2), r(4)), ret(Expr::number(0))];
    assert!(separated(kept, leaked).is_none());
}

#[test]
fn bytes_of_the_frame_accesses_share_in_part_are_followed() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Three narrow stores make a value that is loaded whole and shares a byte with a store
    // only the original makes before it.
    let checked = |big_endian: bool, last: Expr, unread: bool| {
        let function = |shared: bool, last: Expr| {
            let part = |at, value: Expr, width| Stmt::store(plus(4, at), value, width);
            let mut first = vec![assign(4, plus(4, -32))];
            if shared {
                first.push(part(8, Expr::number(0), 4));
            }
            first.extend([
                part(11, r(1), 1),
                part(12, r(2), 2),
                store(r(12), r(3)),
                br(1),
            ]);
            let mut second = vec![part(14, last, 1)];
            if !unread {
                second.push(assign(0, Expr::load(plus(4, 8), 1)));
            }
            second.push(assign(9, Expr::load(plus(4, 11), 4)));
            second.push(ret(Expr::bin(BinOp::Add, r(0), r(9))));
            vec![block(0, first), block(1, second)]
        };
        let (before, after) = (function(true, r(3)), function(false, last));
        let application = Application {
            private_frame: private_frame(&before, &[], 4),
            big_endian,
            ..followed(before, after)
        };
        let separated = slots::separated(&application).expect("slots");
        check(&separated, 50_000_000, 1_000_000_000)
    };
    for big_endian in [false, true] {
        assert_eq!(checked(big_endian, r(3), true), Verdict::Proved);
        assert!(not_proved(&checked(big_endian, r(5), true)));
        assert!(not_proved(&checked(big_endian, r(3), false)));
    }
}

#[test]
fn a_slot_past_an_escape_is_read_alike_from_memory_and_from_what_was_stored() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Once the frame is handed out, an address stored to a slot and read back lies outside
    // the frame as the value the rewritten side reads does.
    let checked = |forwarded: Expr| {
        let function = |address: Expr| {
            vec![block(
                0,
                vec![
                    assign(4, plus(4, -64)),
                    call_of(Convention::SysV, Some(vec![plus(4, 8)])),
                    store(plus(4, 32), r(12)),
                    store(plus(4, 40), r(3)),
                    assign(9, address),
                    ret(load_of(r(9), 8)),
                ],
            )]
        };
        let application = followed(function(load_of(plus(4, 32), 8)), function(forwarded));
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(r(12)), Verdict::Proved);
    assert!(not_proved(&checked(r(13))));
}

#[test]
fn a_callee_that_may_write_a_part_of_a_slot_leaves_the_rest() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The seventh argument is the callee's, eight bytes from the stack pointer on, where the
    // slot's first half lies.
    let checked = |arguments: usize, kept: Expr| {
        let function = |value: Expr| {
            let slot = || plus(4, 4);
            let passed = vec![Expr::number(0); arguments];
            vec![block(
                0,
                vec![
                    assign(4, plus(4, -32)),
                    store(slot(), value),
                    call_of(Convention::SysV, Some(passed)),
                    assign(9, load_of(slot(), 8)),
                    ret(Expr::bin(BinOp::Shr, r(9), Expr::number(32))),
                ],
            )]
        };
        let (before, after) = (function(r(3)), function(kept));
        let application = Application {
            private_frame: private_frame(&before, &[], 4),
            ..followed(before, after)
        };
        let separated = slots::separated(&application).expect("slots");
        check(&separated, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(6, r(3)), Verdict::Proved);
    assert!(not_proved(&checked(6, r(5))));
    assert!(not_proved(&checked(7, r(5))));
    // Both halves are the callee's.
    assert_eq!(checked(8, r(3)), Verdict::Proved);
}

/// The clauses may take all the time a check has.
#[test]
fn every_model_of_the_memory_is_tried_before_the_clauses() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A slot filled before a loop of calls and returned after it.
    let function = |returned: Expr| {
        vec![
            block(0, vec![assign(4, plus(4, -32)), store(plus(4, 8), r(3))]),
            block(
                0x10,
                vec![
                    call_of(Convention::SysV, Some(vec![])),
                    when(Cond::Ne, r(0), 0, 0x10),
                ],
            ),
            block(0x20, vec![ret(returned)]),
        ]
    };
    let (before, after) = (function(load_of(plus(4, 8), 8)), function(r(5)));
    let application = Application {
        private_frame: private_frame(&before, &[], 4),
        ..followed(before, after)
    };
    let check = check_measured(&application, 50_000_000, 1_000_000_000, None, None);
    assert!(not_proved(&check.verdict), "{:?}", check.verdict);
    let stages: Vec<&str> = check.stats.stages.iter().map(|&(stage, _)| stage).collect();
    let first = |stage| stages.iter().position(|entered| *entered == stage);
    let clauses = first("clauses").expect("clauses");
    assert!(
        first("separated").is_some_and(|at| at < clauses),
        "{stages:?}"
    );
}

/// The room the convention has a caller leave for register arguments is part of the
/// function's own frame, and what lies past it is not.
#[test]
fn the_room_for_register_arguments_is_the_functions_own() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let entered = || assign(4, plus(4, -32));
    // Eight bytes past the stack pointer on entry.
    let kept = |offset: i64| store(plus(4, 40 + offset), r(3));
    let application = |spills: Option<(i64, i64)>, old: Vec<Stmt>, new: Vec<Stmt>| {
        let side = |stmts: Vec<Stmt>| {
            let mut entire = vec![entered()];
            entire.extend(stmts);
            vec![block(0, entire)]
        };
        let (before, after) = (side(old), side(new));
        let frames = Frames {
            before: stack_offsets(&before, 4, &[]).expect("the original's stack pointer"),
            after: stack_offsets(&after, 4, &[]).expect("the rewritten stack pointer"),
        };
        Application {
            private_frame: private_frame(&before, &[], 4),
            frames: Some(frames),
            spills,
            ..followed(before, after)
        }
    };
    let verdict = |application: &Application| check(application, 50_000_000, 1_000_000_000);
    let read_back = |spills, result: Expr| {
        application(
            spills,
            vec![kept(0), call(), ret(load_of(plus(4, 40), 8))],
            vec![call(), ret(result)],
        )
    };
    let room = Some((8, 24));
    assert_eq!(verdict(&read_back(room, r(3))), Verdict::Proved);
    assert!(refuted(&read_back(room, plus(3, 1))));
    // Without such room, or with one the slot only reaches into, the store is the caller's.
    for other in [None, Some((8, 12)), Some((12, 24))] {
        assert!(refuted(&read_back(other, r(3))), "{other:?}");
    }

    let removed = |offset| {
        application(
            room,
            vec![kept(offset), call(), ret(r(3))],
            vec![call(), ret(r(3))],
        )
    };
    assert_eq!(verdict(&removed(0)), Verdict::Proved);
    assert_eq!(verdict(&removed(8)), Verdict::Proved);
    for outside in [-8, 12, 16] {
        assert!(refuted(&removed(outside)), "{outside}");
    }
}

/// The check of two functions with different blocks, or none where [`paired`] does not give
/// them the same.
fn checked_with_paired_blocks(before: &[Block], after: &[Block]) -> Option<Verdict> {
    let paired = paired(before, after, &[])?;
    let starts = |blocks: &[Block]| blocks.iter().map(|block| block.start).collect::<Vec<_>>();
    assert_eq!(starts(&paired.before), starts(&paired.after));
    let application = Application {
        unreached: paired.unreached,
        ..application(paired.before, paired.after)
    };
    Some(check(&application, 50_000_000, 1_000_000_000))
}

fn when(cond: Cond, lhs: Expr, rhs: u64, target: u64) -> Stmt {
    Stmt::brif(cond, lhs, Expr::number(rhs), target)
}

#[test]
fn blocks_shared_merged_or_moved_are_followed_to_the_same_statements() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let exit = |value: u64| vec![store(r(1), Expr::number(value)), ret(r(3))];
    let before = [
        block(0, vec![when(Cond::Eq, r(2), 0, 0x20)]),
        block(0x10, [vec![assign(3, r(5))], exit(7)].concat()),
        block(0x20, [vec![assign(3, r(6))], exit(7)].concat()),
    ];
    let sharing = |first: Expr, value| {
        [
            block(0, vec![when(Cond::Eq, r(2), 0, 0x20)]),
            block(0x10, vec![assign(3, first), br(0x30)]),
            block(0x20, vec![assign(3, r(6)), br(0x30)]),
            block(0x30, exit(value)),
        ]
    };
    let shared = sharing(r(5), 7);
    let checked = |before: &[Block], after: &[Block]| {
        checked_with_paired_blocks(before, after).expect("the same blocks")
    };
    assert_eq!(checked(&before, &shared), Verdict::Proved);
    // As when the blocks were shared before, or one of them runs on into the last.
    assert_eq!(checked(&shared, &before), Verdict::Proved);
    let mut running_on = shared.clone();
    running_on[2].stmts.pop();
    assert_eq!(checked(&before, &running_on), Verdict::Proved);
    let moved = [shared[0].clone(), shared[1].clone()]
        .into_iter()
        .chain([shared[3].clone(), shared[2].clone()])
        .collect::<Vec<_>>();
    assert_eq!(checked(&before, &moved), Verdict::Proved);
    for wrong in [sharing(r(6), 7), sharing(r(5), 8)] {
        let verdict = checked(&before, &wrong);
        assert!(not_proved(&verdict), "{verdict:?}");
    }
    // One of the ways goes to the other's block.
    let mut crossed = shared.clone();
    crossed[0].stmts = vec![when(Cond::Ne, r(2), 0, 0x20)];
    let verdict = checked(&before, &crossed);
    assert!(not_proved(&verdict), "{verdict:?}");

    // The same blocks need no pairing, and other statements in them are not of blocks.
    assert!(paired(&before, &before, &[]).is_none());
    assert!(paired(&before, &shared, &[(0x20, vec![(0, 0x10)])]).is_none());
    let mut more = shared;
    more[3].stmts.insert(0, store(r(6), r(1)));
    assert!(paired(&before, &more, &[]).is_none());
}

#[test]
fn a_branch_is_left_out_by_what_another_register_was_set_to_before_a_loop() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // r5 is r2 and a constant, and past the comparison below r6: r2 is not zero.
    let function = |apart: i64, limit: Cond, step: Expr, folded: bool| {
        let branch = if folded {
            when(Cond::Ne, Expr::number(0), 0, 0x50)
        } else {
            when(Cond::Eq, r(2), 0, 0x50)
        };
        vec![
            block(0, vec![assign(5, plus(2, apart)), br(0x10)]),
            block(0x10, vec![Stmt::brif(limit, r(5), r(6), 0x50)]),
            block(0x20, vec![branch]),
            block(0x30, vec![store(r(1), r(2)), assign(2, step)]),
            block(0x40, vec![when(Cond::Ne, load_of(r(3), 8), 0, 0x10)]),
            block(0x50, vec![ret(r(1))]),
        ]
    };
    let checked = |apart, limit, step: &Expr| {
        let sides = [false, true].map(|folded| function(apart, limit, step.clone(), folded));
        let [before, after] = sides;
        check(&application(before, after), 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(-1, Cond::Cs, &r(2)), Verdict::Proved);
    for (apart, limit, step) in [
        // Two below zero is under a larger r6.
        (-2, Cond::Cs, r(2)),
        (1, Cond::Cs, r(2)),
        (-1, Cond::Cc, r(2)),
        (-1, Cond::Hi, r(2)),
        // The loop changes r2 and leaves r5.
        (-1, Cond::Cs, r(4)),
        (-1, Cond::Cs, plus(2, -1)),
    ] {
        let verdict = checked(apart, limit, &step);
        assert!(not_proved(&verdict), "{verdict:?}");
    }
}

#[test]
fn a_branch_is_left_out_by_the_low_bits_a_loop_keeps_of_its_counter() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // An even number is compared with the counter and one more, which goes up by `step`.
    let function = |step: i64, scale: u64, folded: bool| {
        let next = if folded {
            when(Cond::Eq, Expr::number(0), 0, 0x30)
        } else {
            Stmt::brif(Cond::Ne, r(3), r(7), 0x30)
        };
        let product = Expr::unfolded(BinOp::Mul, r(2), Expr::number(scale));
        vec![
            block(0, vec![assign(5, Expr::number(0)), assign(3, product)]),
            block(0x10, vec![assign(7, plus(5, 1)), next]),
            block(0x20, vec![store(r(1), r(7))]),
            block(
                0x30,
                vec![
                    assign(5, plus(7, step - 1)),
                    Stmt::brif(Cond::Cc, r(5), r(6), 0x10),
                ],
            ),
            block(0x40, vec![ret(r(5))]),
        ]
    };
    let checked = |step, scale| {
        let [before, after] = [false, true].map(|folded| function(step, scale, folded));
        check(&application(before, after), 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(4, 2), Verdict::Proved);
    assert!(not_proved(&checked(3, 2)));
    assert!(not_proved(&checked(4, 3)));
}

#[test]
fn a_branch_is_left_out_by_the_limit_of_a_difference_of_32_bits() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // One less than r2 is at most 43 in 32 bits, as a switch over 1 to 44 is entered.
    let function = |limit: u64, folded: bool| {
        let branch = if folded {
            when(Cond::Ne, Expr::number(0), 0, 0x30)
        } else {
            when(Cond::Hi, r(2), limit, 0x30)
        };
        let less = Expr::unfolded(BinOp::And, plus(2, -1), Expr::number(0xffff_ffff));
        vec![
            block(
                0,
                vec![
                    assign(2, load_of(r(3), 2)),
                    assign(5, less),
                    when(Cond::Hi, r(5), 43, 0x30),
                ],
            ),
            block(0x10, vec![assign(5, load_of(r(5), 8)), branch]),
            block(0x20, vec![store(r(3), r(2))]),
            block(0x30, vec![ret(r(1))]),
        ]
    };
    let agrees = |limit| verdict(function(limit, false), function(limit, true));
    assert_eq!(agrees(44), Verdict::Proved);
    assert!(not_proved(&agrees(43)));
}

#[test]
fn a_branch_is_left_out_by_the_few_values_each_way_into_it_sets() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // r6 is one bit of memory or `chosen` or zero, copied to r10, whose low byte is compared.
    let function = |chosen: u64, folded: bool| {
        let branch = if folded {
            when(Cond::Ne, Expr::number(0), 0, 0x50)
        } else {
            when(Cond::Cs, r(11), 2, 0x50)
        };
        let masked = |value, mask| Expr::unfolded(BinOp::And, value, Expr::number(mask));
        let zero = || Expr::number(0);
        let flag = Expr::select(Cond::Ne, 64, r(2), zero(), Expr::number(chosen), zero());
        vec![
            block(0, vec![when(Cond::Eq, r(1), 0, 0x20)]),
            block(0x10, vec![assign(6, masked(load_of(r(3), 1), 1)), br(0x30)]),
            block(0x20, vec![assign(6, flag)]),
            block(0x30, vec![assign(10, r(6)), assign(6, r(5))]),
            block(0x38, vec![assign(11, masked(r(10), 0xff)), branch]),
            block(0x40, vec![store(r(3), r(11))]),
            block(0x50, vec![ret(r(1))]),
        ]
    };
    let agrees = |chosen| verdict(function(chosen, false), function(chosen, true));
    assert_eq!(agrees(1), Verdict::Proved);
    assert!(not_proved(&agrees(2)));
}

#[test]
fn arguments_a_call_names_past_its_registers_are_the_words_its_callee_reads() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let word = |at: i64, width| load_of(plus(4, at), width);
    let named = |last: &[Expr]| -> Vec<Expr> {
        let registers = Convention::SysV.arguments().iter();
        registers
            .map(|register| r(*register))
            .chain(last.iter().cloned())
            .collect()
    };
    let calling = |args: Option<Vec<Expr>>, stored: RegisterIndex| {
        vec![block(
            0,
            vec![
                store_of(plus(4, 0), r(12), 8),
                store_of(plus(4, 8), r(stored), 8),
                call_of(Convention::SysV, args),
                ret(r(0)),
            ],
        )]
    };
    let checked = |before: Vec<Block>, after: Vec<Block>| {
        let application = Application {
            stack_entries: (4, Default::default()),
            ..application(before, after)
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    let both = named(&[word(0, 8), word(8, 4)]);
    assert_eq!(
        checked(calling(None, 13), calling(Some(both.clone()), 13)),
        Verdict::Proved
    );
    assert_eq!(
        checked(calling(Some(both.clone()), 13), calling(None, 13)),
        Verdict::Proved
    );
    assert_eq!(
        checked(calling(Some(named(&[])), 13), calling(None, 13)),
        Verdict::Proved
    );
    for wrong in [
        // The words the other way round, one too far, and where the return address goes.
        named(&[word(8, 8), word(0, 8)]),
        named(&[word(0, 8), word(16, 8)]),
        named(&[word(-8, 8)]),
    ] {
        let verdict = checked(calling(None, 13), calling(Some(wrong.clone()), 13));
        assert!(not_proved(&verdict), "{wrong:?}: {verdict:?}");
    }
    let verdict = checked(calling(None, 13), calling(Some(both), 14));
    assert!(not_proved(&verdict), "{verdict:?}");
    // A register out of its place may be a floating-point argument's.
    let mut other = named(&[word(0, 8)]);
    other[1] = r(20);
    let verdict = checked(calling(None, 13), calling(Some(other), 13));
    assert!(matches!(verdict, Verdict::Unchecked(_)), "{verdict:?}");
}

#[test]
fn a_branch_is_left_out_by_what_an_earlier_one_found_of_the_register_copied() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Past `r1 < limit` r1 is at least that, and so is r2, a copy of it.
    let function = |limit: u64, copied: Expr, folded: bool| {
        let branch = if folded {
            when(Cond::Ne, Expr::number(0), 0, 0x40)
        } else {
            when(Cond::Ls, r(2), 0, 0x40)
        };
        vec![
            block(0, vec![when(Cond::Cc, r(1), limit, 0x40)]),
            block(0x10, vec![assign(2, copied)]),
            block(0x20, vec![branch]),
            block(0x30, vec![store(r(3), r(2))]),
            block(0x40, vec![ret(r(1))]),
        ]
    };
    let agrees = |limit, copied: Expr| {
        let [before, after] = [false, true].map(|folded| function(limit, copied.clone(), folded));
        verdict(before, after)
    };
    assert_eq!(agrees(2, r(1)), Verdict::Proved);
    assert!(not_proved(&agrees(0, r(1))));
    assert!(not_proved(&agrees(2, r(5))));
}

#[test]
fn a_branch_is_left_out_by_the_limit_of_a_register_a_constant_away() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // r2 is r1, which is at most 100, or eight past it, and stays so in a loop. An eighth of
    // it is compared.
    let function = |limit: u64, folded: bool| {
        let branch = if folded {
            when(Cond::Ne, Expr::number(0), 0, 0x60)
        } else {
            when(Cond::Hi, r(2), limit, 0x60)
        };
        let waits = Stmt::brif(
            Cond::Ne,
            load_of(Expr::number(0x4000), 8),
            Expr::number(0),
            0x40,
        );
        vec![
            block(0, vec![when(Cond::Hi, r(1), 100, 0x60)]),
            block(0x10, vec![when(Cond::Eq, r(5), 0, 0x30)]),
            block(0x20, vec![assign(2, r(1)), br(0x40)]),
            block(
                0x30,
                vec![assign(2, Expr::bin(BinOp::Add, r(1), Expr::number(8)))],
            ),
            block(0x40, vec![waits]),
            block(
                0x48,
                vec![
                    assign(2, Expr::bin(BinOp::Shr, r(2), Expr::number(3))),
                    branch,
                ],
            ),
            block(0x50, vec![store(r(3), r(2))]),
            block(0x60, vec![ret(r(1))]),
        ]
    };
    let agrees = |limit| verdict(function(limit, false), function(limit, true));
    let offered = candidates(&application(function(13, false), function(13, true)));
    let within = Expr::holds(Cond::Ls, 64, r(2), Expr::number(108));
    assert!(offered.contains(&(within, Expr::number(1))));
    assert_eq!(agrees(13), Verdict::Proved);
    assert!(not_proved(&agrees(12)));
}

#[test]
fn a_mask_dropped_from_a_computed_register_is_followed_to_those_it_comes_from() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let masked = |value: Expr, mask: u64| Expr::unfolded(BinOp::And, value, Expr::number(mask));
    let function = |within: u64, dropped: bool| {
        let read = |value: Expr, mask| if dropped { value } else { masked(value, mask) };
        let either = Expr::unfolded(BinOp::Or, r(1), r(2));
        masked_loop(
            vec![
                assign(1, masked(r(5), within)),
                assign(2, masked(r(6), 0xff)),
            ],
            vec![assign(1, read(r(1), 0xffff_ffff))],
            vec![
                assign(8, either),
                store(r(3), read(r(8), 0xff)),
                assign(1, r(7)),
                assign(2, r(7)),
                ret(r(1)),
            ],
        )
    };
    let offered = candidates(&application(function(0xff, false), function(0xff, true)));
    for (register, mask) in [(1, 0xff), (1, 0xffff_ffff), (2, 0xff)] {
        let pair = (masked(r(register), mask), r(register));
        assert!(offered.contains(&pair), "r{register} {mask:#x}");
    }
    let agrees = |within| verdict(function(within, false), function(within, true));
    assert_eq!(agrees(0xff), Verdict::Proved);
    assert!(not_proved(&agrees(0x1ff)));
}

#[test]
fn the_search_for_paired_blocks_ends() {
    // A block that goes round to itself, which the rewritten side does not have.
    let round = [
        block(0, vec![when(Cond::Eq, r(2), 0, 0x20)]),
        block(0x10, vec![ret(r(3))]),
        block(0x20, vec![when(Cond::Eq, r(2), 1, 0x20)]),
        block(0x30, vec![ret(r(4))]),
    ];
    for value in [3, 4] {
        paired(&round, &[block(0, vec![ret(r(value))])], &[]);
    }
    // Branches one after another, in blocks each side has at its own places.
    let chain = |count: u64, step: u64| {
        let mut blocks = vec![block(0, vec![when(Cond::Eq, r(2), 0, 1)])];
        blocks.extend((1..count).map(|at| block(at * step, vec![when(Cond::Eq, r(2), at, 1)])));
        blocks.push(block(count * step, vec![ret(r(3))]));
        blocks.push(block(1, vec![ret(r(4))]));
        blocks
    };
    let found = |count| paired(&chain(count, 0x1000), &chain(count, 0x1001), &[]);
    assert!(found(20).is_some());
    assert!(found(5000).is_none());
}

#[test]
fn a_branch_left_out_goes_the_way_the_rewritten_side_does() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Whether r5 is zero decides the branch: r2 & 1 cannot be 2.
    let bit = || Expr::unfolded(BinOp::And, r(2), Expr::number(1));
    let function = |tested: Expr, value| {
        vec![
            block(
                0,
                vec![assign(5, tested), when(Cond::Eq, r(5), value, 0x20)],
            ),
            block(0x10, vec![store(r(1), r(3)), br(0x30)]),
            block(0x20, vec![store(r(1), r(6)), br(0x30)]),
            block(0x30, vec![ret(r(3))]),
        ]
    };
    let checked = |before: &[Block], after: &[Block]| {
        checked_with_paired_blocks(before, after).expect("the same blocks")
    };
    let goes = |value: Expr| {
        [
            // Merged into one block, or by a jump to the block kept.
            vec![block(0, vec![store(r(1), value.clone()), ret(r(3))])],
            vec![
                block(0, vec![store(r(1), value)]),
                block(0x30, vec![ret(r(3))]),
            ],
        ]
    };
    let never = function(bit(), 2);
    let always = function(Expr::unfolded(BinOp::Or, bit(), Expr::number(2)), 2);
    let always = {
        let mut always = always;
        always[0].stmts[1] = when(Cond::Cs, r(5), 2, 0x20);
        always
    };
    let open = function(bit(), 1);
    for after in goes(r(3)) {
        assert_eq!(checked(&never, &after), Verdict::Proved);
        for wrong in [&always, &open] {
            let verdict = checked(wrong, &after);
            assert!(not_proved(&verdict), "{verdict:?}");
        }
    }
    for after in goes(r(6)) {
        assert_eq!(checked(&always, &after), Verdict::Proved);
        for wrong in [&never, &open] {
            let verdict = checked(wrong, &after);
            assert!(not_proved(&verdict), "{verdict:?}");
        }
    }
    let jumping = |target| {
        vec![
            block(0, vec![br(target)]),
            block(target, never[(target >> 4) as usize].stmts.clone()),
            block(0x30, vec![ret(r(3))]),
        ]
    };
    assert_eq!(checked(&never, &jumping(0x10)), Verdict::Proved);
    assert_eq!(checked(&always, &jumping(0x20)), Verdict::Proved);
    for (before, target) in [
        (&never, 0x20),
        (&always, 0x10),
        (&open, 0x10),
        (&open, 0x20),
    ] {
        let verdict = checked(before, &jumping(target));
        assert!(not_proved(&verdict), "{verdict:?}");
    }

    // Both sides compute what the store takes before the branch, from what it overwrites.
    let stepped = |by, last: Vec<Stmt>, blocks: &[Block]| {
        let first = [vec![assign(6, bit()), assign(2, plus(2, by))], last].concat();
        [&[block(0, first)], blocks].concat()
    };
    let written = || {
        vec![
            store(r(1), Expr::unfolded(BinOp::Add, r(2), r(6))),
            ret(r(3)),
        ]
    };
    let ways = [block(0x10, written()), block(0x20, vec![ret(r(1))])];
    let before = stepped(8, vec![when(Cond::Eq, r(6), 2, 0x20)], &ways);
    let merged = |by| stepped(by, written(), &[]);
    assert_eq!(checked(&before, &merged(8)), Verdict::Proved);
    let verdict = checked(&before, &merged(9));
    assert!(not_proved(&verdict), "{verdict:?}");

    // Neither way has a statement the rewritten side still has.
    for after in goes(plus(3, 1)) {
        assert!(paired(&never, &after, &[]).is_none());
    }

    let switching_on = |index: Expr, cases: Vec<(i64, u64)>| {
        vec![
            block(
                0,
                vec![Stmt::from(StmtKind::Switch {
                    width: 64,
                    index,
                    cases,
                    default: Some(0x30),
                    open: false,
                })],
            ),
            never[1].clone(),
            never[2].clone(),
            never[3].clone(),
        ]
    };
    let switching = |index: Expr| switching_on(index, vec![(1, 0x10), (3, 0x20)]);
    let three = || Expr::unfolded(BinOp::Or, bit(), Expr::number(3));
    // Several numbers go one way.
    let shared = || vec![(1, 0x10), (2, 0x20), (3, 0x20), (4, 0x10)];
    assert_eq!(
        checked(&switching_on(three(), shared()), &jumping(0x20)),
        Verdict::Proved
    );
    let verdict = checked(&switching_on(bit(), shared()), &jumping(0x20));
    assert!(not_proved(&verdict), "{verdict:?}");
    // The way found is the one whose statements are left, though another is of the same kinds.
    let [first, second] = [goes(r(3)), goes(r(6))].map(|[merged, _]| merged);
    let one = || Expr::number(1);
    assert_eq!(checked(&switching(one()), &first), Verdict::Proved);
    assert_eq!(checked(&switching(three()), &second), Verdict::Proved);
    assert_eq!(
        checked(&switching(three()), &jumping(0x20)),
        Verdict::Proved
    );
    for (index, target) in [(three(), 0x10), (bit(), 0x10), (r(2), 0x20)] {
        let verdict = checked(&switching(index), &jumping(target));
        assert!(not_proved(&verdict), "{verdict:?}");
    }
}

#[test]
fn a_switch_loses_only_a_default_no_index_takes() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let function = |index: Expr, default| {
        vec![
            block(
                0,
                vec![Stmt::from(StmtKind::Switch {
                    width: 64,
                    index,
                    cases: vec![(0, 0x10), (1, 0x20)],
                    default,
                    open: false,
                })],
            ),
            block(0x10, vec![ret(r(3))]),
            block(0x20, vec![ret(r(6))]),
            block(0x30, vec![ret(r(1))]),
        ]
    };
    let checked = |index: Expr, defaults: [Option<u64>; 2]| {
        let [before, after] = defaults.map(|default| function(index.clone(), default));
        check(&application(before, after), 50_000_000, 1_000_000_000)
    };
    let within = |bits| Expr::unfolded(BinOp::And, r(2), Expr::number(bits));
    assert_eq!(checked(within(1), [Some(0x30), None]), Verdict::Proved);
    for index in [within(2), within(3), r(2)] {
        let verdict = checked(index, [Some(0x30), None]);
        assert!(not_proved(&verdict), "{verdict:?}");
    }
    for defaults in [[None, Some(0x30)], [Some(0x30), Some(0x10)]] {
        let verdict = checked(within(1), defaults);
        assert!(matches!(verdict, Verdict::Unchecked(_)), "{verdict:?}");
    }
}

/// Replies kept in memory, as a run keeps them in a file.
#[derive(Default)]
struct Kept(std::sync::Mutex<BTreeMap<super::super::Digest, String>>);

impl super::super::Replies for Kept {
    fn recall(&self, key: &super::super::Digest) -> Option<String> {
        self.0.lock().expect("kept replies").get(key).cloned()
    }

    fn keep(&self, key: &super::super::Digest, reply: &str) {
        self.0
            .lock()
            .expect("kept replies")
            .insert(*key, reply.to_owned());
    }
}

impl Kept {
    fn replies(&self) -> Vec<String> {
        self.0
            .lock()
            .expect("kept replies")
            .values()
            .cloned()
            .collect()
    }

    /// Every kept reply replaced by `reply`, so that a recalled one tells itself apart
    /// from one z3 gives.
    fn forge(&self, reply: &str) {
        for kept in self.0.lock().expect("kept replies").values_mut() {
            reply.clone_into(kept);
        }
    }
}

#[test]
fn a_kept_reply_answers_the_same_request_and_no_other() {
    if !vlk_smt::smt::z3_available("kept replies") {
        return;
    }
    let kept = std::sync::Arc::new(Kept::default());
    let held = "(declare-const p Bool)\n(declare-const x (_ BitVec 8))\n(assert p)\n";
    let mut solver = Solver::start().expect("z3").keeping(Some(kept.clone()));
    assert!(matches!(
        solver.answer(held, 1_000_000, Strategy::WordLevel, &["p"]),
        Reply::Sat(values) if values == [true]
    ));
    assert_eq!(kept.replies(), ["sat 1"]);
    kept.forge("unsat");
    let mut solver = Solver::start().expect("z3").keeping(Some(kept.clone()));
    assert!(matches!(
        solver.answer(held, 1_000_000, Strategy::WordLevel, &["p"]),
        Reply::Unsat
    ));
    // The limit, the strategy's tactics and translation, and the values asked for
    // are all part of what was asked.
    for (rlimit, strategy, names) in [
        (2_000_000, Strategy::WordLevel, &["p"][..]),
        (1_000_000, Strategy::Bounded, &["p"]),
        (1_000_000, Strategy::WordLevel, &[]),
    ] {
        assert!(matches!(
            solver.answer(held, rlimit, strategy, names),
            Reply::Sat(_)
        ));
    }
    assert!(matches!(
        solver.answer(held, 1_000_000, Strategy::Integer, &[]),
        Reply::Unknown(reason) if reason == "a model over integers is not taken"
    ));
    assert_eq!(kept.replies().len(), 5);
}

#[test]
fn only_replies_the_request_alone_decides_are_kept() {
    if !vlk_smt::smt::z3_available("kept replies") {
        return;
    }
    let kept = std::sync::Arc::new(Kept::default());
    // A product of two factors of a large odd number: z3 runs out of a small
    // work limit before it finds them.
    let factored = "(declare-const a (_ BitVec 64))\n(declare-const b (_ BitVec 64))\n\
        (assert (= (bvmul a b) #x00f1a2b3c4d5e6f7))\n\
        (assert (bvugt a #x0000000000000001))\n(assert (bvugt b #x0000000000000001))\n\
        (assert (bvult a #x00000000ffffffff))\n(assert (bvult b #x00000000ffffffff))\n";
    let mut solver = Solver::start().expect("z3").keeping(Some(kept.clone()));
    assert!(matches!(
        solver.answer(factored, 20_000, Strategy::WordLevel, &[]),
        Reply::Unknown(_)
    ));
    assert_eq!(
        kept.replies(),
        ["unknown unknown (:reason-unknown \"canceled\")"]
    );
    // Neither a reply cut short by memory nor one after the time limit is.
    let mut solver = Solver::start_within(None, 20)
        .expect("z3")
        .keeping(Some(kept.clone()));
    let hard = "(declare-const a (_ BitVec 64))\n(declare-const b (_ BitVec 64))\n\
        (declare-const c (_ BitVec 64))\n\
        (assert (distinct (bvurem (bvmul (bvurem a c) (bvurem b c)) c) (bvurem (bvmul a b) c)))\n";
    assert!(matches!(
        solver.answer(hard, u64::from(u32::MAX), Strategy::WordLevel, &[]),
        Reply::Unknown(_)
    ));
    let past = std::time::Instant::now();
    let mut solver = Solver::start_until(Some(past))
        .expect("z3")
        .keeping(Some(kept.clone()));
    let easy = "(declare-const x (_ BitVec 8))\n(assert (= x (bvadd x #x01)))\n";
    assert!(matches!(
        solver.answer(easy, 1_000_000, Strategy::WordLevel, &[]),
        Reply::Unknown(_)
    ));
    assert_eq!(kept.replies().len(), 1);
}

#[test]
fn clauses_and_samples_are_kept_by_what_was_asked() {
    if !vlk_smt::smt::z3_available("kept replies") {
        return;
    }
    let kept = std::sync::Arc::new(Kept::default());
    let satisfiable = "(set-logic HORN)\n(declare-fun p (Int) Bool)\n\
                       (assert (forall ((x Int)) (=> (= x 0) (p x))))\n\
                       (assert (forall ((x Int)) (=> (and (p x) (< x 0)) false)))\n(check-sat)\n";
    let sampled = "(declare-const a0 (_ BitVec 8))\n(declare-const p Bool)\n\
                   (assert (= p (= a0 #x00)))\n";
    let mut solver = Solver::start().expect("z3").keeping(Some(kept.clone()));
    assert!(matches!(solver.horn(satisfiable, 1_000_000), Reply::Sat(_)));
    assert!(solver.sample(sampled, 1_000_000, &["p"], 7).is_some());
    assert_eq!(kept.replies().len(), 2);
    kept.forge("sat 1");
    let mut solver = Solver::start().expect("z3").keeping(Some(kept.clone()));
    // Clauses asked ahead and found kept are settled at once.
    solver.horn_ahead(satisfiable, 1_000_000);
    assert!(solver.horn_settled());
    assert_eq!(solver.stats.queries[2], 0);
    assert_eq!(
        solver.sample(sampled, 1_000_000, &["p"], 7),
        Some(vec![true])
    );
    assert_eq!(solver.stats.queries[4], 0);
    kept.forge("unsat");
    let mut solver = Solver::start().expect("z3").keeping(Some(kept));
    assert!(matches!(solver.horn(satisfiable, 1_000_000), Reply::Unsat));
    assert!(matches!(solver.horn(satisfiable, 2_000_000), Reply::Sat(_)));
}

#[test]
fn a_model_asked_again_is_of_the_query_z3_holds() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let query = |name: &str| {
        format!(
            "(set-option :produce-models true)\n(declare-const {name} (_ BitVec 64))\n\
             (assert (= {name} #x0000000000000007))\n"
        )
    };
    let (first, second) = (query("x"), query("y"));
    let mut solver = Solver::start().expect("z3");
    for asked in [&first, &second] {
        assert!(matches!(
            solver.values(asked, 50_000_000, Strategy::WordLevel, &[]),
            Reply::Sat(_)
        ));
    }
    // The first query's model asks it again, after which z3 holds it, not the second.
    assert!(
        solver
            .model(&first, &["x".to_owned()])
            .contains("#x0000000000000007")
    );
    assert!(
        solver
            .model(&second, &["y".to_owned()])
            .contains("#x0000000000000007")
    );
}

#[test]
fn a_go_callee_leaves_what_its_abi_keeps_of_the_caller_stack() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A slot `offset` from the stack pointer, read back past a call that does not move it.
    let kept = |caller: Convention, callee: Convention, bytes: Option<u32>, offset: i64| {
        let sp = if matches!(
            callee,
            Convention::GoAmd64 | Convention::GoWriteBarrier | Convention::GoAbi0
        ) {
            4
        } else {
            31
        };
        let slot = Expr::unfolded(BinOp::Add, r(sp), Expr::number(offset as u64));
        let mut calling = call_of(callee, Some(Vec::new()));
        if let Some(Call { argument_bytes, .. }) = calling.call_mut() {
            *argument_bytes = bytes;
        }
        let store = Stmt::store(slot.clone(), Expr::number(7), 8);
        let load = Expr::load(slot, 8);
        let mut application = application(
            vec![block(
                0,
                vec![store.clone(), calling.clone(), assign(2, load), ret(r(2))],
            )],
            vec![block(
                0,
                vec![store, calling, assign(2, Expr::number(7)), ret(r(2))],
            )],
        );
        application.private_frame = Some(sp);
        application.convention = caller;
        check(&application, 50_000_000, 1_000_000_000)
    };
    use Convention::{GoAbi0, GoAmd64, GoArm64, GoWriteBarrier, GoWriteBarrierArm64};
    // An arm64 callee keeps the caller's frame pointer below the stack pointer and its
    // return address at it, and writes its stack arguments from 8 on.
    assert_eq!(kept(GoArm64, GoArm64, None, -8), Verdict::Proved);
    assert_eq!(kept(GoArm64, GoArm64, None, 0), Verdict::Proved);
    assert!(not_proved(&kept(GoArm64, GoArm64, None, -16)));
    // The write barrier keeps to its own frame below the stack pointer.
    assert_eq!(kept(GoAmd64, GoWriteBarrier, None, 0), Verdict::Proved);
    assert_eq!(kept(GoArm64, GoWriteBarrierArm64, None, 0), Verdict::Proved);
    assert!(not_proved(&kept(GoAmd64, GoWriteBarrier, None, -8)));
    // Assembly writes the arguments and results its function table gives.
    assert_eq!(kept(GoAmd64, GoAbi0, Some(16), 16), Verdict::Proved);
    assert!(not_proved(&kept(GoAmd64, GoAbi0, Some(16), 8)));
    assert!(not_proved(&kept(GoAmd64, GoAbi0, None, 64)));
}

#[test]
fn a_frame_pointer_kept_across_a_loop_reads_as_the_settled_stack_pointer() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A frame pointer set on entry, and in a loop a call handed a frame address
    // through it; settled, the call takes it from the stack pointer.
    let looped = |argument: Expr, depth: u64| {
        let mut call = call_of(Convention::SysV, Some(vec![argument]));
        if let Some(Call { stack_depth, .. }) = call.call_mut() {
            *stack_depth = depth;
        }
        vec![
            call,
            assign(1, plus(1, 1)),
            Stmt::brif(Cond::Ne, r(1), Expr::number(10), 0x1010),
        ]
    };
    let before = vec![
        block(
            0x1000,
            vec![
                assign(4, plus(4, -8)),
                assign(5, r(4)),
                assign(4, plus(4, -0x20)),
                assign(1, Expr::number(0)),
                br(0x1010),
            ],
        ),
        block(0x1010, looped(plus(5, -0x10), 0)),
        block(0x1020, vec![ret(r(1))]),
    ];
    let after = vec![
        block(0x1000, vec![assign(1, Expr::number(0)), br(0x1010)]),
        block(0x1010, looped(plus(4, -0x18), 0x28)),
        block(0x1020, vec![ret(r(1))]),
    ];
    let application = followed(before, after);
    assert_eq!(
        check(&application, 50_000_000, 1_000_000_000),
        Verdict::Proved
    );
}

#[test]
fn a_remainder_and_the_subtraction_that_computes_it_are_one_value() {
    if !vlk_smt::smt::z3_available("remainders") {
        return;
    }
    // As a 64-bit target divides with a quotient of zero for a divisor of zero and takes
    // the remainder by a multiply and subtract, which a pass rewrites to the remainder.
    let quotient = |op| {
        select(
            Cond::Eq,
            r(1),
            Expr::number(0),
            Expr::number(0),
            Expr::unfolded(op, r(0), r(1)),
        )
    };
    for (division, modulo) in [(BinOp::DivS, BinOp::ModS), (BinOp::DivU, BinOp::ModU)] {
        let application = application(
            vec![block(
                0,
                vec![ret(Expr::unfolded(
                    BinOp::Sub,
                    r(0),
                    Expr::unfolded(BinOp::Mul, quotient(division), r(1)),
                ))],
            )],
            vec![block(
                0,
                vec![ret(select(
                    Cond::Eq,
                    r(1),
                    Expr::number(0),
                    r(0),
                    Expr::unfolded(modulo, r(0), r(1)),
                ))],
            )],
        );
        assert_eq!(
            check(&application, 50_000_000, 1_000_000_000),
            Verdict::Proved,
            "{modulo:?}"
        );
    }
}

#[test]
fn a_masked_remainder_and_the_subtraction_that_computes_it_are_one_value() {
    if !vlk_smt::smt::z3_available("remainders") {
        return;
    }
    // The same in 32 bits, each value masked to them.
    let mask = |value| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let (dividend, divisor) = (mask(r(0)), mask(r(1)));
    let zero =
        |then, otherwise| select(Cond::Eq, Expr::reg(1, 32), Expr::number(0), then, otherwise);
    let quotient = zero(
        Expr::number(0),
        Expr::unfolded(BinOp::DivU, dividend.clone(), divisor.clone()),
    );
    let application = application(
        vec![block(
            0,
            vec![ret(mask(Expr::unfolded(
                BinOp::Sub,
                dividend.clone(),
                Expr::unfolded(BinOp::Mul, mask(quotient), divisor.clone()),
            )))],
        )],
        vec![block(
            0,
            vec![ret(mask(zero(
                dividend.clone(),
                Expr::unfolded(BinOp::ModU, dividend, divisor),
            )))],
        )],
    );
    assert_eq!(
        check(&application, 50_000_000, 1_000_000_000),
        Verdict::Proved
    );
}

#[test]
fn a_loop_entered_for_one_value_only_is_compared() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // Runs from the entry return at once, as the loop is entered for one value of r5
    // only: the candidates its blocks break are left to the queries.
    let blocks = |step: Expr| {
        vec![
            block(
                0,
                vec![Stmt::brif(
                    Cond::Ne,
                    r(5),
                    Expr::number(0x1234_5678_9abc),
                    0x40,
                )],
            ),
            block(0x10, vec![assign(1, step), br(0x20)]),
            block(
                0x20,
                vec![
                    assign(2, Expr::unfolded(BinOp::Add, r(2), r(1))),
                    assign(3, Expr::unfolded(BinOp::Xor, r(3), r(2))),
                    br(0x30),
                ],
            ),
            block(
                0x30,
                vec![
                    assign(4, Expr::unfolded(BinOp::Sub, r(4), Expr::number(1))),
                    Stmt::brif(Cond::Ne, r(4), Expr::number(0), 0x10),
                ],
            ),
            block(0x40, vec![ret(Expr::unfolded(BinOp::Add, r(3), r(2)))]),
        ]
    };
    // The stack pointer, which no block moves, is aligned in every block: a model's
    // state meets that fact where the run starts and at every block it goes on to.
    let entries = vec![Some(0); 5];
    let checked = |less: u64| {
        let application = Application {
            stack_entries: (31, [entries.clone(), entries.clone()]),
            entry_alignment: Some((
                31,
                vlk_types::types::EntryAlignment {
                    residue: 0,
                    modulus: 16,
                },
            )),
            ..application(
                blocks(plus(1, 1)),
                blocks(Expr::unfolded(BinOp::Sub, r(1), Expr::number(less))),
            )
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(u64::MAX), Verdict::Proved);
    assert!(not_proved(&checked(u64::MAX - 1)));
}

#[test]
fn the_stack_pointer_keeps_its_entry_alignment_in_every_block() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // On entry the stack pointer is 16-aligned and the frame is 32 bytes, so in the loop
    // it has bit 3 clear: setting it and adding 8 are one value there, while a block's
    // invariants alone say nothing of the low bits.
    let blocks = |address: Expr| {
        vec![
            block(0, vec![assign(31, plus(31, -32)), br(0x10)]),
            block(
                0x10,
                vec![
                    assign(1, address),
                    assign(2, plus(2, -1)),
                    Stmt::brif(Cond::Ne, r(2), Expr::number(0), 0x10),
                ],
            ),
            block(0x20, vec![ret(r(1))]),
        ]
    };
    let entries = vec![Some(0), Some(-32), Some(-32)];
    let inferred = |alignment: u64| {
        let application = Application {
            stack_entries: (31, [entries.clone(), entries.clone()]),
            entry_alignment: Some((
                31,
                vlk_types::types::EntryAlignment {
                    residue: 0,
                    modulus: alignment,
                },
            )),
            ..application(
                blocks(Expr::unfolded(BinOp::Or, r(31), Expr::number(8))),
                blocks(plus(31, 8)),
            )
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(inferred(16), Verdict::Proved);
    assert!(not_proved(&inferred(8)));
}

#[test]
fn a_run_with_overlapping_pointers_breaks_what_holds_only_while_they_are_apart() {
    // x = *p; *q = x + 1; then *p == x only where q misses p.
    let blocks = vec![
        block(
            0,
            vec![
                assign(3, load_of(r(1), 8)),
                store_of(r(2), plus(3, 1), 8),
                br(1),
            ],
        ),
        block(1, vec![ret(r(3))]),
    ];
    let application = application(blocks.clone(), blocks);
    assert_eq!(samples::pointers(&application), vec![1, 2]);
    let broken = samples::broken(&application, &[(r(3), load_of(r(1), 8))]);
    assert_eq!(broken[1], BTreeSet::from([0]));
}

#[test]
fn a_run_follows_a_call_whose_result_the_rewrite_takes_into_another_register() {
    let calling = |dest: RegisterIndex| {
        let mut calling = call();
        if let Some(Call { outputs, .. }) = calling.call_mut() {
            *outputs = vec![vlk_ir::ir::CallOutput {
                register: 0,
                dest: RegRef::new(dest, 64),
            }];
        }
        calling
    };
    // x = f(); return x, with x in r10 before and in r11 after.
    let blocks = |dest: RegisterIndex| {
        vec![
            block(0, vec![calling(dest), br(1)]),
            block(1, vec![ret(r(dest))]),
        ]
    };
    let application = application(blocks(10), blocks(11));
    assert!(samples::runnable(&application));
    let broken = samples::broken(&application, &[(r(10), r(11)), (r(10), Expr::number(5))]);
    assert_eq!(broken[1], BTreeSet::from([1]));
    let mut moved = blocks(10);
    if let Some(Call { outputs, .. }) = moved[0].stmts[0].call_mut() {
        outputs[0].register = 1;
    }
    assert!(!samples::runnable(&super::Application {
        before: moved,
        ..application
    }));
}

#[test]
fn a_model_breaking_an_invariant_of_its_source_is_run_no_farther() {
    // Each side copies x and loops on it: before in r1, after in r2, renamed.
    let blocks = |x: RegisterIndex| {
        vec![
            block(0, vec![br(1)]),
            block(
                1,
                vec![Stmt::brif(Cond::Eq, r(x), Expr::number(0), 1), ret(r(x))],
            ),
        ]
    };
    let application = application(blocks(1), blocks(2));
    let candidates = [(r(1), r(2))];
    let followed = samples::followed(&candidates);
    let shared: super::Shared = Default::default();
    let run = |values: &str| {
        let mut invariants = vec![BTreeSet::from([0]), BTreeSet::from([0])];
        let states = samples::modelled(&application, &shared, values, 0).expect("a model");
        samples::propagate(
            &application,
            &candidates,
            &followed,
            states,
            0,
            &mut invariants,
            0,
        );
        invariants
    };
    // A query on another candidate may leave r1 and r2 apart in its model, which no run
    // from the invariants reaches.
    assert_eq!(
        run("((b1 #x0000000000000001) (a2 #x0000000000000000))")[1],
        BTreeSet::from([0])
    );
    assert_eq!(
        run("((b1 #x0000000000000005) (a2 #x0000000000000005))")[1],
        BTreeSet::from([0])
    );
}

#[test]
fn a_model_with_a_pointer_from_outside_the_frame_into_it_is_run_no_farther() {
    // A slot keeps x across a store through a pointer, which the model has point to the slot.
    let checked = |pointer: RegisterIndex, read: Expr| {
        let blocks = vec![
            block(
                0,
                vec![
                    assign(4, plus(4, -32)),
                    assign(6, plus(4, 8)),
                    store(r(6), r(3)),
                    br(1),
                ],
            ),
            block(1, vec![store(r(pointer), Expr::number(1)), br(2)]),
            block(2, vec![ret(r(3))]),
        ];
        let application = followed(blocks.clone(), blocks);
        let candidates = [(read, r(3))];
        let states = samples::modelled(
            &application,
            &Default::default(),
            "((b3 #x0707070707070707) (a3 #x0707070707070707) \
              (b4 #x0000000000001000) (a4 #x0000000000001000) \
              (b5 #x0000000000001008) (a5 #x0000000000001008) \
              (b6 #x0000000000001008) (a6 #x0000000000001008) \
              (m ((as const (Array (_ BitVec 64) (_ BitVec 8))) #x07)))",
            0,
        )
        .expect("a model");
        let mut invariants = vec![BTreeSet::from([0]); 3];
        samples::propagate(
            &application,
            &candidates,
            &samples::followed(&candidates),
            states,
            1,
            &mut invariants,
            samples::lowest(&application),
        );
        invariants[2].contains(&0)
    };
    assert!(checked(5, load_of(plus(4, 8), 8)));
    // Through an address of the frame the slot is written over.
    assert!(!checked(6, load_of(plus(4, 8), 8)));
    // A store to the slot leaves what a pointer from outside points to.
    assert!(checked(6, load_of(r(5), 8)));
}

#[test]
fn the_pointers_of_overlapping_starts_are_those_any_block_reads_memory_through() {
    // The entry block only copies p and tests n; a later block reads through the copy
    // and writes through q, which it reaches without the entry block setting it.
    let blocks = vec![
        block(
            0,
            vec![
                assign(5, r(1)),
                Stmt::brif(Cond::Eq, r(3), Expr::number(0), 2),
            ],
        ),
        block(
            1,
            vec![
                assign(6, load_of(r(5), 8)),
                store_of(r(2), plus(6, 1), 8),
                br(2),
            ],
        ),
        block(2, vec![ret(r(6))]),
    ];
    let application = application(blocks.clone(), blocks);
    assert_eq!(samples::pointers(&application), vec![1, 2]);
}

#[test]
fn a_run_with_a_pointer_into_an_unfollowed_frame_breaks_what_holds_only_while_it_points_elsewhere()
{
    // x = *p; the new frame's lowest slot = x + 1; then *p == x only where p misses it.
    let blocks = vec![
        block(
            0,
            vec![
                assign(31, plus(31, -32)),
                assign(3, load_of(r(1), 8)),
                store_of(r(31), plus(3, 1), 8),
                br(1),
            ],
        ),
        block(1, vec![ret(r(3))]),
    ];
    let entries = vec![Some(0), Some(-32)];
    let application = Application {
        stack_entries: (31, [entries.clone(), entries]),
        ..application(blocks.clone(), blocks)
    };
    let candidates = [(r(3), load_of(r(1), 8))];
    assert_eq!(
        samples::broken(&application, &candidates)[1],
        BTreeSet::from([0])
    );
    // Where the frame addresses are followed, a pointer from elsewhere misses the frame.
    let followed = Application {
        frame_addresses: [&application.before, &application.after]
            .map(|blocks| frame::partly_followed(blocks, 31, false, &[])),
        ..application.clone()
    };
    assert!(samples::broken(&followed, &candidates)[1].is_empty());
}

#[test]
fn a_pointer_misses_the_frame_before_ways_leave_the_stack_pointer_at_different_places() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A word kept below the stack pointer past a store through an argument, after which the
    // ways meet without the stack pointer taken back.
    let function = |through: Expr, forwarded: bool| {
        let read = if forwarded {
            r(3)
        } else {
            load_of(plus(4, -8), 8)
        };
        vec![
            block(0, vec![when(Cond::Eq, r(6), 0, 0x30)]),
            block(
                0x10,
                vec![
                    assign(4, plus(4, -32)),
                    assign(3, load_of(r(7), 8)),
                    store(plus(4, -8), r(3)),
                    store(through, r(6)),
                    store(plus(7, 8), read),
                ],
            ),
            block(0x30, vec![ret(r(6))]),
        ]
    };
    let agrees = |through: Expr| {
        let [before, after] = [false, true].map(|it| function(through.clone(), it));
        check(&followed(before, after), 50_000_000, 1_000_000_000)
    };
    assert_eq!(agrees(r(7)), Verdict::Proved);
    assert!(not_proved(&agrees(plus(4, -8))));
}

#[test]
fn a_save_and_its_reload_may_go_from_a_function_that_switches_its_stack() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // rbx (3) is saved, the stack pointer (4) taken from memory, and the first one had
    // again, from r12 or from memory by the instruction at 0x1050.
    let pointed = |register| Expr::load(r(register), 8);
    let function = |back: Expr, saves: bool, last: RegisterIndex| {
        let mut returned = assign(4, back);
        returned.at = Some(0x1050);
        let mut stmts = vec![assign(4, plus(4, -8))];
        stmts.extend(saves.then(|| store(r(4), r(3))));
        stmts.extend([
            assign(12, r(4)),
            assign(4, pointed(7)),
            assign(3, plus(1, 1)),
            store(r(4), r(3)),
            returned,
        ]);
        stmts.extend((saves || last != 3).then(|| assign(last, pointed(4))));
        stmts.extend([assign(4, plus(4, 8)), ret(r(0))]);
        vec![block(0x1000, stmts)]
    };
    let application = |back: fn() -> Expr, last, own_return| Application {
        own_return,
        ..followed(function(back(), true, last), function(back(), false, last))
    };
    let kept: fn() -> Expr = || r(12);
    let loaded: fn() -> Expr = || Expr::load(r(6), 8);
    let own = || BTreeMap::from([(0x1050, -8)]);
    let checked = |application: &Application| check(application, 50_000_000, 1_000_000_000);
    let removed = application(kept, 3, BTreeMap::new());
    assert_eq!(checked(&removed), Verdict::Proved);
    assert!(assumed(&removed).contains(&Assumption::UnaddressedSaves));
    let removed = application(loaded, 3, own());
    assert_eq!(checked(&removed), Verdict::Proved);
    assert!(assumed(&removed).contains(&Assumption::OwnReturn));
    // Not known to be back, so that neither register is taken to be, or read into the result.
    let lost = Application {
        compared: [3, 4]
            .map(|register| (register, (64, Compared::Unfollowed)))
            .into(),
        ..application(loaded, 3, BTreeMap::new())
    };
    assert_ne!(checked(&lost), Verdict::Proved);
    assert!(not_proved(&checked(&application(loaded, 0, own()))));
}

#[test]
fn a_save_and_its_reload_may_go_from_a_frame_whose_addresses_escape_on_an_assumption() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The frame address sp + 16 is stored to memory, so other addresses may reach the
    // frame; rbx (3) is saved at sp + 8 and reloaded.
    let escape = || store(r(9), plus(4, 16));
    let saved = || store(plus(4, 8), r(3));
    let reload = || assign(3, frame_load(8));
    let body = || assign(3, plus(1, 1));
    let application = |before: Vec<Stmt>, after: Vec<Stmt>| {
        let (before, after) = (in_frame(before), in_frame(after));
        Application {
            frame_addresses: [&before, &after]
                .map(|blocks| frame::partly_followed(blocks, 4, false, &[])),
            ..framed_unfollowed(before, after)
        }
    };
    let checked = |application: &Application| check(application, 50_000_000, 1_000_000_000);
    let through = Expr::load(r(10), 8);
    let removed = application(
        vec![
            saved(),
            escape(),
            body(),
            assign(0, through.clone()),
            reload(),
        ],
        vec![escape(), body(), assign(0, through)],
    );
    assert_eq!(checked(&removed), Verdict::Proved);
    assert!(assumed(&removed).contains(&Assumption::UnaddressedSaves));
    // A read of the slot through a frame base is still found.
    assert!(refuted(&application(
        vec![saved(), escape(), assign(0, frame_load(8)), reload()],
        vec![escape(), assign(0, frame_load(8))],
    )));
    // A store of anything but a register the caller keeps, as it entered, is no save: a
    // callee may read it once the address is handed out.
    let kept = |start: Vec<Stmt>| {
        let end = vec![escape(), call()];
        let after = [start[..start.len() - 1].to_vec(), end.clone()].concat();
        checked(&application([start, end].concat(), after))
    };
    let reached = Verdict::Unchecked(REACHED);
    assert_eq!(kept(vec![store(plus(4, 8), r(1))]), reached);
    assert_eq!(kept(vec![body(), saved()]), reached);
}

const REACHED: &str = "a removed store may be read through an address of the frame";

#[test]
fn a_store_may_go_where_no_address_handed_out_is_used_after_it() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let escape = || store(r(9), plus(4, 16));
    let stored = |slot: i64| store(plus(4, slot), r(1));
    let through = |addr: Expr| assign(0, load_of(addr, 8));
    let removing = |start: Vec<Stmt>, end: Vec<Stmt>, slot: i64| {
        let before = in_frame([start.clone(), vec![stored(slot)], end.clone()].concat());
        let after = in_frame([start, end].concat());
        Application {
            frame_addresses: [&before, &after]
                .map(|blocks| frame::partly_followed(blocks, 4, false, &[])),
            ..framed_unfollowed(before, after)
        }
    };
    let checked = |start: Vec<Stmt>, end: Vec<Stmt>, slot: i64| {
        check(&removing(start, end, slot), 50_000_000, 1_000_000_000)
    };
    let reached = Verdict::Unchecked(REACHED);
    // Nothing runs after the address is handed out that could use it, or the store is
    // written over before.
    assert_eq!(checked(vec![], vec![call(), escape()], 8), Verdict::Proved);
    assert_eq!(
        checked(vec![], vec![escape(), stored(8), call()], 8),
        Verdict::Proved
    );
    assert_eq!(checked(vec![], vec![escape(), call()], 8), reached);
    assert_eq!(checked(vec![escape()], vec![call()], 8), reached);
    // A load through what memory holds may find the address, one through a register the
    // function was entered with does not.
    assert_eq!(
        checked(vec![escape()], vec![through(r(10))], 8),
        Verdict::Proved
    );
    assert_eq!(
        checked(vec![escape()], vec![through(load_of(r(10), 8))], 8),
        reached
    );
    // Where a call places its stack arguments no address handed out points, unless the
    // call passes one.
    let passing = |first: Expr| {
        let args = [vec![first], vec![Expr::number(0); 6]].concat();
        call_of(Convention::SysV, Some(args))
    };
    let argument = removing(vec![escape()], vec![passing(Expr::number(0)), call()], 0);
    assert_eq!(check(&argument, 50_000_000, 1_000_000_000), Verdict::Proved);
    assert!(assumed(&argument).contains(&Assumption::UnaddressedArguments));
    assert_eq!(checked(vec![escape()], vec![passing(r(4))], 0), reached);
    assert_eq!(
        checked(vec![escape()], vec![passing(Expr::number(0))], 8),
        reached
    );
    let read = vec![passing(Expr::number(0)), assign(0, frame_load(0))];
    assert_eq!(
        checked(vec![escape()], read, 0),
        Verdict::Unchecked("a removed store is read")
    );
    // A load into a register that nothing reads does not read the slot, but one through what
    // memory holds may still.
    let restored = || assign(5, frame_load(8));
    assert_eq!(
        checked(vec![escape()], vec![restored()], 8),
        Verdict::Proved
    );
    let later = vec![restored(), through(load_of(r(10), 8))];
    assert_eq!(checked(vec![escape()], later, 8), reached);
    let used = vec![restored(), assign(0, r(5))];
    assert!(not_proved(&checked(vec![escape()], used, 8)));
    // Read by the function itself after a callee may have.
    let read = vec![call(), assign(0, frame_load(8))];
    assert_eq!(
        checked(vec![escape()], read, 8),
        Verdict::Unchecked("a removed store is read")
    );
}

#[test]
fn a_save_that_is_never_reloaded_may_go_from_a_frame_whose_addresses_escape() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // sp + 16 is stored to memory before a call. `set` is a register the rewrite sets, so
    // that it does more than remove statements.
    let checked = |convention, start: Vec<Stmt>, end: Vec<Stmt>, set: bool| {
        let (escape, call) = (store(r(9), plus(4, 16)), call_of(convention, Some(vec![])));
        let end = [vec![escape, call], end].concat();
        let set = set.then(|| assign(11, Expr::number(0)));
        let before = in_frame([start[..].to_vec(), end.clone()].concat());
        let after = in_frame([set.into_iter().collect(), start[1..].to_vec(), end].concat());
        let application = Application {
            convention,
            frame_addresses: [&before, &after]
                .map(|blocks| frame::partly_followed(blocks, 4, false, &[])),
            ..framed_unfollowed(before, after)
        };
        (
            check(&application, 50_000_000, 1_000_000_000) == Verdict::Proved,
            assumed(&application).contains(&Assumption::UnaddressedSaves),
        )
    };
    let saved = |register: RegisterIndex| store(plus(4, 8), r(register));
    let read = || vec![assign(0, frame_load(8))];
    for set in [false, true] {
        assert_eq!(
            checked(Convention::SysV, vec![saved(5)], vec![], set),
            (true, true)
        );
        assert!(!checked(Convention::SysV, vec![saved(5)], read(), set).0);
        // Swift's context and Go's goroutine may be stored for the callee to read, as may
        // what the function was passed.
        assert!(!checked(Convention::SysV, vec![saved(13)], vec![], set).0);
        assert!(!checked(Convention::GoAmd64, vec![saved(14)], vec![], set).0);
        assert!(!checked(Convention::SysV, vec![saved(7)], vec![], set).0);
    }
    // Another store may be to the slot.
    let other = store(plus(4, 12), r(7));
    let start = vec![saved(5), other];
    assert!(!checked(Convention::SysV, start, vec![], true).0);
}

#[test]
fn bytes_of_a_frame_that_differ_where_no_address_handed_out_is_used_again_are_left() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The rewrite sets a register besides leaving the store out, so that the walk over
    // removed statements alone does not take it.
    let checked = |end: Vec<Stmt>| {
        let function = |first: Stmt| {
            let start = vec![first, store(r(9), plus(4, 16))];
            in_frame([start, end.clone()].concat())
        };
        let before = function(store(plus(4, 8), r(1)));
        let after = function(assign(11, Expr::number(0)));
        let application = Application {
            frame_addresses: [&before, &after]
                .map(|blocks| frame::partly_followed(blocks, 4, false, &[])),
            ..framed_unfollowed(before, after)
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(Vec::new()), Verdict::Proved);
    let used = checked(vec![call()]);
    assert!(matches!(used, Verdict::Unsure { .. }), "{used:?}");
}

#[test]
fn a_chain_of_products_whose_operands_are_written_otherwise_is_proved_in_steps() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A 64-bit value in r1:r0 times the inverse of three, as 32-bit code makes it of the
    // remainder it took: the original puts the constant together from its halves.
    let word = |expr: Expr| Expr::unfolded(BinOp::And, expr, Expr::number(0xffff_ffff));
    let low = |index: RegisterIndex| Expr::reg(index, 32);
    let mul = |a: Expr, b: Expr| Expr::unfolded(BinOp::Mul, a, b);
    let add = |a: Expr, b: Expr| Expr::unfolded(BinOp::Add, a, b);
    let sub = |a: Expr, b: Expr| Expr::unfolded(BinOp::Sub, a, b);
    let high = |expr: Expr| Expr::unfolded(BinOp::Shr, expr, Expr::number(32));
    let function = |inverse: Expr, wide: &dyn Fn(RegisterIndex) -> Expr, whole: bool| {
        let upper = add(low(2), mul(low(1), inverse.clone()));
        let upper = if whole { upper } else { word(upper) };
        vec![block(
            0,
            vec![
                assign(14, word(add(wide(0), wide(1)))),
                assign(20, mul(wide(14), inverse.clone())),
                assign(2, word(high(r(20)))),
                assign(
                    2,
                    word(sub(
                        wide(14),
                        Expr::unfolded(BinOp::Shr, low(2), Expr::number(1)),
                    )),
                ),
                assign(2, word(sub(wide(0), wide(2)))),
                assign(20, mul(wide(2), inverse)),
                assign(0, word(r(20))),
                assign(14, word(high(r(20)))),
                assign(
                    2,
                    word(add(low(14), mul(low(2), Expr::number(0xaaaa_aaaa)))),
                ),
                assign(1, upper),
                ret(Expr::unfolded(
                    BinOp::Or,
                    wide(0),
                    Expr::unfolded(
                        BinOp::Shl,
                        if whole { r(1) } else { wide(1) },
                        Expr::number(32),
                    ),
                )),
            ],
        )]
    };
    let halves = Expr::unfolded(
        BinOp::Or,
        Expr::unfolded(BinOp::And, Expr::number(0xaaab), Expr::number(0xffff)),
        Expr::number(0xaaaa_0000),
    );
    let before = function(halves, &|index| word(low(index)), false);
    for whole in [false, true] {
        let checked = |inverse: u64| {
            let after = function(Expr::number(inverse), &low, whole);
            check(&application(before.clone(), after), 20_000_000, 20_000_000)
        };
        assert_eq!(checked(0xaaaa_aaab), Verdict::Proved, "{whole}");
        assert_ne!(checked(0xaaaa_aaa9), Verdict::Proved, "{whole}");
    }
}

#[test]
fn a_product_by_a_power_of_two_written_as_a_shift_is_the_product() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let mut solver = Solver::start().expect("z3");
    for (bits, product) in [
        (
            64,
            "(bvmul (bvadd a (bvmul b (_ bv8 64))) (_ bv4294967296 64))",
        ),
        (32, "(bvmul a (_ bv2 32))"),
        (64, "(bvmul a (_ bv6 64))"),
        (64, "(bvmul a (_ bv0 64))"),
        (64, "(bvmul a (bvadd b (_ bv4 64)))"),
    ] {
        let shifted = super::abstraction::shifting(product);
        let query = format!(
            "(set-option :produce-models true)\n(declare-const a (_ BitVec {bits}))\n\
             (declare-const b (_ BitVec {bits}))\n(assert (distinct {product} {shifted}))\n"
        );
        assert!(
            matches!(
                solver.answer(&query, 50_000_000, Strategy::WordLevel, &[]),
                Reply::Unsat
            ),
            "{product}: {shifted}"
        );
    }
}

#[test]
fn an_undefined_value_a_statement_hands_on_is_compared_as_an_assigned_one() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let undefined = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    let low = |upper: Expr| {
        Expr::unfolded(
            BinOp::Or,
            Expr::unfolded(BinOp::And, upper, Expr::number(!0xff)),
            Expr::number(1),
        )
    };
    let checked = |before: Vec<Stmt>, after: Vec<Stmt>| {
        check(
            &application(vec![block(0, before)], vec![block(0, after)]),
            50_000_000,
            1_000_000_000,
        )
    };
    let stored = |addr: Expr, value: Expr| vec![store(addr, value), ret(Expr::number(0))];
    let at = || Expr::number(0x4000);
    let copied = |value: Expr| {
        vec![
            assign(2, plus(1, 8)),
            store(r(2), value),
            ret(Expr::number(0)),
        ]
    };
    assert_eq!(
        checked(
            copied(low(undefined())),
            stored(plus(1, 8), low(undefined()))
        ),
        Verdict::Proved
    );
    let elsewhere = checked(
        copied(low(undefined())),
        stored(plus(1, 16), low(undefined())),
    );
    assert!(matches!(elsewhere, Verdict::Unsure { .. }), "{elsewhere:?}");
    // A value the function computes is no undefined one.
    assert!(not_proved(&checked(
        stored(at(), low(r(2))),
        stored(at(), low(undefined()))
    )));
    // What a call leaves in a register it changes is.
    let call = || call_of(Convention::SysV, Some(Vec::new()));
    let after_call = |value: Expr| [vec![call()], stored(at(), value)].concat();
    assert_eq!(
        checked(after_call(low(r(1))), after_call(low(undefined()))),
        Verdict::Proved
    );
    assert!(not_proved(&checked(
        after_call(low(r(3))),
        after_call(low(undefined()))
    )));
}

#[test]
fn a_removed_store_is_followed_past_atomic_accesses_elsewhere() {
    let wide = |addr: Expr, output: RegisterIndex, width: u8| {
        Stmt::machine(
            vlk_ir::ir::MachineInstruction::Atomic {
                op: vlk_ir::ir::AtomicOp::Add,
                width,
                ordering: vlk_ir::ir::Ordering::SeqCst,
            },
            vec![addr, Expr::number(1)],
            vec![vlk_ir::ir::RegRef::new(output, width * 8)],
        )
    };
    let atomic = |addr: Expr, output: RegisterIndex| wide(addr, output, 4);
    let checked = |between: Stmt| {
        let kept = vec![assign(3, plus(1, 1)), between];
        let around = [
            vec![store(plus(4, 8), r(3))],
            kept.clone(),
            vec![assign(3, frame_load(8))],
        ];
        let (before, after) = (in_frame(around.concat()), in_frame(kept));
        let application = Application {
            frame_addresses: [&before, &after]
                .map(|blocks| frame::partly_followed(blocks, 4, false, &[])),
            ..framed_unfollowed(before, after)
        };
        super::dead_stores::check(&application)
    };
    let dropped = || Some(Ok(BTreeSet::from([Assumption::PlainLoads])));
    assert_eq!(checked(atomic(r(1), 0)), dropped());
    assert_eq!(checked(atomic(Expr::number(0x5000), 0)), dropped());
    // An instruction given an address of the frame may keep it.
    for past in [16, 4, 1] {
        assert_eq!(
            checked(atomic(plus(4, past), 0)),
            Some(Ok(BTreeSet::from([
                Assumption::PlainLoads,
                Assumption::UnaddressedSaves
            ]))),
            "at {past}"
        );
    }
    for (past, width) in [(8, 4), (12, 4), (4, 8), (1, 8), (0, 16)] {
        assert_eq!(
            checked(wide(plus(4, past), 0, width)),
            Some(Err("a removed store is read")),
            "{width} bytes at {past}"
        );
    }
    let cleared = Stmt::machine(
        vlk_ir::ir::MachineInstruction::ArmCacheZero,
        vec![r(1)],
        Vec::new(),
    );
    assert_eq!(
        checked(cleared),
        Some(Err(
            "a removed statement is followed by one that may read anything"
        ))
    );
}

#[test]
fn a_masked_access_is_the_same_on_both_sides_and_changes_only_what_it_reaches() {
    use vlk_ir::ir::MachineInstruction::{LoadLanes, StoreLanes};
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let stored = |lanes: u8, mask: u64| {
        Stmt::machine(
            StoreLanes { lanes, bits: 32 },
            vec![r(1), Expr::number(mask), r(3), r(5)],
            Vec::new(),
        )
    };
    let loaded = Stmt::machine(
        LoadLanes { lanes: 2, bits: 32 },
        vec![r(1), r(3)],
        vec![RegRef::new(6, 64)],
    );
    let load = |past: i64| Expr::load(plus(1, past), 8);
    // The load taken before the access, or after it.
    let moved = |access: [Stmt; 2], past: i64| {
        let [old, new] = access;
        let before = vec![assign(2, load(past)), old, ret(r(2))];
        let after = vec![new, assign(2, load(past)), ret(r(2))];
        let application = application(vec![block(0, before)], vec![block(0, after)]);
        check(&application, 50_000_000, 1_000_000_000)
    };
    let twice = |access: Stmt| [access.clone(), access];
    assert_eq!(moved(twice(loaded), 0), Verdict::Proved);
    for past in [-8, 16] {
        assert_eq!(moved(twice(stored(4, 5)), past), Verdict::Proved, "{past}");
    }
    for past in [-4, 0, 12] {
        assert!(not_proved(&moved(twice(stored(4, 5)), past)), "{past}");
    }
    assert!(not_proved(&moved([stored(4, 5), stored(4, 7)], 16)));
    assert!(matches!(
        moved([stored(4, 5), stored(3, 5)], 16),
        Verdict::Unchecked(_)
    ));
}

#[test]
fn a_call_may_be_marked_as_passing_more_than_it_names_and_not_unmarked() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let call = |args: Option<Vec<Expr>>, undecided: bool| {
        let mut call = call_of(Convention::SysV, args);
        call.call_mut().unwrap().undecided = undecided;
        vec![block(0, vec![call, ret(r(0))])]
    };
    let verdict = |before, after| check(&application(before, after), 50_000_000, 1_000_000_000);
    let named = |register: RegisterIndex| Some(vec![r(register)]);
    let first = Convention::SysV.arguments()[0];
    assert_eq!(
        verdict(call(None, false), call(named(first), true)),
        Verdict::Proved
    );
    assert_eq!(
        verdict(call(named(first), false), call(named(first), true)),
        Verdict::Proved
    );
    assert_eq!(
        verdict(call(None, false), call(None, true)),
        Verdict::Proved
    );
    assert!(not_proved(&verdict(
        call(None, false),
        call(named(first + 1), true)
    )));
    assert!(matches!(
        verdict(call(named(first), true), call(named(first), false)),
        Verdict::Unchecked(_)
    ));
}

#[test]
fn a_call_of_unknown_arguments_takes_no_saved_register_on_an_assumption() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let unknown = |pushed: u64, bytes: Option<u32>| {
        let mut call = call_of(Convention::SysV, None);
        if let Some(Call {
            pushed_args,
            argument_bytes,
            ..
        }) = call.call_mut()
        {
            (*pushed_args, *argument_bytes) = (pushed, bytes);
        }
        call
    };
    let slot = || plus(4, 8);
    let named = std::cell::RefCell::new(BTreeSet::new());
    let checked = |convention, before: Vec<Block>, after: Vec<Block>| {
        let application = Application {
            convention,
            ..framed(before, after)
        };
        let mut assumed = assumed(&application);
        assumed.retain(|assumption| {
            matches!(
                assumption,
                Assumption::UnpassedSaves
                    | Assumption::UnpassedFramePointer
                    | Assumption::UnpassedReturnAddress
            )
        });
        let verdict = check(&application, 50_000_000, 1_000_000_000);
        named.replace(assumed.clone());
        (verdict == Verdict::Proved, !assumed.is_empty())
    };
    let saving = |convention, register: RegisterIndex, between: Vec<Stmt>| {
        let kept = [vec![assign(register, plus(1, 1))], between].concat();
        let around = [
            vec![store(slot(), r(register))],
            kept.clone(),
            vec![assign(register, frame_load(8))],
        ];
        checked(convention, in_frame(around.concat()), in_frame(kept))
    };
    let plain = || vec![unknown(0, None)];
    assert_eq!(saving(Convention::SysV, 3, plain()), (true, true));
    assert_eq!(named.take(), BTreeSet::from([Assumption::UnpassedSaves]));
    assert_eq!(saving(Convention::SysV, 3, vec![call()]), (true, false));
    // Nor are they where the call may pass more than it lists.
    let mut more = call();
    if let StmtKind::Call(call) = &mut more.kind {
        call.undecided = true;
    }
    assert_eq!(
        saving(Convention::SysV, 3, vec![more.clone()]),
        (true, true)
    );
    assert_eq!(named.take(), BTreeSet::from([Assumption::UnpassedSaves]));
    let passing = |stored: bool| {
        let word = stored.then(|| store(slot(), r(1)));
        in_frame(word.into_iter().chain([more.clone()]).collect())
    };
    assert_eq!(
        checked(Convention::SysV, passing(true), passing(false)),
        (false, false)
    );

    // What lies below the stack pointer is no argument.
    let below = |stored: bool| {
        let word = stored.then(|| store(plus(4, -8), r(1)));
        in_frame(word.into_iter().chain([unknown(0, None)]).collect())
    };
    assert_eq!(
        checked(Convention::SysV, below(true), below(false)),
        (true, false)
    );

    // Neither the return address nor Go's frame pointer carries an argument.
    for (convention, register, what) in [
        (Convention::Aapcs64, 30, Assumption::UnpassedReturnAddress),
        (Convention::GoArm64, 30, Assumption::UnpassedReturnAddress),
        (
            Convention::Lp64,
            vlk_arch::arch::riscv64::RA,
            Assumption::UnpassedReturnAddress,
        ),
        (Convention::GoAmd64, 5, Assumption::UnpassedFramePointer),
        (Convention::GoAbi0, 5, Assumption::UnpassedFramePointer),
        (Convention::GoArm64, 29, Assumption::UnpassedFramePointer),
    ] {
        assert_eq!(
            saving(convention, register, plain()),
            (true, true),
            "{convention:?} r{register}"
        );
        assert_eq!(named.take(), BTreeSet::from([what]));
        let read = [vec![assign(1, frame_load(8))], plain()].concat();
        assert!(!saving(convention, register, read).0);
        let changed = [vec![store(slot(), r(1))], plain()].concat();
        assert!(!saving(convention, register, changed).1);
    }

    // The caller's global pointer is no argument either, also where the function ends with
    // its own in the register.
    let own = |saved: bool| {
        let save = saved.then(|| store(slot(), r(27)));
        let own = [assign(27, Expr::address(0x38340))];
        in_frame(save.into_iter().chain(own).chain(plain()).collect())
    };
    assert_eq!(
        checked(Convention::N64, own(true), own(false)),
        (true, true)
    );
    assert!(!checked(Convention::Lp64, own(true), own(false)).0);

    // Swift passes values in some registers the convention keeps. A slot such a register is
    // reloaded from past the call is none a callee is passed, as it may write those.
    for (convention, register, reloaded) in [
        (Convention::SysV, 12, (false, false)),
        (Convention::SysV, 13, (false, false)),
        (Convention::Aapcs64, 20, (false, false)),
        (Convention::Aapcs64, 21, (false, false)),
        (Convention::SysV, 3, (true, true)),
    ] {
        assert_eq!(saving(convention, register, plain()), (true, true));
        let stored = [vec![store(slot(), r(register))], plain()].concat();
        assert_eq!(
            checked(convention, in_frame(stored), in_frame(plain())),
            reloaded,
            "{convention:?} r{register}"
        );
    }
    // Registers that may carry something in, and conventions that keep none.
    for (convention, register) in [
        (Convention::SysV, 7),
        (Convention::GoAmd64, 3),
        (Convention::GoAmd64, 14),
        (Convention::GoArm64, 28),
    ] {
        assert_eq!(
            saving(convention, register, plain()),
            (false, false),
            "{convention:?} r{register}"
        );
    }

    // The slot holds something else at the call.
    for other in [store(slot(), r(1)), store_of(plus(4, 12), r(1), 4)] {
        let written = [vec![other], plain()].concat();
        let (_, assumed) = saving(Convention::SysV, 3, written);
        assert!(!assumed);
    }
    let late = |saved: bool| {
        let mut stmts = vec![assign(3, plus(1, 1))];
        if saved {
            stmts.push(store(slot(), r(3)));
        }
        stmts.extend(plain());
        if saved {
            stmts.push(assign(3, frame_load(8)));
        }
        in_frame(stmts)
    };
    assert_eq!(
        checked(Convention::SysV, late(true), late(false)),
        (false, false)
    );

    // One of two returns has no reload.
    let returning = |saved: bool, reloads: bool| {
        let leave = |reload: bool| {
            let reload = reload.then(|| assign(3, frame_load(8)));
            let rest = [assign(4, plus(4, 32)), ret(r(0))];
            reload.into_iter().chain(rest).collect::<Vec<_>>()
        };
        let mut first = vec![assign(4, plus(4, -32))];
        first.extend(saved.then(|| store(slot(), r(3))));
        first.push(assign(3, plus(1, 1)));
        first.extend(plain());
        first.push(when(Cond::Eq, r(0), 0, 0x20));
        vec![
            block(0, first),
            block(0x10, leave(saved)),
            block(0x20, leave(saved && reloads)),
        ]
    };
    let ways = |reloads| {
        checked(
            Convention::SysV,
            returning(true, reloads),
            returning(false, reloads),
        )
    };
    assert_eq!(ways(true), (true, true));
    assert_eq!(ways(false), (false, false));

    // What the call says of its stack arguments decides alone.
    let told = |pushed, bytes| {
        let call = unknown(pushed, bytes);
        saving(Convention::SysV, 3, vec![call])
    };
    assert_eq!(told(0, Some(0)), (true, false));
    assert_eq!(told(0, Some(8)), (false, false));
    assert_eq!(told(16, None), (false, false));
}

#[test]
fn a_mask_on_a_whole_lane_is_compared_on_both_sides() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let lanes = |a: Expr, b: Expr| Expr::Apply {
        op: vlk_ir::ir::Operation::Lanes(vlk_ir::ir::LaneOp::Add, 64),
        args: Box::new([a, b]),
    };
    let mask = |e: Expr| Expr::unfolded(BinOp::And, e, Expr::number(0x0101_0101_0101_0101));
    let shifted = |index| Expr::unfolded(BinOp::Shr, r(index), Expr::number(6));
    let before = vec![block(
        0,
        vec![
            assign(2, shifted(0)),
            assign(3, shifted(1)),
            assign(0, lanes(mask(r(2)), mask(r(3)))),
            ret(r(0)),
        ],
    )];
    let after = vec![block(
        0,
        vec![
            assign(0, lanes(mask(shifted(0)), mask(shifted(1)))),
            ret(r(0)),
        ],
    )];
    let verdict = check(&followed(before, after), 50_000_000, 1_000_000_000);
    assert_eq!(verdict, Verdict::Proved);
}

#[test]
fn a_changed_mask_on_a_whole_lane_is_not_proved() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let function = |mask: u64| {
        let masked = Expr::unfolded(BinOp::And, r(0), Expr::number(mask));
        let sum = Expr::Apply {
            op: vlk_ir::ir::Operation::Lanes(vlk_ir::ir::LaneOp::Add, 64),
            args: Box::new([masked, r(1)]),
        };
        vec![block(0, vec![assign(0, sum), ret(r(0))])]
    };
    let verdict = check(
        &followed(
            function(0x0101_0101_0101_0101),
            function(0x0303_0303_0303_0303),
        ),
        50_000_000,
        1_000_000_000,
    );
    assert!(matches!(verdict, Verdict::NotProved { .. }), "{verdict:?}");
}

#[test]
fn a_push_of_a_register_entering_with_nothing_may_go_whatever_reads_its_slot() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // push rax: rax (0) takes no argument, and a call of unknown arguments may read
    // the slot as its first stack argument.
    let unknown = || call_of(Convention::SysV, None);
    let function = |pushed: bool, body: Vec<Stmt>| {
        let mut all = vec![assign(4, plus(4, -8))];
        if pushed {
            all.push(store(r(4), r(0)));
        }
        all.extend(body);
        all.push(assign(4, plus(4, 8)));
        all.push(ret(r(1)));
        vec![block(0x1000, all)]
    };
    let checked = |body: Vec<Stmt>| {
        check(
            &framed_unfollowed(function(true, body.clone()), function(false, body)),
            50_000_000,
            1_000_000_000,
        )
    };
    let cleared = vec![assign(0, Expr::number(0)), unknown()];
    assert_eq!(checked(cleared.clone()), Verdict::Proved);
    let pushed = framed_unfollowed(function(true, cleared.clone()), function(false, cleared));
    assert!(assumed(&pushed).contains(&Assumption::MeaninglessScratch));
    let kept = framed_unfollowed(function(true, vec![]), function(true, vec![]));
    assert!(!assumed(&kept).contains(&Assumption::MeaninglessScratch));
    // rax read again, here by the call, holds what the slot held.
    assert_eq!(
        checked(vec![unknown()]),
        Verdict::Unchecked("a removed store is followed by a call of unknown arguments")
    );
    // rdi (7) takes an argument.
    let argument = |pushed: bool| {
        let mut all = vec![assign(4, plus(4, -8))];
        if pushed {
            all.push(store(r(4), r(7)));
        }
        all.extend([
            assign(7, Expr::number(0)),
            unknown(),
            assign(4, plus(4, 8)),
            ret(r(1)),
        ]);
        vec![block(0x1000, all)]
    };
    assert_eq!(
        check(
            &framed_unfollowed(argument(true), argument(false)),
            50_000_000,
            1_000_000_000
        ),
        Verdict::Unchecked("a removed store is followed by a call of unknown arguments")
    );
}

#[test]
fn a_split_variable_is_the_variable() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let function = |names: [RegisterIndex; 3]| {
        vec![
            block(0, vec![assign(names[0], r(0)), br(1)]),
            block(1, vec![assign(names[1], plus(names[0], 1)), br(2)]),
            block(
                2,
                vec![
                    assign(
                        names[2],
                        Expr::unfolded(BinOp::Mul, r(names[1]), Expr::number(2)),
                    ),
                    ret(r(names[2])),
                ],
            ),
        ]
    };
    let split = application(function([1, 1, 1]), function([10, 11, 12]));
    assert_eq!(check(&split, 50_000_000, 1_000_000_000), Verdict::Proved);
}

#[test]
fn a_long_function_with_a_split_variable_is_checked() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    const BLOCKS: RegisterIndex = 400;
    let function = |name: &dyn Fn(RegisterIndex) -> RegisterIndex,
                    step: &dyn Fn(RegisterIndex) -> i64|
     -> Vec<Block> {
        let mut blocks = vec![block(0, vec![assign(name(0), r(0)), br(1)])];
        for at in 1..BLOCKS {
            blocks.push(block(
                u64::from(at),
                vec![
                    assign(name(at), plus(name(at - 1), step(at))),
                    br(u64::from(at) + 1),
                ],
            ));
        }
        blocks.push(block(u64::from(BLOCKS), vec![ret(r(name(BLOCKS - 1)))]));
        blocks
    };
    let split = application(function(&|_| 1, &|_| 1), function(&|at| 100 + at, &|_| 1));
    assert_eq!(check(&split, 50_000_000, 1_000_000_000), Verdict::Proved);
    // One step changed halfway.
    let wrong = application(
        function(&|_| 1, &|_| 1),
        function(&|at| 100 + at, &|at| if at == BLOCKS / 2 { 2 } else { 1 }),
    );
    let verdict = check(&wrong, 50_000_000, 1_000_000_000);
    assert!(matches!(verdict, Verdict::NotProved { .. }), "{verdict:?}");
}

#[test]
fn a_removed_store_is_followed_into_the_landing_pads_its_calls_unwind_into() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let mut call = call_of(Convention::SysV, Some(Vec::new()));
    if let Stmt {
        at,
        kind: StmtKind::Call(_),
    } = &mut call
    {
        *at = Some(0x10);
    }
    let function = |stored: bool, before_call: Vec<Stmt>, pad: Vec<Stmt>| {
        let mut entry = vec![assign(4, plus(4, -16))];
        if stored {
            entry.push(store(plus(4, 8), r(1)));
        }
        entry.extend(before_call);
        entry.extend([call.clone(), assign(4, plus(4, 16)), ret(r(0))]);
        let mut pad = pad;
        pad.extend([assign(4, plus(4, 16)), ret(r(0))]);
        vec![block(0, entry), block(0x40, pad)]
    };
    let checked = |before_call: Vec<Stmt>, pad: Vec<Stmt>| {
        let mut application = framed_unfollowed(
            function(true, before_call.clone(), pad.clone()),
            function(false, before_call, pad),
        );
        application.landing_pads = vec![(0x40, vec![(0, 0x20)])];
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(
        checked(vec![], vec![assign(0, Expr::number(0))]),
        Verdict::Proved
    );
    let read = Verdict::Unchecked("a removed store is read");
    assert_eq!(checked(vec![], vec![assign(0, frame_load(8))]), read);
    // rbx (3) keeps the frame address the unwinding restores.
    let through_rbx = Expr::load(plus(3, 8), 8);
    assert_eq!(
        checked(vec![assign(3, r(4))], vec![assign(0, through_rbx)]),
        read
    );
}

#[test]
fn a_save_may_go_from_a_frame_that_escapes_where_the_landing_pads_leave_its_slot() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let mut call = call_of(Convention::SysV, Some(vec![plus(4, 16)]));
    if let Stmt {
        at,
        kind: StmtKind::Call(_),
    } = &mut call
    {
        *at = Some(0x10);
    }
    let (saved, reload) = (store(plus(4, 8), r(3)), assign(3, frame_load(8)));
    let body = assign(3, plus(1, 1));
    let leave = || vec![assign(4, plus(4, 32)), ret(r(0))];
    let checked = |before: Vec<Block>| {
        let mut after = before.clone();
        for block in &mut after {
            block.stmts.retain(|stmt| *stmt != saved && *stmt != reload);
        }
        let mut application = framed_unfollowed(before, after);
        application.landing_pads = vec![(0x40, vec![(0, 0x20)])];
        let verdict = check(&application, 50_000_000, 1_000_000_000);
        (
            verdict,
            assumed(&application).contains(&Assumption::UnaddressedSaves),
        )
    };
    let entered = |stmts: Vec<Stmt>| [vec![assign(4, plus(4, -32))], stmts].concat();
    let unwinding = |pad: Vec<Stmt>| {
        let entry = vec![saved.clone(), body.clone(), call.clone(), reload.clone()];
        vec![
            block(0, [entered(entry), leave()].concat()),
            block(0x40, [pad, vec![reload.clone()], leave()].concat()),
        ]
    };
    assert_eq!(
        checked(unwinding(vec![assign(0, Expr::number(0))])),
        (Verdict::Proved, true)
    );
    assert_eq!(
        checked(unwinding(vec![assign(0, frame_load(8))])).0,
        Verdict::Unchecked("a removed store is read")
    );
    // The landing pad writes the register before it is stored, so that the store is no save.
    let store_after_pad = |stmts: Vec<Stmt>| {
        vec![
            block(0, entered(vec![call.clone()])),
            block(0x20, [stmts, leave()].concat()),
            block(0x40, vec![body.clone(), Stmt::branch(0x20)]),
        ]
    };
    assert_eq!(
        checked(store_after_pad(vec![saved.clone(), reload.clone()])).0,
        Verdict::Proved
    );
    let read = vec![saved.clone(), call.clone(), reload.clone()];
    assert_eq!(
        checked(store_after_pad(read)).0,
        Verdict::Unchecked(REACHED)
    );
}

#[test]
fn a_landing_pad_finds_the_removed_store_past_the_arguments_pushed_for_the_call() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The call pushed 8 bytes of arguments, which the landing pad is entered
    // without: its stack pointer is 8 above the one at the call, so its slot 0
    // is the call's slot 8.
    let mut call = call_of(Convention::SysV, Some(Vec::new()));
    call.at = Some(0x10);
    if let Some(call) = call.call_mut() {
        call.pushed_args = 8;
    }
    let function = |stored: bool, pad_read: i64| {
        let mut entry = vec![assign(4, plus(4, -16))];
        if stored {
            entry.push(store(plus(4, 8), r(1)));
        }
        entry.extend([call.clone(), assign(4, plus(4, 16)), ret(r(0))]);
        vec![
            block(0, entry),
            block(
                0x40,
                vec![
                    assign(0, frame_load(pad_read)),
                    assign(4, plus(4, 8)),
                    ret(r(0)),
                ],
            ),
        ]
    };
    let checked = |pad_read: i64| {
        let mut application =
            framed_unfollowed(function(true, pad_read), function(false, pad_read));
        application.landing_pads = vec![(0x40, vec![(0, 0x20)])];
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(0), Verdict::Unchecked("a removed store is read"));
    assert_eq!(checked(-8), Verdict::Proved);
}

#[test]
fn a_scratch_register_holding_a_frame_address_is_not_read_in_a_landing_pad() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The callee leaves rsi (6) alone, so it still holds the frame address after a
    // normal return; unwinding gives no such promise for a register the caller does
    // not keep.
    let mut call = call_of(Convention::SysV, Some(Vec::new()));
    call.at = Some(0x10);
    if let Some(call) = call.call_mut() {
        call.clobbers = Some(vlk_types::types::Registers::default());
    }
    let through_rsi = Expr::load(plus(6, 8), 8);
    let function = |stored: bool| {
        let mut entry = vec![assign(4, plus(4, -16))];
        if stored {
            entry.push(store(plus(4, 8), r(1)));
        }
        entry.extend([
            assign(6, r(4)),
            call.clone(),
            assign(4, plus(4, 16)),
            ret(r(0)),
        ]);
        vec![
            block(0, entry),
            block(
                0x40,
                vec![
                    assign(0, through_rsi.clone()),
                    assign(4, plus(4, 16)),
                    ret(r(0)),
                ],
            ),
        ]
    };
    let mut application = framed_unfollowed(function(true), function(false));
    application.landing_pads = vec![(0x40, vec![(0, 0x20)])];
    assert!(matches!(
        check(&application, 50_000_000, 1_000_000_000),
        Verdict::Unchecked(_)
    ));
}

/// Block 0 sets r6 to r1 and returns 0 unless r1 is `value`, which no run from a start state
/// of `samples` chooses; the loop after it steps r2 by `step` and returns `result`.
fn entered_for_one_value(value: u64, step: Expr, result: Expr) -> Vec<Block> {
    vec![
        block(
            0,
            vec![
                assign(6, r(1)),
                Stmt::brif(Cond::Ne, r(1), Expr::number(value), 0x30),
            ],
        ),
        block(
            0x10,
            vec![
                assign(2, step),
                assign(4, plus(4, -1)),
                Stmt::brif(Cond::Ne, r(4), Expr::number(0), 0x10),
            ],
        ),
        block(0x20, vec![ret(Expr::unfolded(BinOp::Add, r(2), result))]),
        block(0x30, vec![ret(Expr::number(0))]),
    ]
}

#[test]
fn a_difference_only_past_a_branch_no_run_takes_is_refused() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    const VALUE: u64 = 0x1234_5678_9abc;
    let checked = |step: Expr, result: Expr| {
        verdict(
            entered_for_one_value(VALUE, plus(2, 1), r(6)),
            entered_for_one_value(VALUE, step, result),
        )
    };
    let same = Expr::unfolded(BinOp::Sub, r(2), Expr::number(u64::MAX));
    assert_eq!(checked(same.clone(), r(6)), Verdict::Proved);
    assert!(not_proved(&checked(plus(2, 2), r(6))));
    assert_eq!(checked(same.clone(), Expr::number(VALUE)), Verdict::Proved);
    assert!(not_proved(&checked(same, Expr::number(VALUE + 1))));
}

#[test]
fn a_bound_computed_from_a_dead_copy_is_the_trip_count() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The end of a pointer walk is computed from r10, a 32-bit copy of r3, and the
    // rewritten loop counts to a bound computed from r3: no block enters with r10 to be
    // read, yet the two bounds agree only as r10 holds the low half of r3.
    let exit = |lhs: Expr, rhs: Expr| Stmt::brif(Cond::Ne, lhs, rhs, 2);
    let low = |value: Expr| Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    };
    let shifted = |by: u64| Expr::unfolded(BinOp::Shl, low(Expr::reg(10, 32)), Expr::number(by));
    let entry = vec![
        Stmt::assign(RegRef::new(10, 32), r(3)),
        assign(11, plus(2, 16)),
        assign(
            12,
            Expr::unfolded(
                BinOp::Add,
                r(11),
                Expr::unfolded(BinOp::Add, shifted(4), shifted(3)),
            ),
        ),
        assign(13, Expr::number(0)),
    ];
    let function = |entry: Vec<Stmt>, element: Expr, step: Stmt, exit: Stmt| {
        vec![
            block(0, vec![Stmt::brif(Cond::Le, r(3), Expr::number(0), 4)]),
            block(1, entry),
            block(
                2,
                vec![
                    assign(13, Expr::unfolded(BinOp::Add, r(13), load_of(element, 8))),
                    step,
                    exit,
                ],
            ),
            block(3, vec![ret(r(13))]),
            block(4, vec![ret(Expr::number(0))]),
        ]
    };
    let before = function(
        entry.clone(),
        r(11),
        assign(11, plus(11, 24)),
        exit(r(11), r(12)),
    );
    let counted = |less: u64| {
        let count = Expr::unfolded(
            BinOp::Add,
            Expr::unfolded(
                BinOp::And,
                Expr::unfolded(
                    BinOp::Sub,
                    low(Expr::unfolded(BinOp::And, r(3), Expr::number(0xffff_ffff))),
                    Expr::number(less),
                ),
                Expr::number((1 << 61) - 1),
            ),
            Expr::number(1),
        );
        let element = Expr::unfolded(
            BinOp::Add,
            Expr::unfolded(
                BinOp::Add,
                r(2),
                Expr::unfolded(BinOp::Mul, r(14), Expr::number(24)),
            ),
            Expr::number(16),
        );
        let after = function(
            [entry.clone(), vec![assign(14, Expr::number(0))]].concat(),
            element,
            assign(14, plus(14, 1)),
            exit(r(14), count),
        );
        verdict(before.clone(), after)
    };
    assert_eq!(counted(1), Verdict::Proved);
    let wrong = counted(2);
    assert!(not_proved(&wrong), "{wrong:?}");
}

#[test]
fn an_operation_computed_again_in_a_later_block_is_the_value_kept() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let crc = |value: Expr| {
        Expr::apply(
            vlk_ir::ir::Operation::Crc32 {
                castagnoli: true,
                bits: 32,
            },
            vec![r(2), value],
        )
    };
    let sum = |value: Expr| Expr::unfolded(BinOp::Add, value, Expr::number(3));
    let checked = |again: &dyn Fn(Expr) -> Expr, first: &dyn Fn(Expr) -> Expr| {
        let side = |last: Expr| {
            vec![
                block(0, vec![assign(5, first(r(1))), br(1)]),
                block(1, vec![ret(last)]),
            ]
        };
        verdict(side(r(5)), side(again(r(1))))
    };
    assert_eq!(checked(&sum, &sum), Verdict::Proved);
    assert_eq!(checked(&crc, &crc), Verdict::Proved);
    assert!(not_proved(&checked(&crc, &sum)));
}

#[test]
fn a_state_with_a_value_an_unmodeled_operation_does_not_give_refutes_nothing() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let returned = |crc: Expr| {
        verdict(
            vec![block(0, vec![ret(crc)])],
            vec![block(0, vec![ret(Expr::number(0))])],
        )
    };
    let crc = |value: Expr| Expr::Apply {
        op: vlk_ir::ir::Operation::Crc32 {
            castagnoli: true,
            bits: 32,
        },
        args: Box::new([Expr::number(0), value]),
    };
    // The checksum of zeros is zero, which the check does not know.
    assert!(matches!(
        returned(crc(Expr::number(0))),
        Verdict::Unsure { .. }
    ));
    assert!(not_proved(&returned(crc(Expr::number(1)))));
    assert!(not_proved(&returned(crc(crc(Expr::number(1))))));
}

#[test]
fn an_unmodeled_operation_reads_its_arguments_as_far_as_it_is_wide() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let returned = |value: Expr| {
        let crc = Expr::apply(
            vlk_ir::ir::Operation::Crc32 {
                castagnoli: true,
                bits: 8,
            },
            vec![r(1), value],
        );
        vec![block(0, vec![ret(crc)])]
    };
    let masked = |mask: u64| Expr::unfolded(BinOp::And, r(2), Expr::number(mask));
    assert_eq!(
        verdict(returned(masked(0xff)), returned(r(2))),
        Verdict::Proved
    );
    assert!(not_proved(&verdict(returned(masked(0x7f)), returned(r(2)))));
}

/// On a target with 32-bit pointers, addresses that differ by a multiple of 2^32 are of one
/// byte, whether the query compares them or their constants do.
#[test]
fn addresses_wrap_at_the_pointer_width() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let low = |expr: Expr| Expr::unfolded(BinOp::And, expr, Expr::number(0xffff_ffff));
    let checked = |narrow: bool, stores: &[Stmt], loaded: Expr, returned: Expr| {
        let side = |value: Expr| {
            let mut stmts = stores.to_vec();
            stmts.push(ret(value));
            vec![block(0, stmts)]
        };
        let mut application = application(side(loaded), side(returned));
        application.narrow_stack = narrow.then_some(13);
        check(&application, 50_000_000, 1_000_000_000)
    };
    let word = |index| Expr::reg(index, 32);
    let load = |addr: Expr, width| Expr::load(addr, width);

    let pair = [
        store_of(r(0), word(1), 4),
        store_of(low(plus(0, 4)), word(2), 4),
    ];
    let whole = || {
        Expr::unfolded(
            BinOp::Or,
            Expr::unfolded(BinOp::Shl, word(2), Expr::number(32)),
            word(1),
        )
    };
    assert_eq!(
        checked(true, &pair, load(r(0), 8), whole()),
        Verdict::Proved
    );
    assert!(not_proved(&checked(false, &pair, load(r(0), 8), whole())));

    // The second store writes over the first only where 2^32 is one turn.
    let turn = [store(r(0), r(1)), store(plus(0, 1 << 32), r(2))];
    assert_eq!(checked(true, &turn, load(r(0), 8), r(2)), Verdict::Proved);
    assert!(not_proved(&checked(true, &turn, load(r(0), 8), r(1))));
    assert_eq!(checked(false, &turn, load(r(0), 8), r(1)), Verdict::Proved);
    assert!(not_proved(&checked(false, &turn, load(r(0), 8), r(2))));

    // The same through a register the query knows only to be some address.
    let other = [store(r(0), r(1)), store(r(3), r(2))];
    let met = |high: u64| {
        select(
            Cond::Eq,
            r(3),
            Expr::unfolded(BinOp::Xor, r(0), Expr::number(high)),
            r(2),
            load(r(0), 8),
        )
    };
    assert_eq!(
        checked(true, &other, load(r(0), 8), met(1 << 32)),
        Verdict::Proved
    );
    assert!(not_proved(&checked(
        false,
        &other,
        load(r(0), 8),
        met(1 << 32)
    )));
    assert!(not_proved(&checked(
        true,
        &other,
        load(r(0), 8),
        met(1 << 31)
    )));

    // A word stored two bytes past another shares two bytes with it, also where the end of
    // the address space lies between them.
    let bits = |expr: Expr, mask| Expr::unfolded(BinOp::And, expr, Expr::number(mask));
    let across = [assign(5, load(low(r(0)), 4)), store_of(low(r(3)), r(2), 4)];
    let joined = || {
        Expr::unfolded(
            BinOp::Or,
            bits(r(5), 0xffff),
            Expr::unfolded(BinOp::Shl, bits(r(2), 0xffff), Expr::number(16)),
        )
    };
    let shared = |past_the_end: Expr| {
        let ending = select(Cond::Cc, low(r(3)), Expr::number(2), past_the_end, joined());
        select(
            Cond::Eq,
            low(r(3)),
            low(plus(0, 2)),
            ending,
            load(low(r(0)), 4),
        )
    };
    assert_eq!(
        checked(true, &across, load(low(r(0)), 4), shared(joined())),
        Verdict::Proved
    );
    let verdict = checked(true, &across, load(low(r(0)), 4), shared(r(5)));
    assert!(not_proved(&verdict), "{verdict:?}");

    // Stores a whole turn apart keep their order.
    let swapped = |narrow: bool| {
        let stores = [store(r(0), r(1)), store(plus(0, 1 << 32), r(2))];
        let [first, second] = stores.clone();
        let mut application = application(
            vec![block(0, vec![first, second, ret(Expr::number(0))])],
            vec![block(
                0,
                stores
                    .into_iter()
                    .rev()
                    .chain([ret(Expr::number(0))])
                    .collect(),
            )],
        );
        application.narrow_stack = narrow.then_some(13);
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(swapped(false), Verdict::Proved);
    assert!(not_proved(&swapped(true)));
}

/// One store in place of narrower ones side by side is checked as those, in either byte
/// order, where it stands.
#[test]
fn a_store_that_joins_narrower_ones_is_checked_as_those() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let checked = |old: Vec<Stmt>, new: Vec<Stmt>, big_endian: bool| {
        let side = |mut stmts: Vec<Stmt>| {
            if !matches!(
                stmts.last(),
                Some(Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                })
            ) {
                stmts.push(ret(Expr::number(0)));
            }
            vec![block(0, stmts)]
        };
        let mut application = application(side(old), side(new));
        application.big_endian = big_endian;
        check(&application, 50_000_000, 1_000_000_000)
    };
    let load = |addr: Expr, width| Expr::load(addr, width);
    let part = |value: Expr, shift| Expr::unfolded(BinOp::Shr, value, Expr::number(shift));
    for big_endian in [false, true] {
        // The shift of the part of a value `whole` bytes wide that lies at `offset`.
        let shift = |offset: u8, width: u8, whole: u8| {
            8 * u64::from(if big_endian {
                whole - width - offset
            } else {
                offset
            })
        };
        for (whole, parts) in [
            (8, vec![(0, 4), (4, 4)]),
            (8, vec![(4, 4), (0, 4)]),
            (4, vec![(0, 2), (2, 2)]),
            (8, vec![(4, 2), (0, 4), (6, 2)]),
        ] {
            let stores = |value: &dyn Fn() -> Expr, moved: u64| -> Vec<Stmt> {
                parts
                    .iter()
                    .map(|&(offset, width)| {
                        store_of(
                            plus(0, i64::from(offset)),
                            part(value(), shift(offset, width, whole) ^ moved),
                            width,
                        )
                    })
                    .collect()
            };
            let joined = vec![store_of(r(0), r(1), whole)];
            assert_eq!(
                checked(stores(&|| r(1), 0), joined.clone(), big_endian),
                Verdict::Proved,
                "{parts:?}"
            );
            assert!(
                not_proved(&checked(stores(&|| r(1), 8), joined, big_endian)),
                "{parts:?}"
            );
        }

        // The joined store's value reads what the store writes.
        let next = || Expr::unfolded(BinOp::Add, load(r(0), 8), Expr::number(1));
        let words = |value: Expr| {
            [
                store_of(plus(0, 4), part(value.clone(), shift(4, 4, 8)), 4),
                store_of(r(0), part(value, shift(0, 4, 8)), 4),
            ]
        };
        let [high, low] = words(r(2));
        assert_eq!(
            checked(
                vec![assign(2, next()), high.clone(), low.clone()],
                vec![store(r(0), next())],
                big_endian
            ),
            Verdict::Proved
        );
        // Read again after the low half of the sum was written, the high half may be another.
        let [past, at] = words(next());
        let low_first = if big_endian { [past, at] } else { [at, past] };
        assert!(not_proved(&checked(
            low_first.into(),
            vec![store(r(0), next())],
            big_endian
        )));

        // A load between the two stores reads what the joined one has not written yet,
        // unless it reads other bytes.
        let around = |addr: i64| {
            let read = assign(3, load(plus(0, addr), 4));
            checked(
                vec![high.clone(), read.clone(), low.clone(), ret(r(3))],
                vec![store(r(0), r(2)), read, ret(r(3))],
                big_endian,
            )
        };
        assert!(not_proved(&around(0)));
        assert_eq!(around(4), Verdict::Proved);
        assert_eq!(around(8), Verdict::Proved);

        // A store to other bytes between them stays, wherever it stands.
        let between = store_of(plus(0, 8), r(4), 4);
        assert_eq!(
            checked(
                vec![high.clone(), between.clone(), low.clone()],
                vec![store(r(0), r(2)), between],
                big_endian
            ),
            Verdict::Proved
        );
    }

    // The second word's address through a register and a mask, which an address space of
    // 32 bits alone makes the one past the first.
    let masked = |narrow: bool| {
        let word = |index| Expr::reg(index, 32);
        let mut application = application(
            vec![block(
                0,
                vec![
                    assign(
                        5,
                        Expr::unfolded(BinOp::And, plus(0, 4), Expr::number(0xffff_ffff)),
                    ),
                    store_of(r(0), word(1), 4),
                    store_of(r(5), word(2), 4),
                    ret(Expr::number(0)),
                ],
            )],
            vec![block(
                0,
                vec![
                    store(
                        r(0),
                        Expr::unfolded(
                            BinOp::Or,
                            Expr::unfolded(BinOp::Shl, word(2), Expr::number(32)),
                            word(1),
                        ),
                    ),
                    ret(Expr::number(0)),
                ],
            )],
        );
        application.stack_entries.0 = 13;
        application.narrow_stack = narrow.then_some(13);
        application
    };
    assert_eq!(
        check(&masked(true), 50_000_000, 1_000_000_000),
        Verdict::Proved
    );
    // With wider pointers the second word may lie 2^32 below the end of the first.
    assert!(refuted(&masked(false)));
}

/// A call may lose an output on the rewritten side when nothing there reads its register
/// afterwards.
#[test]
fn an_output_a_call_loses_is_read_by_nothing_after_it() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let called = |registers: &[RegisterIndex]| {
        let mut call = call();
        if let Some(Call { outputs, .. }) = call.call_mut() {
            *outputs = registers
                .iter()
                .map(|&register| vlk_ir::ir::CallOutput {
                    register,
                    dest: RegRef::new(register, 64),
                })
                .collect();
        }
        call
    };
    let checked = |kept: &[RegisterIndex], after_call: Vec<Stmt>, next: Vec<Stmt>| {
        let side = |registers: &[RegisterIndex]| {
            let mut first = vec![called(registers)];
            first.extend(after_call.clone());
            first.push(br(1));
            vec![block(0, first), block(1, next.clone())]
        };
        check(
            &application(side(&[0, 2]), side(kept)),
            50_000_000,
            1_000_000_000,
        )
    };
    let unread = || (Vec::new(), vec![ret(r(0))]);
    let (after, next) = unread();
    assert_eq!(checked(&[0], after, next), Verdict::Proved);
    // Read in the same block, in the next, by a callee that may take any argument, and
    // only past being written again.
    let wrong = checked(&[0], vec![assign(0, r(2))], vec![ret(r(0))]);
    assert!(not_proved(&wrong), "{wrong:?}");
    let wrong = checked(&[0], Vec::new(), vec![ret(r(2))]);
    assert!(not_proved(&wrong), "{wrong:?}");
    let unnamed = call_of(Convention::SysV, None);
    let wrong = checked(&[0], vec![unnamed], vec![ret(Expr::number(0))]);
    assert!(not_proved(&wrong), "{wrong:?}");
    assert_eq!(
        checked(&[0], vec![assign(2, r(0))], vec![ret(r(2))]),
        Verdict::Proved
    );
    // The other output of the call is not the one it lost.
    let (after, next) = unread();
    let wrong = checked(&[2], after, next);
    assert!(not_proved(&wrong), "{wrong:?}");

    // The register does not hold what it did before the call either: the callee may change
    // it whether or not anything takes what it leaves.
    let saved = |registers: &[RegisterIndex], returned: RegisterIndex| {
        let stmts = vec![assign(9, r(2)), called(registers), ret(r(returned))];
        vec![block(0, stmts)]
    };
    let wrong = check(
        &application(saved(&[0, 2], 9), saved(&[0], 2)),
        50_000_000,
        1_000_000_000,
    );
    assert!(not_proved(&wrong), "{wrong:?}");
    assert_eq!(
        check(
            &application(saved(&[0, 2], 9), saved(&[0], 9)),
            50_000_000,
            1_000_000_000,
        ),
        Verdict::Proved
    );

    // A rewritten call takes no output the original's does not.
    let gained = check(
        &application(
            vec![block(0, vec![called(&[0]), ret(r(0))])],
            vec![block(0, vec![called(&[0, 2]), ret(r(0))])],
        ),
        50_000_000,
        1_000_000_000,
    );
    assert!(matches!(gained, Verdict::Unchecked(_)), "{gained:?}");
}

/// An output in a register the callee leaves alone is what that register held before the
/// call, on both sides, whether or not the rewritten call names it.
#[test]
fn a_lost_output_the_callee_preserves_is_what_its_register_held() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let checked = |clobbers: &[RegisterIndex], returned: Expr| {
        let side = |registers: &[(RegisterIndex, RegisterIndex)], value: Expr| {
            let mut stmt = call();
            if let Some(Call {
                outputs,
                clobbers: changed,
                ..
            }) = stmt.call_mut()
            {
                *changed = Some(clobbers.iter().copied().collect());
                *outputs = registers
                    .iter()
                    .map(|&(register, dest)| vlk_ir::ir::CallOutput {
                        register,
                        dest: RegRef::new(dest, 64),
                    })
                    .collect();
            }
            vec![block(0, vec![assign(9, r(2)), stmt, ret(value)])]
        };
        check(
            &application(side(&[(0, 0), (2, 5)], r(5)), side(&[(0, 0)], returned)),
            50_000_000,
            1_000_000_000,
        )
    };
    for held in [r(2), r(9)] {
        assert_eq!(checked(&[0, 1], held.clone()), Verdict::Proved);
        let changed = checked(&[0, 1, 2], held);
        assert!(not_proved(&changed), "{changed:?}");
    }
    for other in [r(0), r(1), r(5)] {
        let wrong = checked(&[0, 1], other);
        assert!(not_proved(&wrong), "{wrong:?}");
    }
}

/// Checks the application with the replies and hints `kept` holds, and tells how many
/// queries it asked z3.
fn checked_keeping(application: &Application, kept: &std::sync::Arc<Kept>) -> (Verdict, usize) {
    let replies: std::sync::Arc<dyn super::super::Replies> = kept.clone();
    let limits = (50_000_000, 1_000_000_000);
    let Check { verdict, stats, .. } =
        check_measured(application, limits.0, limits.1, None, Some(&replies));
    (verdict, stats.queries.iter().sum())
}

#[test]
fn a_hint_chooses_what_is_tried_first_and_never_the_verdict() {
    if !vlk_smt::smt::z3_available("kept hints") {
        return;
    }
    const VALUE: u64 = 0x1234_5678_9abc;
    let step = Expr::unfolded(BinOp::Sub, r(2), Expr::number(u64::MAX));
    let rewritten = |step: Expr, result: Expr| {
        application(
            entered_for_one_value(VALUE, plus(2, 1), r(6)),
            entered_for_one_value(VALUE, step, result),
        )
    };
    let right = rewritten(step.clone(), Expr::number(VALUE));
    let kept = std::sync::Arc::new(Kept::default());
    let (verdict, without) = checked_keeping(&right, &kept);
    assert_eq!(verdict, Verdict::Proved);
    let hint = kept.recall(&hints::key(&right)).expect("a hint");
    let hinted = |application: &Application, hint: &str| {
        let kept = std::sync::Arc::new(Kept::default());
        kept.keep(&hints::key(application), hint);
        checked_keeping(application, &kept)
    };
    let (verdict, with) = hinted(&right, &hint);
    assert_eq!(verdict, Verdict::Proved);
    assert!(
        with < without,
        "{with} queries with the hint, {without} without"
    );
    let every = |application: &Application| {
        let candidates = candidates(application);
        let all = vec![(0..candidates.len()).collect(); application.before.len()];
        format!("0 {}", hints::written(&candidates, &all))
    };
    let (names, blocks) = hint.rsplit_once(' ').expect("a block of the hint");
    let stale = {
        let mut parts: Vec<&str> = hint.split(' ').collect();
        let names = vec!["00000000"; parts[1].split(',').count()].join(",");
        parts[1] = &names;
        parts.join(" ")
    };
    let wrong = [
        every(&right),
        hint.replace('1', "0"),
        format!("{names} {}", blocks.replace('1', "0")),
        names.to_owned(),
        // Of a block more, of names no equation has now, in a model it was not proved in,
        // cut short, and no hint at all.
        format!("{hint} 1"),
        stale,
        hint.replacen('0', "2", 1),
        hint[..hint.len() / 2].to_owned(),
        "unsat".to_owned(),
        String::new(),
    ];
    for hint in &wrong {
        assert_eq!(hinted(&right, hint).0, Verdict::Proved, "{hint}");
    }
    // Neither the hint of the right rewrite nor any other proves a wrong one.
    for wrong_rewrite in [
        rewritten(plus(2, 2), Expr::number(VALUE)),
        rewritten(step, Expr::number(VALUE + 1)),
    ] {
        for hint in wrong.iter().chain([&hint, &every(&wrong_rewrite)]) {
            let (verdict, _) = hinted(&wrong_rewrite, hint);
            assert!(not_proved(&verdict), "{hint}: {verdict:?}");
        }
    }
}

/// What else a check reads changes while the equations that prove it stay, and one site may
/// rewrite a function several times.
#[test]
fn a_changed_application_is_tried_with_the_last_hint_of_its_place() {
    if !vlk_smt::smt::z3_available("kept hints") {
        return;
    }
    const VALUE: u64 = 0x1234_5678_9abc;
    let step = Expr::unfolded(BinOp::Sub, r(2), Expr::number(u64::MAX));
    let rewritten = |value: u64, result: u64| {
        application(
            entered_for_one_value(value, plus(2, 1), r(6)),
            entered_for_one_value(value, step.clone(), Expr::number(result)),
        )
    };
    let first = rewritten(VALUE, VALUE);
    let next = Application {
        index: super::super::ApplicationKey {
            index: first.index.index + 1,
            ..first.index
        },
        ..rewritten(VALUE + 5, VALUE + 5)
    };
    let changed = Application {
        narrow_registers: [9].into(),
        ..first.clone()
    };
    assert_ne!(first.key(), changed.key());
    let kept = std::sync::Arc::new(Kept::default());
    for application in [&first, &next] {
        assert_eq!(checked_keeping(application, &kept).0, Verdict::Proved);
    }
    let hints_of = |application: &Application| {
        let again = std::sync::Arc::new(Kept::default());
        let keys = [&first, &next].map(|kept| (hints::key(kept), hints::places(kept)));
        for key in keys
            .iter()
            .flat_map(|(key, places)| places.iter().chain([key]))
        {
            again.keep(key, &kept.recall(key).expect("a hint"));
        }
        let (verdict, queries) = checked_keeping(application, &again);
        (verdict, queries, again)
    };
    let (_, without) = checked_keeping(&changed, &std::sync::Arc::default());
    let (verdict, with, again) = hints_of(&changed);
    assert_eq!(verdict, Verdict::Proved);
    assert!(
        with < without,
        "{with} queries with the hint, {without} without"
    );
    assert!(again.recall(&hints::key(&changed)).is_some());
    let (verdict, ..) = hints_of(&rewritten(VALUE, VALUE + 1));
    assert!(not_proved(&verdict), "{verdict:?}");
}

/// A check whose every reply is kept asks for nothing the run that kept them did not.
#[test]
fn a_check_repeats_the_run_whose_replies_are_kept() {
    if !vlk_smt::smt::z3_available("kept replies") {
        return;
    }
    let step = Expr::unfolded(BinOp::Sub, r(2), Expr::number(u64::MAX));
    let application = application(
        entered_for_one_value(7 << 40, plus(2, 1), r(6)),
        entered_for_one_value(7 << 40, step, Expr::number(7 << 40)),
    );
    let kept = std::sync::Arc::new(Kept::default());
    let (verdict, first) = checked_keeping(&application, &kept);
    assert_eq!(verdict, Verdict::Proved);
    let mut replies = kept.0.lock().expect("kept replies").clone();
    let models = replies
        .values()
        .filter(|reply| reply.starts_with("(("))
        .count();
    assert!(models > 0, "a check that goes on from a model");
    let hint = hints::key(&application);
    replies.remove(&hint).expect("a hint");
    let asked: BTreeSet<_> = replies.keys().copied().collect();
    let again = std::sync::Arc::new(Kept(std::sync::Mutex::new(replies)));
    let (verdict, second) = checked_keeping(&application, &again);
    assert_eq!((verdict, second), (Verdict::Proved, first));
    let more: Vec<_> = again
        .0
        .lock()
        .expect("kept replies")
        .keys()
        .filter(|&key| !asked.contains(key) && *key != hint)
        .copied()
        .collect();
    assert!(more.is_empty(), "{} more requests", more.len());
}

#[test]
fn an_application_proved_in_a_later_model_is_tried_in_it_first() {
    if !vlk_smt::smt::z3_available("kept hints") {
        return;
    }
    // A slot of a private frame read back past a call, or kept in a register instead, and
    // between them a loop that no sample enters, so that its equations take rounds to find.
    const VALUE: u64 = 0x1234_5678_9abc;
    let looped = |saved: Vec<Stmt>, [step, known, result]: [Expr; 3]| {
        let past = |target, lhs, value| Stmt::brif(Cond::Ne, lhs, Expr::number(value), target);
        let mut first = vec![assign(4, plus(4, -32))];
        first.extend(saved);
        first.extend([call(), assign(6, r(1)), past(0x30, r(1), VALUE)]);
        vec![
            block(0, first),
            block(
                0x10,
                vec![assign(2, step), assign(7, plus(7, -1)), past(0x10, r(7), 0)],
            ),
            block(
                0x20,
                vec![ret(Expr::unfolded(
                    BinOp::Add,
                    Expr::unfolded(BinOp::Add, r(2), known),
                    result,
                ))],
            ),
            block(0x30, vec![ret(Expr::number(0))]),
        ]
    };
    let framed = |result: Expr| {
        let before = looped(
            vec![store(plus(4, 8), r(3))],
            [plus(2, 1), r(6), load_of(plus(4, 8), 8)],
        );
        let after = looped(
            Vec::new(),
            [
                Expr::unfolded(BinOp::Sub, r(2), Expr::number(u64::MAX)),
                Expr::number(VALUE),
                result,
            ],
        );
        let frames = Frames {
            before: stack_offsets(&before, 4, &[]).expect("the original's stack pointer"),
            after: stack_offsets(&after, 4, &[]).expect("the rewritten stack pointer"),
        };
        Application {
            private_frame: private_frame(&before, &[], 4),
            frames: Some(frames),
            ..followed(before, after)
        }
    };
    let right = framed(r(3));
    let kept = std::sync::Arc::new(Kept::default());
    let (verdict, without) = checked_keeping(&right, &kept);
    assert_eq!(verdict, Verdict::Proved);
    let hint = kept.recall(&hints::key(&right)).expect("a hint");
    assert!(!hint.starts_with('0'), "{hint}");
    let again = std::sync::Arc::new(Kept::default());
    again.keep(&hints::key(&right), &hint);
    let (verdict, with) = checked_keeping(&right, &again);
    assert_eq!(verdict, Verdict::Proved);
    assert!(
        with < without,
        "{with} queries with the hint, {without} without"
    );
    let wrong = framed(plus(3, 1));
    let forged = std::sync::Arc::new(Kept::default());
    forged.keep(&hints::key(&wrong), &hint);
    let (verdict, _) = checked_keeping(&wrong, &forged);
    assert!(!matches!(verdict, Verdict::Proved), "{verdict:?}");
}

#[test]
fn an_entry_alignment_the_convention_does_not_promise_is_counted() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    use vlk_types::types::{Convention, EntryAlignment};
    let counted = |convention, alignment: Option<(u64, u64)>| {
        let blocks = vec![block(0, vec![ret(r(4))])];
        let application = Application {
            convention,
            entry_alignment: alignment
                .map(|(residue, modulus)| (4, EntryAlignment { residue, modulus })),
            ..application(blocks.clone(), blocks)
        };
        assumed(&application).contains(&Assumption::AnyAlignment)
    };
    assert!(counted(Convention::Cdecl, Some((12, 16))));
    assert!(!counted(Convention::Cdecl, Some((0, 4))));
    assert!(!counted(Convention::Cdecl, None));
    assert!(!counted(Convention::SysV, Some((8, 16))));
    assert!(!counted(Convention::SysV, Some((0, 16))));
}

#[test]
fn a_register_that_does_not_come_back_is_compared_at_the_return() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let function = |register: RegisterIndex, value: Expr| {
        vec![block(0, vec![assign(register, value), ret(r(0))])]
    };
    let checked = |register: RegisterIndex, compared, after: Vec<Block>| {
        let application = Application {
            compared: BTreeMap::from([(register, (64, compared))]),
            ..application(function(register, plus(1, 8)), after)
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    for register in [3, 4] {
        let kept = checked(register, Compared::Changed, function(register, plus(1, 8)));
        assert_eq!(kept, Verdict::Proved);
        let dropped = checked(register, Compared::Changed, vec![block(0, vec![ret(r(0))])]);
        assert!(not_proved(&dropped), "{dropped:?}");
        let unfollowed = checked(
            register,
            Compared::Unfollowed,
            vec![block(0, vec![ret(r(0))])],
        );
        assert!(
            matches!(unfollowed, Verdict::Unsure { .. }),
            "{unfollowed:?}"
        );
    }
}

#[test]
fn a_narrower_result_is_right_where_it_extends_to_the_whole_or_no_caller_reads_more() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let low = |value: Expr| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let checked = |value: Expr, signed: bool, declared: bool, read: Option<u32>| {
        let blocks = vec![block(0, vec![ret(value)])];
        let application = Application {
            returned: Some(32),
            narrowed: Some(Narrowed {
                bits: 64,
                signed,
                declared,
                read,
            }),
            ..application(blocks.clone(), blocks)
        };
        let check = check_measured(&application, 50_000_000, 1_000_000_000, None, None);
        (check.verdict, check.assumed.into_iter().collect::<Vec<_>>())
    };
    let proved = |assumed: &[Assumption]| (Verdict::Proved, assumed.to_vec());
    assert_eq!(checked(low(r(1)), false, false, Some(64)), proved(&[]));
    let extended = Expr::SignExtend {
        value: Box::new(r(1)),
        width: 4,
    };
    assert_eq!(checked(extended, true, false, Some(64)), proved(&[]));
    assert!(not_proved(&checked(r(1), false, false, Some(64)).0));
    assert!(not_proved(&checked(low(r(1)), true, false, Some(33)).0));
    assert_eq!(
        checked(r(1), false, false, Some(32)),
        proved(&[Assumption::UnreadResult])
    );
    assert_eq!(
        checked(r(1), false, false, None),
        proved(&[Assumption::UnseenCallers])
    );
    assert_eq!(checked(r(1), false, true, Some(64)), proved(&[]));

    let void = |value: Expr, read: Option<u32>| {
        let blocks = vec![block(0, vec![ret(value)])];
        let application = Application {
            returned: None,
            narrowed: Some(Narrowed {
                bits: 64,
                signed: false,
                declared: false,
                read,
            }),
            ..application(blocks.clone(), blocks)
        };
        let check = check_measured(&application, 50_000_000, 1_000_000_000, None, None);
        (check.verdict, check.assumed.into_iter().collect::<Vec<_>>())
    };
    assert!(not_proved(&void(r(0), Some(1)).0));
    assert_eq!(void(r(0), None), proved(&[Assumption::MeaninglessScratch]));
    assert_eq!(void(r(7), None), proved(&[Assumption::UnseenCallers]));
}

#[test]
fn a_variable_read_past_a_branch_without_its_assignment_is_refuted() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let [kept, moved] = [4360, 4358];
    let branch = Stmt::brif(Cond::Eq, r(0), Expr::number(4), 2);
    let passing = |register| call_of(Convention::SysV, Some(vec![r(register)]));
    let function = |entry: Vec<Stmt>, later| {
        vec![
            block(0, [entry, vec![branch.clone()]].concat()),
            block(1, vec![passing(later), ret(Expr::number(1))]),
            block(2, vec![ret(Expr::number(0))]),
        ]
    };
    let before = function(
        vec![assign(kept, r(7)), assign(moved, r(kept)), passing(kept)],
        moved,
    );
    let assigned = function(vec![assign(kept, r(7)), passing(kept)], kept);
    let unassigned = function(vec![passing(7)], kept);
    assert_eq!(verdict(before.clone(), assigned), Verdict::Proved);
    assert!(not_proved(&verdict(before, unassigned)));
}

/// Unoptimized code saves a parameter to its slot, sets the register for a call and reads the
/// parameter back. Nothing reads what the register was set to before that.
#[test]
fn a_register_saved_and_set_is_not_what_it_was_set_to_after_its_reload_goes() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    const RCX: RegisterIndex = 1;
    let saved = || store(plus(4, 8), r(RCX));
    let set = || assign(RCX, Expr::number(4));
    let reload = || assign(RCX, frame_load(8));
    let read = || assign(0, r(RCX));
    let before = || vec![saved(), set(), reload(), read()];
    assert!(refuted(&removing(before(), vec![set(), read()])));
    assert_eq!(removal(before(), vec![read()]), Verdict::Proved);

    let passing = || call_of(Convention::SysV, Some(vec![Expr::number(4)]));
    let around = || vec![saved(), set(), passing(), reload(), read()];
    assert!(not_proved(&removal(
        around(),
        vec![set(), passing(), read()]
    )));
    // The call may leave anything in the register.
    assert!(not_proved(&removal(around(), vec![passing(), read()])));
}

/// A second read of memory outside the frame may give a value that the original never saw,
/// where another thread writes there.
#[test]
fn a_read_whose_value_goes_where_nothing_reads_it_is_not_counted() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // A value kept in the frame or a register is read from memory again where it is used.
    let read = || load_of(r(7), 8);
    let checked = |kept: Stmt, held: Expr, again: Vec<Stmt>| {
        let function = |used: Expr| {
            let value = assign(0, Expr::unfolded(BinOp::Add, used, r(11)));
            in_frame([vec![kept.clone()], again.clone(), vec![value]].concat())
        };
        let application = Application {
            private_frame: Some(4),
            ..followed(function(held), function(read()))
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    for (kept, held) in [
        (store(plus(4, 8), read()), frame_load(8)),
        (assign(10, read()), r(10)),
    ] {
        assert_eq!(
            checked(kept.clone(), held.clone(), Vec::new()),
            Verdict::Proved
        );
        let used = vec![assign(11, held.clone())];
        assert!(not_proved(&checked(kept, held, used)));
    }
}

#[test]
fn a_place_read_through_a_reloaded_address_is_the_same_place() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    // The address is saved in the frame, and loaded again for the second read.
    let read = |register| load_of(r(register), 8);
    let sum = |a: Expr| assign(0, Expr::unfolded(BinOp::Add, r(5), a));
    let checked = |second: Expr| {
        let first = || assign(5, read(7));
        let before = vec![
            store(plus(4, 8), r(7)),
            first(),
            assign(8, frame_load(8)),
            sum(read(8)),
        ];
        let after = vec![assign(9, r(7)), first(), assign(8, r(9)), sum(second)];
        let application = Application {
            private_frame: Some(4),
            ..followed(in_frame(before), in_frame(after))
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(read(8)), Verdict::Proved);
    let twice = Expr::unfolded(
        BinOp::Or,
        read(8),
        Expr::unfolded(BinOp::And, read(8), Expr::number(0)),
    );
    assert!(not_proved(&checked(twice)));
}

#[test]
fn memory_outside_the_frame_is_not_read_more_often_on_a_path() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let read = || load_of(r(7), 8);
    let checked =
        |before, after| check(&framed_unfollowed(before, after), 50_000_000, 1_000_000_000);
    let branch = |target| Stmt::brif(Cond::Hi, r(5), Expr::number(3), target);
    // The index of a table is checked and then read again where it is used.
    let indexed = |used: Expr| {
        vec![
            block(0, vec![assign(5, read()), branch(2)]),
            block(1, vec![ret(used)]),
            block(2, vec![ret(Expr::number(0))]),
        ]
    };
    assert!(not_proved(&checked(indexed(r(5)), indexed(read()))));
    assert_eq!(checked(indexed(read()), indexed(r(5))), Verdict::Proved);

    // A read may move to where its value is used, and not to where the original has none.
    let on_a_side = |entry: Vec<Stmt>, used: Expr| {
        let on_flag = Stmt::brif(Cond::Eq, r(6), Expr::number(0), 2);
        vec![
            block(0, [entry, vec![on_flag]].concat()),
            block(1, vec![ret(used)]),
            block(2, vec![ret(Expr::number(0))]),
        ]
    };
    let early = || on_a_side(vec![assign(5, read())], r(5));
    let late = || on_a_side(Vec::new(), read());
    assert_eq!(checked(early(), late()), Verdict::Proved);
    assert!(not_proved(&checked(late(), early())));

    // Once before a loop, and once each time around it.
    let around = |entry: Vec<Stmt>, limit: Expr| {
        let again = Stmt::brif(Cond::Cc, r(6), limit, 1);
        vec![
            block(0, [entry, vec![br(1)]].concat()),
            block(1, vec![assign(6, plus(6, 1)), again]),
            block(2, vec![ret(r(6))]),
        ]
    };
    assert!(not_proved(&checked(
        around(vec![assign(5, read())], r(5)),
        around(Vec::new(), read())
    )));

    // One place read twice where the original read two, whatever registers name it.
    let element = |second: Expr, used: Expr| {
        vec![
            block(
                0,
                vec![
                    assign(8, plus(7, 0)),
                    assign(5, read()),
                    assign(6, load_of(second, 8)),
                    branch(2),
                ],
            ),
            // Both are read again, though the second counts for nothing.
            block(
                1,
                vec![ret(Expr::unfolded(
                    BinOp::Or,
                    used,
                    Expr::unfolded(BinOp::And, r(6), Expr::number(0)),
                ))],
            ),
            block(2, vec![ret(Expr::number(0))]),
        ]
    };
    let unread = || element(r(9), r(5));
    assert_eq!(checked(unread(), unread()), Verdict::Proved);
    assert!(matches!(
        checked(unread(), element(r(8), r(5))),
        Verdict::Unsure { .. }
    ));
    assert_eq!(
        checked(element(r(8), r(5)), element(r(8), r(6))),
        Verdict::Proved
    );
    // An address computed otherwise may be the same.
    let computed = || {
        let rounded = Expr::unfolded(BinOp::And, r(9), Expr::number(!7));
        element(rounded, r(5))
    };
    assert_eq!(checked(computed(), computed()), Verdict::Proved);
    assert!(matches!(
        checked(computed(), element(r(8), r(5))),
        Verdict::Unsure { .. }
    ));

    // A load split into its halves reads each byte once.
    let half = |offset| load_of(plus(7, offset), 4);
    let halves = Expr::unfolded(
        BinOp::Or,
        Expr::unfolded(BinOp::Shl, half(4), Expr::number(32)),
        half(0),
    );
    let returned = |value| vec![block(0, vec![ret(value)])];
    assert_eq!(checked(returned(read()), returned(halves)), Verdict::Proved);

    // Nothing else writes the function's own frame.
    let slot = || frame_load(8);
    let kept = |used: Expr| {
        in_frame(vec![
            store(plus(4, 8), r(7)),
            assign(5, slot()),
            assign(0, Expr::unfolded(BinOp::Add, r(5), used)),
        ])
    };
    assert_eq!(checked(kept(r(5)), kept(slot())), Verdict::Proved);
}

#[test]
fn a_read_before_a_loop_without_an_end_counts() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let read = || load_of(r(7), 8);
    let function = |second: Expr, stored: Expr| {
        vec![
            block(0, vec![assign(5, read()), assign(10, second), br(1)]),
            block(1, vec![store(r(8), stored), br(1)]),
        ]
    };
    let both = || Expr::unfolded(BinOp::Or, r(5), r(10));
    let once = || function(r(5), both());
    assert!(not_proved(&verdict(once(), function(read(), both()))));
    assert_eq!(verdict(once(), once()), Verdict::Proved);
    assert_eq!(verdict(function(read(), both()), once()), Verdict::Proved);
}

#[test]
fn a_place_the_original_does_not_read_is_not_read() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let read = |register| load_of(r(register), 8);
    let returned = |value| vec![block(0, vec![ret(value)])];
    // Bytes past those the original reads.
    let low = |value| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    assert!(not_proved(&verdict(
        returned(load_of(r(1), 4)),
        returned(low(read(1)))
    )));
    assert_eq!(
        verdict(returned(low(read(1))), returned(load_of(r(1), 4))),
        Verdict::Proved
    );
    // Another place whose value counts for nothing.
    let beside = |register| {
        let nothing = Expr::unfolded(BinOp::And, read(register), Expr::number(0));
        returned(Expr::unfolded(BinOp::Or, nothing, read(2)))
    };
    assert!(matches!(
        verdict(beside(1), beside(3)),
        Verdict::Unsure { .. }
    ));
    assert_eq!(verdict(beside(1), beside(1)), Verdict::Proved);
    // The same place, by another register that the function sets to it.
    let copied = vec![block(0, vec![assign(5, r(1)), ret(read(5))])];
    assert_eq!(verdict(copied, returned(read(1))), Verdict::Proved);
}

/// A narrow load has no bits for the mask to clear, and names one place with and without it.
#[test]
fn a_mask_that_clears_nothing_of_a_load_leaves_the_place_the_same() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let masked = |bits| Expr::unfolded(BinOp::And, r(5), Expr::number(bits));
    let function = |addr| {
        let sum = Expr::unfolded(BinOp::Add, r(6), load_of(r(5), 8));
        vec![block(
            0,
            vec![
                assign(5, load_of(r(7), 4)),
                assign(6, load_of(addr, 8)),
                ret(sum),
            ],
        )]
    };
    assert_eq!(
        verdict(function(masked(0xffff_ffff)), function(r(5))),
        Verdict::Proved
    );
    assert_ne!(
        verdict(function(masked(0xffff)), function(r(5))),
        Verdict::Proved
    );
}

/// Of two loads through a pointer that memory holds, the second reads another place where a
/// store between them may have changed the pointer.
#[test]
fn a_pointer_read_again_past_a_store_may_lead_elsewhere() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let pointer = || load_of(r(7), 8);
    let nothing = |value| Expr::unfolded(BinOp::And, value, Expr::number(0));
    let function = |second| {
        let sum = Expr::unfolded(
            BinOp::Or,
            Expr::unfolded(BinOp::Xor, r(6), r(9)),
            nothing(load_of(second, 8)),
        );
        vec![block(
            0,
            vec![
                assign(5, pointer()),
                assign(6, load_of(r(5), 8)),
                store(r(7), r(8)),
                assign(9, pointer()),
                ret(sum),
            ],
        )]
    };
    assert_eq!(verdict(function(r(9)), function(r(9))), Verdict::Proved);
    assert!(matches!(
        verdict(function(r(9)), function(r(5))),
        Verdict::Unsure { .. }
    ));
}

/// The value a slot of the frame gives back is the one stored there.
#[test]
fn a_place_read_through_a_slot_of_the_frame_is_the_same() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let function = |second: Expr| {
        let sum = Expr::unfolded(BinOp::Add, r(6), load_of(second, 8));
        in_frame(vec![
            store(plus(4, 8), r(7)),
            assign(6, load_of(r(7), 8)),
            assign(0, sum),
        ])
    };
    let checked = |before, after| check(&framed(before, after), 50_000_000, 1_000_000_000);
    let held = || function(r(7));
    let stored = || function(frame_load(8));
    assert_eq!(checked(stored(), held()), Verdict::Proved);
    assert_eq!(checked(held(), stored()), Verdict::Proved);
    assert!(not_proved(&checked(
        in_frame(vec![assign(0, load_of(r(7), 8))]),
        in_frame(vec![
            assign(6, load_of(r(7), 8)),
            assign(
                0,
                Expr::unfolded(
                    BinOp::Or,
                    r(6),
                    Expr::unfolded(BinOp::And, load_of(r(7), 8), r(6))
                )
            ),
        ])
    )));
}

/// However its address is cut to 32 bits, and where a loop copies a register to itself.
#[test]
fn a_place_is_the_same_however_its_address_is_written() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let low = |value| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let add = |value, by| Expr::unfolded(BinOp::Add, value, Expr::number(by));
    let twice = |second| {
        vec![block(
            0,
            vec![
                assign(5, load_of(low(plus(7, 16)), 8)),
                ret(Expr::unfolded(BinOp::Add, r(5), load_of(second, 8))),
            ],
        )]
    };
    let steps = || twice(low(add(low(plus(7, 12)), 4)));
    let sum = || twice(low(add(plus(7, 12), 4)));
    assert_eq!(verdict(steps(), sum()), Verdict::Proved);
    assert_eq!(verdict(sum(), steps()), Verdict::Proved);

    let around = |copied: bool| {
        let mut body = vec![assign(5, load_of(r(6), 8)), assign(9, load_of(r(6), 8))];
        if copied {
            body.push(assign(6, r(6)));
        }
        body.push(store(r(8), Expr::unfolded(BinOp::Add, r(5), r(9))));
        body.push(Stmt::branch_if(Cond::Eq, 64, r(5), Expr::number(0), 1));
        vec![
            block(0, vec![br(1)]),
            block(1, body),
            block(2, vec![ret(load_of(r(6), 8))]),
        ]
    };
    assert_eq!(verdict(around(true), around(false)), Verdict::Proved);
}

/// Whether a constant address is written out, added up or read from constant data.
#[test]
fn a_place_at_a_constant_is_the_same_however_it_is_computed() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let sum = |a: u64, b: u64| Expr::unfolded(BinOp::Add, Expr::number(a), Expr::number(b));
    let function = |first: Expr, second: Expr| {
        let read = Expr::unfolded(BinOp::Add, r(5), load_of(r(6), 8));
        vec![block(
            0,
            vec![
                assign(5, load_of(first, 8)),
                store(r(1), r(2)),
                assign(6, second),
                ret(read),
            ],
        )]
    };
    let data = || Expr::load(Expr::number(0x500), 4);
    let checked = |before, after| {
        let application = Application {
            constant_reads: (0x500..).zip(0x3000_u32.to_le_bytes()).collect(),
            ..application(before, after)
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    let written = || function(Expr::number(0x3000), Expr::number(0x3000));
    for second in [sum(0x1000, 0x2000), data()] {
        let computed = function(Expr::number(0x3000), second);
        assert_eq!(checked(computed, written()), Verdict::Proved);
    }
    let other = function(Expr::number(0x3000), Expr::number(0x3008));
    assert!(!matches!(checked(other, written()), Verdict::Proved));
}

#[test]
fn an_application_the_solver_does_not_model_is_refuted_where_it_reads_more_often() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let read = || load_of(r(7), 8);
    let checked = |second: Expr| {
        let function = |second| {
            let sum = Expr::unfolded(BinOp::Add, r(5), second);
            in_frame(vec![assign(5, read()), assign(0, sum)])
        };
        let application = Application {
            unmodeled: Some("a reason"),
            ..framed(function(r(5)), function(second))
        };
        check(&application, 50_000_000, 1_000_000_000)
    };
    assert_eq!(checked(plus(5, 0)), Verdict::Unchecked("a reason"));
    assert!(not_proved(&checked(read())));
}

#[test]
fn a_load_in_one_arm_of_a_select_is_read_on_that_path_alone() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let function = |stmts: Vec<Stmt>| vec![block(0, stmts)];
    let pick = |then, els| select(Cond::Eq, r(2), Expr::number(0), then, els);
    let (first, second) = (load_of(r(1), 8), load_of(plus(1, 0x100), 8));
    // Both loads before the choice, and one in each arm.
    let before = function(vec![
        assign(5, first.clone()),
        assign(6, second.clone()),
        ret(pick(r(5), r(6))),
    ]);
    let after = function(vec![ret(pick(first, second))]);
    assert_eq!(verdict(before.clone(), after.clone()), Verdict::Proved);
    assert!(!matches!(verdict(after, before), Verdict::Proved));
}

/// The masks of undefined bits are registers from 2^31 up. A register of the function there
/// would be taken for the mask of the one 2^31 below it, which both sides share.
#[test]
fn a_register_with_the_number_of_a_mask_leaves_the_function_unchecked() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let taken = (1 << 31) + 7;
    let undefined = || assign(7, Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()));
    let returned = |stmts: Vec<Stmt>, value| vec![block(0, [stmts, vec![ret(value)]].concat())];
    let plain = || returned(vec![undefined()], r(1));
    let reason = Verdict::Unchecked("a register whose number the check gives to a mask");
    assert_eq!(verdict(plain(), plain()), Verdict::Proved);
    for (before, after) in [
        (plain(), returned(vec![undefined()], r(taken))),
        (returned(vec![undefined()], r(taken)), plain()),
        (
            plain(),
            returned(vec![undefined(), assign(taken, r(2))], r(1)),
        ),
        (
            returned(vec![undefined(), assign(taken, r(2))], r(1)),
            plain(),
        ),
    ] {
        assert_eq!(verdict(before, after), reason);
    }
}

#[test]
fn a_wide_division_of_an_extended_dividend_is_the_narrow_one() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let sides = |signed: bool, remainder: bool, bits: u8, [high, low, divisor]: [Expr; 3]| {
        let op = match (signed, remainder) {
            (true, false) => BinOp::DivS,
            (true, true) => BinOp::ModS,
            (false, false) => BinOp::DivU,
            (false, true) => BinOp::ModU,
        };
        let wide = Expr::Apply {
            op: vlk_ir::ir::Operation::WideDivide {
                signed,
                remainder,
                bits,
            },
            args: Box::new([high, low.clone(), divisor.clone()]),
        };
        let narrow = Expr::op(op, bits, low, divisor);
        verdict(
            vec![block(0, vec![ret(wide)])],
            vec![block(0, vec![ret(narrow)])],
        )
    };
    for bits in [32, 64] {
        let signs = Expr::op(
            BinOp::Sar,
            bits,
            Expr::reg(0, bits),
            Expr::number(u64::from(bits) - 1),
        );
        // Numbers that show the difference, which a solver is slow to find itself.
        let [zeros, ones, three, minus_five] = [
            0,
            1,
            3,
            5u64.wrapping_neg() & vlk_ir::ir::semantics::mask(u32::from(bits)),
        ]
        .map(Expr::number);
        for remainder in [false, true] {
            assert_eq!(
                sides(true, remainder, bits, [signs.clone(), r(0), r(1)]),
                Verdict::Proved
            );
            assert_eq!(
                sides(false, remainder, bits, [zeros.clone(), r(0), r(1)]),
                Verdict::Proved
            );
            for (signed, high) in [(true, &zeros), (false, &ones)] {
                let operands = [high.clone(), minus_five.clone(), three.clone()];
                assert!(not_proved(&sides(signed, remainder, bits, operands)));
            }
        }
    }
}

#[test]
fn a_callee_that_takes_a_float_reads_the_low_half_of_its_register() {
    if !vlk_smt::smt::z3_available("product validation") {
        return;
    }
    let float = vlk_arch::arch::x86::XMM0;
    let low = |value| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let calling = |args| {
        let call = call_of(Convention::SysV, Some(args));
        vec![block(0, vec![call, ret(Expr::number(0))])]
    };
    let checked = |singles: &[(usize, RegisterIndex)], after: Vec<Expr>| {
        let application = Application {
            single_arguments: BTreeMap::from([(0x2000, singles.iter().copied().collect())]),
            ..application(calling(vec![r(7), r(float)]), calling(after))
        };
        let check = check_measured(&application, 50_000_000, 1_000_000_000, None, None);
        let single = check.assumed.contains(&Assumption::SingleArgument);
        (check.verdict, single)
    };
    let taken = [(1, float)];
    let halved = || vec![r(7), low(r(float))];
    assert_eq!(checked(&taken, halved()), (Verdict::Proved, true));
    assert!(not_proved(&checked(&[], halved()).0));
    for wrong in [
        vec![low(r(7)), r(float)],
        vec![
            r(7),
            Expr::unfolded(BinOp::And, r(float), Expr::number(0xffff)),
        ],
        vec![r(7), r(float + 2)],
    ] {
        assert!(not_proved(&checked(&taken, wrong).0));
    }
}
