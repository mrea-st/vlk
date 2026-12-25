use super::{fold_values_read_once, fold_values_read_once_except};
use crate::testing::assign;
use vlk_base::target::Isa;
use vlk_eval::eval::{self, Outcome, Setup};
use vlk_ir::ir::{
    BinOp, Block, Call, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE,
};
use vlk_types::types::{CType, Convention, DebugLocal, Param};

const V1: u16 = VARIABLE_BASE;
const V2: u16 = VARIABLE_BASE + 1;

fn load(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    }
}

fn call(args: Vec<Expr>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x1000),
            args: Some(args),
            outputs: vlk_ir::ir::fallback_call_outputs(
                Convention::SysV,
                vlk_base::target::Isa::X86_64,
                None,
            ),
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
        }),
    }
}

fn field(base: u16, offset: u64) -> Expr {
    load(Expr::bin(
        BinOp::Add,
        Expr::reg(base, 64),
        Expr::number(offset),
    ))
}

#[test]
fn allocated_frame_loads_cross_only_nonoverlapping_stores() {
    let slot = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(offset as u64));
    for (offset, bottom, moves) in [
        (-16, -64, true),
        (-28, -64, false),
        (-16, 0, false),
        (i64::MAX - 3, -64, false),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(V1, load(slot(-32))),
                Stmt::store(slot(offset), Expr::number(7), 8),
                Stmt::ret(Expr::reg(V1, 64)),
            ],
        );
        ir.frame.bottom = bottom;
        let before = ir.clone();
        super::fold(&mut ir, super::FrameLoads::Disjoint, &Default::default());
        assert_eq!(ir.code.blocks[0].stmts.len(), if moves { 2 } else { 3 });
        for value in [0, 1, 0x8000_0000_0000_0000, u64::MAX] {
            let registers = [(4, 0x1000)];
            let memory = [(0xfe0, value)];
            assert_eq!(
                run(&ir, &registers, &memory),
                run(&before, &registers, &memory)
            );
        }
    }
}

#[test]
fn allocated_frame_loads_stay_before_calls_and_atomics() {
    let address = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number((-32i64) as u64));
    for barrier in [
        call(Vec::new()),
        Stmt::machine(
            vlk_ir::ir::MachineInstruction::ArmBarrier { kind: 0, option: 0 },
            Vec::new(),
            Vec::new(),
        ),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(V1, load(address.clone())),
                barrier,
                Stmt::ret(Expr::reg(V1, 64)),
            ],
        );
        ir.frame.bottom = -64;
        assert!(super::frame_load_candidate(&ir).is_none());
    }
}

fn run(ir: &FunctionIr, registers: &[(u16, u64)], memory: &[(u64, u64)]) -> Outcome {
    let outcome = eval::run(
        ir,
        &Setup {
            seed: 0,
            convention: eval::Convention {
                arguments: &[7, 6],
                clobbered: &[],
            },
            registers,
            memory,
            step_limit: 64,
        },
    );
    assert!(matches!(&outcome, Outcome::Return { .. }), "{outcome:?}");
    outcome
}

fn ret(value: Expr) -> Stmt {
    Stmt::ret(value)
}

/// Inputs that point rdi and rsi at two words of memory.
const POINTERS: [(u16, u64); 2] = [(7, 0x3000_0000_2000), (6, 0x3000_0000_3000)];

/// A value read once moves into its reader, past what cannot change it and
/// no further.
#[test]
fn a_value_read_once_moves_only_past_what_cannot_change_it() {
    let sum = Expr::bin(BinOp::Add, Expr::reg(V2, 64), Expr::number(1));
    let rows = [
        (
            "two loads into the call that reads them",
            vec![
                assign(V1, field(7, 8)),
                assign(V2, field(7, 16)),
                call(vec![Expr::reg(V1, 64), Expr::reg(V2, 64)]),
                ret(Expr::number(0)),
            ],
            true,
        ),
        (
            "a load past a store",
            vec![
                assign(V1, field(7, 8)),
                Stmt::store(Expr::reg(6, 64), Expr::number(0), 8),
                ret(Expr::reg(V1, 64)),
            ],
            false,
        ),
        (
            "a load past a call",
            vec![
                assign(V1, field(7, 8)),
                call(vec![]),
                ret(Expr::reg(V1, 64)),
            ],
            false,
        ),
        (
            "a sum past a call",
            vec![
                assign(V1, sum.clone()),
                call(vec![]),
                ret(Expr::reg(V1, 64)),
            ],
            true,
        ),
        (
            "a sum past a write to what it reads",
            vec![
                assign(V1, sum),
                assign(V2, Expr::number(5)),
                ret(Expr::reg(V1, 64)),
            ],
            false,
        ),
        (
            "a division past a call",
            vec![
                assign(
                    V1,
                    Expr::bin(BinOp::DivU, Expr::number(9), Expr::reg(V2, 64)),
                ),
                call(vec![]),
                ret(Expr::reg(V1, 64)),
            ],
            false,
        ),
        (
            "a division by a number past a call",
            vec![
                assign(
                    V1,
                    Expr::bin(BinOp::DivU, Expr::reg(V2, 64), Expr::number(9)),
                ),
                call(vec![]),
                ret(Expr::reg(V1, 64)),
            ],
            true,
        ),
        (
            "a load read twice",
            vec![
                assign(V1, field(7, 8)),
                call(vec![Expr::reg(V1, 64), Expr::reg(V1, 64)]),
                ret(Expr::number(0)),
            ],
            false,
        ),
    ];
    for (name, stmts, moved) in rows {
        let before = FunctionIr::single_block(Isa::X86_64, stmts);
        let mut after = before.clone();
        fold_values_read_once(&mut after);
        let still = after.code.blocks[0]
            .stmts
            .iter()
            .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == V1));
        assert_eq!(!still, moved, "{name}: {}", after.render());
        let memory = [(0x3000_0000_2008, 0x1234), (0x3000_0000_3000, 5)];
        assert_eq!(
            run(&after, &POINTERS, &memory),
            run(&before, &POINTERS, &memory),
            "{name}"
        );
    }
}

/// `return cond ? 1 : 0` as a branch on the first statement's register.
fn branching(first: Stmt, cond: Cond, lhs: Expr, rhs: Expr) -> FunctionIr {
    let mut ir =
        FunctionIr::single_block(Isa::X86_64, vec![first, Stmt::brif(cond, lhs, rhs, 0x20)]);
    ir.code.blocks.extend([
        Block {
            start: 0x10,
            stmts: vec![ret(Expr::number(0))],
        },
        Block {
            start: 0x20,
            stmts: vec![ret(Expr::number(1))],
        },
    ]);
    ir
}

/// A folded value keeps the truncation of its assignment, the width its
/// reader read it at, and the width a signed operation or comparison acts at.
#[test]
fn a_folded_value_keeps_the_widths_its_assignment_and_readers_gave_it() {
    let address = 0x3000_0000_2000;
    let narrow = |value: Expr| {
        Stmt::assign(
            RegRef {
                index: V1,
                width: 32,
            },
            value,
        )
    };
    let load = |width: u8, signed: bool| Expr::Load {
        addr: Box::new(Expr::reg(7, 64)),
        width,
        signed,
    };
    let pointer_to = |signed| Param {
        index: 7,
        name: "p".to_owned(),
        ty: CType::pointer_to(CType::int(4, signed)),
    };
    let words = |values: &[u64]| -> Vec<Vec<(u64, u64)>> {
        values.iter().map(|word| vec![(address, *word)]).collect()
    };
    /// A name, the function, and its registers and memory words.
    type Row = (String, FunctionIr, Vec<(u16, u64)>, Vec<Vec<(u64, u64)>>);
    let mut rows: Vec<Row> = Vec::new();
    for signed in [false, true] {
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![narrow(load(4, signed)), ret(Expr::reg(V1, 64))],
        );
        ir.declaration.params = vec![pointer_to(signed)];
        rows.push((
            format!("a 4-byte load, signed {signed}, read at 64 bits"),
            ir,
            vec![(7, address)],
            words(&[
                0x1234_5678_0000_0000,
                0x1234_5678_7fff_ffff,
                0x1234_5678_8000_0080,
                0x1234_5678_ffff_ffff,
            ]),
        ));
    }
    rows.push((
        "a signed word assigned whole and read at 32 bits".into(),
        FunctionIr::single_block(
            Isa::X86_64,
            vec![assign(V1, load(4, true)), ret(Expr::reg(V1, 32))],
        ),
        vec![(7, address)],
        words(&[0x8000_0080]),
    ));
    rows.push((
        "a sum assigned whole and read at 32 bits".into(),
        FunctionIr::single_block(
            Isa::X86_64,
            vec![
                assign(
                    V1,
                    Expr::bin(BinOp::Add, Expr::reg(7, 32), Expr::reg(6, 32)),
                ),
                ret(Expr::reg(V1, 32)),
            ],
        ),
        vec![(7, 0x8000_0000), (6, 0x8000_0000)],
        Vec::new(),
    ));
    rows.push((
        "an arithmetic shift of a byte assigned at 32 bits".into(),
        FunctionIr::single_block(
            Isa::X86_64,
            vec![
                narrow(load(1, true)),
                ret(Expr::inferred(
                    BinOp::Sar,
                    Expr::reg(V1, 64),
                    Expr::number(1),
                )),
            ],
        ),
        vec![(7, address)],
        words(&[5, 0x85, 0xff]),
    ));
    for (cond, rhs) in [
        (Cond::Eq, 0xffff_ffff_ffff_ff85),
        (Cond::Ne, 0xffff_ffff_ffff_ff85),
        (Cond::Lt, 0),
        (Cond::Cs, 0x1_0000_0000),
    ] {
        rows.push((
            format!("a {cond:?} branch on a byte assigned at 32 bits"),
            branching(
                narrow(load(1, true)),
                cond,
                Expr::reg(V1, 64),
                Expr::number(rhs),
            ),
            vec![(7, address)],
            words(&[0x85]),
        ));
    }
    for rhs in [0, 256] {
        rows.push((
            format!("a byte test against {rhs} of a whole word"),
            branching(
                assign(V1, load(8, false)),
                Cond::Eq,
                Expr::bin(BinOp::And, Expr::reg(V1, 8), Expr::number(4)),
                Expr::number(rhs),
            ),
            vec![(7, address)],
            words(&[0, 4, 256]),
        ));
    }
    for (name, before, registers, memories) in rows {
        let mut after = before.clone();
        fold_values_read_once(&mut after);
        assert!(
            !after.code.blocks[0]
                .stmts
                .iter()
                .any(|stmt| matches!(&stmt.kind, StmtKind::Assign { .. })),
            "{name}: {}",
            after.render()
        );
        let memories = if memories.is_empty() {
            vec![Vec::new()]
        } else {
            memories
        };
        for memory in memories {
            assert_eq!(
                run(&after, &registers, &memory),
                run(&before, &registers, &memory),
                "{name}: {memory:x?}"
            );
        }
    }
}

#[test]
fn a_tested_byte_moves_into_its_branch_in_the_block_after() {
    // v1 = load8(rdi); then, in the only block that follows,
    // if ((v1 & 4) != 0) ...
    let byte = Expr::Load {
        addr: Box::new(Expr::reg(7, 64)),
        width: 1,
        signed: false,
    };
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![assign(V1, byte.clone())]);
    ir.code.blocks.push(Block {
        start: 0x10,
        stmts: vec![Stmt::brif(
            Cond::Ne,
            Expr::bin(BinOp::And, Expr::reg(V1, 64), Expr::number(4)),
            Expr::number(0),
            0x20,
        )],
    });
    for start in [0x18, 0x20] {
        ir.code.blocks.push(Block {
            start,
            stmts: vec![Stmt::ret(Expr::number(start))],
        });
    }

    fold_values_read_once(&mut ir);

    assert!(ir.code.blocks[0].stmts.is_empty(), "{}", ir.render());
    assert!(
        matches!(&ir.code.blocks[1].stmts[0].kind, StmtKind::Brif { lhs, .. }
            if *lhs == Expr::bin(BinOp::And, byte, Expr::number(4))),
        "{}",
        ir.render()
    );
}
#[test]
fn a_load_moves_into_call_arguments_but_not_into_the_call_address() {
    let register = RegRef {
        index: 7,
        width: 64,
    };
    let mut unattached = call(vec![Expr::reg(7, 64)]);
    assert_eq!(super::count_operands(&unattached, 7), 1);
    if let StmtKind::Call(Call { through, .. }) = &mut unattached.kind {
        *through = Some(Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::reg(7, 64)));
    }
    assert_eq!(super::count_operands(&unattached, 7), 0);
    if let StmtKind::Call(Call { through, .. }) = &mut unattached.kind {
        *through = None;
    }
    assert!(super::substitute(&mut unattached, register, &field(6, 8)));
    assert!(
        matches!(&unattached.kind, StmtKind::Call(Call { args: Some(args), .. }) if *args == [field(6, 8)])
    );
}

/// The printed declarations give the variable its value, so nothing else may
/// read the register it comes from.
#[test]
fn a_value_that_a_declaration_gives_does_not_move() {
    let member = Expr::bin(
        BinOp::And,
        Expr::bin(BinOp::Shr, Expr::reg(7, 64), Expr::number(16)),
        Expr::number(0xff),
    );
    let slot = Expr::bin(BinOp::Add, Expr::reg(4, 64), Expr::number(-8i64 as u64));
    let read = FunctionIr::single_block(
        Isa::X86_64,
        vec![assign(V1, member.clone()), Stmt::ret(Expr::reg(V1, 64))],
    );
    let mut stored = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(V1, member),
            Stmt {
                at: None,
                kind: StmtKind::Store {
                    addr: slot,
                    value: Expr::reg(V1, 8),
                    width: 1,
                },
            },
            Stmt::ret(Expr::reg(V1, 8)),
        ],
    );
    stored.frame.debug_locals.push(DebugLocal {
        name: "member".into(),
        ty: CType::int(1, false),
        slot: -8,
        size: 1,
    });
    let declared = [V1].into_iter().collect();
    type Fold = fn(&mut FunctionIr, &rustc_hash::FxHashSet<u16>);
    let folds: [(FunctionIr, Fold); 2] = [
        (read, fold_values_read_once_except),
        (stored, |ir, declared| {
            crate::passes::copies::fold_stack_locals(ir, declared);
        }),
    ];
    for (before, fold) in folds {
        let mut after = before.clone();
        fold(&mut after, &declared);
        assert_eq!(after.render(), before.render());
        fold(&mut after, &Default::default());
        assert_ne!(after.render(), before.render());
    }
}

#[test]
fn a_value_stays_where_what_moved_past_the_branch_reads_it() {
    let argument = Expr::reg(7, 64);
    let mut ir = branching(
        assign(V1, argument.clone()),
        Cond::Eq,
        Expr::reg(0, 64),
        Expr::number(4),
    );
    ir.code.blocks[0].stmts.splice(
        1..1,
        [assign(V2, Expr::reg(V1, 64)), call(vec![Expr::reg(V1, 64)])],
    );
    ir.code.blocks[1].stmts = vec![Stmt::ret(Expr::reg(V2, 64))];
    ir.code.blocks[2].stmts = vec![Stmt::ret(Expr::number(0))];
    fold_values_read_once(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts[0], assign(V1, argument), "{ir:?}");
    assert_eq!(ir.code.blocks[1].stmts, [Stmt::ret(Expr::reg(V1, 64))]);
}

#[test]
fn a_value_a_landing_pad_reads_stays() {
    // v1 = x + 1; v2 = v1; f(); v1 = 0; return v1 + v2; the pad returns v1.
    let next = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(1));
    let sum = Expr::bin(BinOp::Add, Expr::reg(V1, 64), Expr::reg(V2, 64));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(V1, next),
            assign(V2, Expr::reg(V1, 64)),
            call(Vec::new()),
            assign(V1, Expr::number(0)),
            Stmt::ret(sum),
        ],
    );
    ir.code.blocks.push(Block {
        start: 0x40,
        stmts: vec![Stmt::ret(Expr::reg(V1, 64))],
    });
    ir.code.landing_pads = vec![(0x40, vec![(0, 0x10)])];

    fold_values_read_once(&mut ir);

    assert!(
        matches!(&ir.code.blocks[0].stmts[0].kind, StmtKind::Assign { dest, .. } if dest.index == V1),
        "{}",
        ir.render()
    );
}

#[test]
fn a_copy_moves_into_an_expression_too_long_for_other_values() {
    // v1 = x; return ((v1 + 1) ^ 2) + 1 ...
    let long = |read: Expr| {
        (0..8).fold(read, |sum, step| {
            let op = if step % 2 == 0 {
                BinOp::Add
            } else {
                BinOp::Xor
            };
            Expr::bin(op, sum, Expr::number(step + 1))
        })
    };
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(V1, Expr::reg(7, 64)),
            Stmt::ret(long(Expr::reg(V1, 64))),
        ],
    );
    fold_values_read_once(&mut ir);
    assert_eq!(ir.code.blocks[0].stmts, [Stmt::ret(long(Expr::reg(7, 64)))]);
}

/// The check of a stack guard: the difference is computed in place of one side.
#[test]
fn a_difference_folded_into_a_comparison_gives_back_the_side_it_replaced() {
    let guard = load(Expr::number(0x2000));
    let saved = Expr::reg(V2, 64);
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            assign(V2, load(Expr::reg(0, 64))),
            assign(V1, Expr::bin(BinOp::Sub, guard.clone(), saved.clone())),
            Stmt::brif(
                Cond::Eq,
                Expr::bin(BinOp::Add, Expr::reg(V1, 64), saved.clone()),
                saved,
                0,
            ),
        ],
    );
    for variable in [V1, V2] {
        ir.types.value_types.insert(variable, CType::U64);
    }
    fold_values_read_once(&mut ir);
    let Some(StmtKind::Brif { lhs, .. }) = ir.code.blocks[0].stmts.last().map(|stmt| &stmt.kind)
    else {
        panic!("the branch stays");
    };
    assert_eq!(*lhs, guard);
}
