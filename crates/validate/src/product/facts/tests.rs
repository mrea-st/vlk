use super::*;
use vlk_ir::ir::{BinOp, Cond, LaneOp, RegRef};
use vlk_smt::smt::raw_bin;
use vlk_types::types::Convention;

const SP: u16 = 4;

fn r(index: u16) -> Expr {
    Expr::reg(index, 64)
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width: 64 }, value)
}

fn frame(offset: u64) -> Expr {
    raw_bin(BinOp::Add, r(SP), Expr::number(offset))
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 8)
}

fn call(args: Option<Vec<Expr>>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target: Some(0x2000),
            args,
            ..Call::new(vlk_types::types::CallKind::Invoke, Convention::SysV)
        }),
    }
}

fn load(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    }
}

fn ret() -> Stmt {
    Stmt::ret(Expr::number(0))
}

fn one(stmts: Vec<Stmt>) -> Vec<Block> {
    vec![Block { start: 0x10, stmts }]
}

#[test]
fn frame_addresses_used_only_as_addresses_keep_the_frame_private() {
    let blocks = one(vec![
        assign(1, frame(16)),
        store(r(1), Expr::number(1)),
        store(
            frame(8),
            Expr::Load {
                addr: Box::new(r(1)),
                width: 8,
                signed: false,
            },
        ),
        call(Some(Vec::new())),
        ret(),
    ]);
    assert!(frame_private(&blocks, &[], SP));
    // A register written again holds no frame address after.
    let blocks = one(vec![
        assign(7, frame(16)),
        store(r(7), Expr::number(1)),
        assign(7, Expr::number(0)),
        call(None),
        ret(),
    ]);
    assert!(frame_private(&blocks, &[], SP));
}

#[test]
fn a_frame_address_handed_on_escapes() {
    let select = Expr::choice(Cond::Eq, r(2), Expr::number(0), frame(8), Expr::number(0));
    let masked = raw_bin(BinOp::And, frame(8), Expr::number(0xffff_ffff));
    for blocks in [
        one(vec![assign(1, frame(8)), store(r(2), r(1)), ret()]),
        one(vec![assign(1, select), store(r(2), r(1)), ret()]),
        one(vec![call(Some(vec![masked])), ret()]),
        // A call of unknown arguments reads rdi.
        one(vec![assign(7, frame(8)), call(None), ret()]),
        one(vec![Stmt::ret(frame(8))]),
    ] {
        assert!(!frame_private(&blocks, &[], SP), "{blocks:?}");
    }
}

#[test]
fn a_frame_address_on_one_way_into_a_block_escapes_there() {
    let blocks = vec![
        Block {
            start: 0x10,
            stmts: vec![
                assign(7, frame(8)),
                Stmt::brif(Cond::Eq, r(2), Expr::number(0), 0x30),
            ],
        },
        Block {
            start: 0x20,
            stmts: vec![assign(7, Expr::number(0))],
        },
        Block {
            start: 0x30,
            stmts: vec![call(None), ret()],
        },
    ];
    assert!(!frame_private(&blocks, &[], SP));
    let mut written = blocks;
    written[0].stmts.insert(1, assign(7, Expr::number(1)));
    assert!(frame_private(&written, &[], SP));
}

#[test]
fn scratch_a_call_passes_by_is_found_from_the_convention() {
    // SysV's al holds a value the block computes with before the call.
    let blocks = one(vec![
        assign(0, raw_bin(BinOp::Add, r(7), Expr::number(1))),
        store(frame(8), r(0)),
        call(None),
        ret(),
    ]);
    assert_eq!(
        scratch_reads(&blocks, &[], vlk_base::target::Isa::X86_64).get(&(0x10, 2)),
        Some(&BTreeSet::from([0]))
    );
    // A vector count the block assigns and uses for nothing else is read.
    let counted = one(vec![assign(0, Expr::number(1)), call(None), ret()]);
    assert!(scratch_reads(&counted, &[], vlk_base::target::Isa::X86_64).is_empty());
    // AArch64's x8 the call names as an argument, as the result address passed last.
    let mut named = call(Some(vec![r(0), r(8)]));
    if let StmtKind::Call(Call { convention, .. }) = &mut named.kind {
        *convention = Convention::Aapcs64;
    }
    let blocks = one(vec![assign(8, frame(8)), named, ret()]);
    assert_eq!(
        scratch_reads(&blocks, &[], vlk_base::target::Isa::X86_64).get(&(0x10, 1)),
        Some(&BTreeSet::from([8]))
    );
    // Lanes in a float argument register are no float argument.
    let lanes = Expr::apply(Operation::Lanes(LaneOp::Add, 32), vec![r(18), r(20)]);
    let blocks = one(vec![assign(18, lanes), call(Some(Vec::new())), ret()]);
    assert_eq!(
        scratch_reads(&blocks, &[], vlk_base::target::Isa::X86_64).get(&(0x10, 1)),
        Some(&BTreeSet::from([18]))
    );
    let float = Expr::apply(
        Operation::FloatAdd(vlk_types::types::Precision::Double),
        vec![r(18), r(20)],
    );
    let blocks = one(vec![assign(18, float), call(Some(Vec::new())), ret()]);
    assert!(scratch_reads(&blocks, &[], vlk_base::target::Isa::X86_64).is_empty());
}

#[test]
fn a_vector_loaded_in_another_block_is_no_float_argument() {
    use vlk_base::target::Isa;
    let loaded = |high: u64| vec![assign(18, load(frame(16))), assign(19, load(frame(high)))];
    let branched = |first: Vec<Stmt>, pad: bool| {
        let mut entry = first;
        entry.push(Stmt::brif(Cond::Eq, r(1), Expr::number(0), 0x30));
        let blocks = vec![
            Block {
                start: 0x10,
                stmts: entry,
            },
            Block {
                start: 0x20,
                stmts: vec![ret()],
            },
            Block {
                start: 0x30,
                stmts: vec![call(Some(Vec::new())), ret()],
            },
        ];
        let pads = if pad {
            vec![(0x30, vec![(0, 0x10)])]
        } else {
            Vec::new()
        };
        scratch_reads(&blocks, &pads, Isa::X86_64)
    };
    // Sixteen bytes loaded into both halves of xmm0 before the branch to the call.
    assert_eq!(
        branched(loaded(24), false).get(&(0x30, 0)),
        Some(&BTreeSet::from([18]))
    );
    // Halves loaded from bytes that do not adjoin, a scalar, or a value the function
    // or a landing pad enters with, are read.
    assert!(branched(loaded(32), false).is_empty());
    assert!(branched(vec![assign(18, load(frame(16)))], false).is_empty());
    assert!(branched(Vec::new(), false).is_empty());
    assert!(branched(loaded(24), true).is_empty());
}

#[test]
fn what_a_call_leaves_in_a_float_argument_register_is_no_float_argument() {
    use vlk_base::target::Isa;
    let joined = |other: Stmt| {
        let blocks = vec![
            Block {
                start: 0x10,
                stmts: vec![Stmt::brif(Cond::Eq, r(1), Expr::number(0), 0x28)],
            },
            Block {
                start: 0x18,
                stmts: vec![
                    assign(18, load(frame(16))),
                    assign(19, load(frame(24))),
                    Stmt::branch(0x30),
                ],
            },
            Block {
                start: 0x28,
                stmts: vec![other],
            },
            Block {
                start: 0x30,
                stmts: vec![call(Some(Vec::new())), ret()],
            },
        ];
        scratch_reads(&blocks, &[], Isa::X86_64)
    };
    // A call that changes xmm0 without returning it leaves no value to rely on.
    assert_eq!(
        joined(call(Some(Vec::new()))).get(&(0x30, 0)),
        Some(&BTreeSet::from([18]))
    );
    // One that returns a value in it hands that on.
    let mut returning = call(Some(Vec::new()));
    if let StmtKind::Call(Call { outputs, .. }) = &mut returning.kind {
        outputs.push(vlk_ir::ir::CallOutput {
            register: 18,
            dest: vlk_ir::ir::RegRef {
                index: 18,
                width: 64,
            },
        });
    }
    assert!(joined(returning).is_empty());
    assert!(joined(assign(18, load(frame(16)))).is_empty());
}

#[test]
fn a_vector_count_the_function_tests_before_a_branch_is_no_argument() {
    use vlk_base::target::Isa;
    // rax holds a pointer loaded and tested before the branch to a call of unknown
    // arguments, which reads al besides them.
    let branched = |tested: bool| {
        let mut entry = vec![assign(0, load(Expr::number(0x9000)))];
        entry.push(Stmt::brif(
            Cond::Eq,
            if tested { r(0) } else { r(1) },
            Expr::number(0),
            0x20,
        ));
        let blocks = vec![
            Block {
                start: 0x10,
                stmts: entry,
            },
            Block {
                start: 0x18,
                stmts: vec![call(None)],
            },
            Block {
                start: 0x20,
                stmts: vec![ret()],
            },
        ];
        scratch_reads(&blocks, &[], Isa::X86_64)
    };
    assert_eq!(branched(true).get(&(0x18, 0)), Some(&BTreeSet::from([0])));
    assert!(
        branched(false)
            .get(&(0x18, 0))
            .is_none_or(|read| !read.contains(&0))
    );
}

#[test]
fn a_frame_address_a_landing_pad_hands_on_escapes() {
    let mut throwing = call(Some(Vec::new()));
    if let Stmt {
        at,
        kind: StmtKind::Call(_),
    } = &mut throwing
    {
        *at = Some(0x10);
    }
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![assign(3, frame(8)), throwing, ret()],
        },
        Block {
            start: 0x40,
            stmts: vec![store(Expr::number(0x1000), r(3)), ret()],
        },
    ];
    // The pad is reached only by unwinding.
    assert!(frame_private(&blocks, &[], SP));
    let pads = [(0x40, vec![(0, 0x20)])];
    assert!(!frame_private(&blocks, &pads, SP));
    assert!(!frame_private(&blocks, &[(0x80, vec![(0, 0x20)])], SP));
}

#[test]
fn a_frame_address_kept_in_the_frame_is_seen_by_no_callee() {
    let none = || call(Some(Vec::new()));
    let frame = |offset: i64| frame(offset as u64);
    // The stack pointer is taken from memory, and the one before it kept there.
    let kept = |slot: i64, then: Vec<Stmt>| {
        let mut stmts = vec![
            assign(2, frame(0)),
            assign(SP, load(r(7))),
            assign(SP, frame(-16)),
            store(frame(slot), r(2)),
            store(frame(8), r(1)),
        ];
        stmts.extend(then);
        stmts.push(ret());
        one(stmts)
    };
    let unseen = |blocks: &[Block]| frame_unseen(blocks, &[], SP, Convention::SysV);
    let read = |slot| assign(1, load(frame(slot)));
    let out = || store(r(9), r(1));
    let blocks = kept(0, vec![none(), read(8), out()]);
    assert!(!frame_private(&blocks, &[], SP));
    assert!(unseen(&blocks));
    for blocks in [
        // Read back and stored elsewhere, read by a callee, below one's arguments, and at a
        // place that is lost.
        kept(0, vec![none(), read(0), out()]),
        kept(0, vec![call(None)]),
        kept(-8, vec![none()]),
        kept(0, vec![assign(SP, load(r(7))), none()]),
    ] {
        assert!(!unseen(&blocks), "{blocks:?}");
    }
}
