use super::*;
use crate::smt::raw_bin;
use vlk_ir::ir::{BinOp, Cond, LaneOp, RegRef};
use vlk_types::types::Convention;

const SP: u16 = 4;

fn r(index: u16) -> Expr {
    Expr::reg(index, 64)
}

fn assign(index: u16, value: Expr) -> Stmt {
    Stmt::Assign {
        at: None,
        dest: RegRef { index, width: 64 },
        value,
    }
}

fn frame(offset: u64) -> Expr {
    raw_bin(BinOp::Add, r(SP), Expr::Const(offset))
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::Store {
        at: None,
        addr,
        value,
        width: 8,
    }
}

fn call(args: Option<Vec<Expr>>) -> Stmt {
    Stmt::Call {
        kind: vlk_types::types::CallKind::Invoke,
        target: Some(0x2000),
        through: None,
        convention: Convention::SysV,
        args,
        floats_named: false,
        outputs: Vec::new(),
        clobbers: None,
        via: None,
        at: None,
    }
}

fn ret() -> Stmt {
    Stmt::Ret {
        at: None,
        value: Expr::Const(0),
    }
}

fn one(stmts: Vec<Stmt>) -> Vec<Block> {
    vec![Block { start: 0x10, stmts }]
}

#[test]
fn frame_addresses_used_only_as_addresses_keep_the_frame_private() {
    let blocks = one(vec![
        assign(1, frame(16)),
        store(r(1), Expr::Const(1)),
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
        store(r(7), Expr::Const(1)),
        assign(7, Expr::Const(0)),
        call(None),
        ret(),
    ]);
    assert!(frame_private(&blocks, &[], SP));
}

#[test]
fn a_frame_address_handed_on_escapes() {
    let select = Expr::Select {
        cond: Cond::Eq,
        lhs: Box::new(r(2)),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(frame(8)),
        els: Box::new(Expr::Const(0)),
    };
    let masked = raw_bin(BinOp::And, frame(8), Expr::Const(0xffff_ffff));
    for blocks in [
        one(vec![assign(1, frame(8)), store(r(2), r(1)), ret()]),
        one(vec![assign(1, select), store(r(2), r(1)), ret()]),
        one(vec![call(Some(vec![masked])), ret()]),
        // A call of unknown arguments reads rdi.
        one(vec![assign(7, frame(8)), call(None), ret()]),
        one(vec![Stmt::Ret {
            at: None,
            value: frame(8),
        }]),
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
                Stmt::Brif {
                    at: None,
                    cond: Cond::Eq,
                    lhs: r(2),
                    rhs: Expr::Const(0),
                    target: 0x30,
                },
            ],
        },
        Block {
            start: 0x20,
            stmts: vec![assign(7, Expr::Const(0))],
        },
        Block {
            start: 0x30,
            stmts: vec![call(None), ret()],
        },
    ];
    assert!(!frame_private(&blocks, &[], SP));
    let mut written = blocks;
    written[0].stmts.insert(1, assign(7, Expr::Const(1)));
    assert!(frame_private(&written, &[], SP));
}

#[test]
fn scratch_a_call_passes_by_is_found_from_the_convention() {
    // SysV's al holds a value the block computes with before the call.
    let blocks = one(vec![
        assign(0, raw_bin(BinOp::Add, r(7), Expr::Const(1))),
        store(frame(8), r(0)),
        call(None),
        ret(),
    ]);
    assert_eq!(
        scratch_reads(&blocks).get(&(0x10, 2)),
        Some(&BTreeSet::from([0]))
    );
    // A vector count the block assigns and uses for nothing else is read.
    let counted = one(vec![assign(0, Expr::Const(1)), call(None), ret()]);
    assert!(scratch_reads(&counted).is_empty());
    // AArch64's x8 the call names as an argument, as the result address passed last.
    let mut named = call(Some(vec![r(0), r(8)]));
    if let Stmt::Call { convention, .. } = &mut named {
        *convention = Convention::Aapcs64;
    }
    let blocks = one(vec![assign(8, frame(8)), named, ret()]);
    assert_eq!(
        scratch_reads(&blocks).get(&(0x10, 1)),
        Some(&BTreeSet::from([8]))
    );
    // Lanes in a float argument register are no float argument.
    let lanes = Expr::apply(Operation::Lanes(LaneOp::Add, 32), vec![r(18), r(20)]);
    let blocks = one(vec![assign(18, lanes), call(Some(Vec::new())), ret()]);
    assert_eq!(
        scratch_reads(&blocks).get(&(0x10, 1)),
        Some(&BTreeSet::from([18]))
    );
    let float = Expr::apply(
        Operation::FloatAdd(vlk_types::types::Precision::Double),
        vec![r(18), r(20)],
    );
    let blocks = one(vec![assign(18, float), call(Some(Vec::new())), ret()]);
    assert!(scratch_reads(&blocks).is_empty());
}

#[test]
fn a_frame_address_a_landing_pad_hands_on_escapes() {
    let mut throwing = call(Some(Vec::new()));
    if let Stmt::Call { at, .. } = &mut throwing {
        *at = Some(0x10);
    }
    let blocks = vec![
        Block {
            start: 0,
            stmts: vec![assign(3, frame(8)), throwing, ret()],
        },
        Block {
            start: 0x40,
            stmts: vec![store(Expr::Const(0x1000), r(3)), ret()],
        },
    ];
    // The pad is reached only by unwinding.
    assert!(frame_private(&blocks, &[], SP));
    let pads = [(0x40, vec![(0, 0x20)])];
    assert!(!frame_private(&blocks, &pads, SP));
    assert!(!frame_private(&blocks, &[(0x80, vec![(0, 0x20)])], SP));
}
