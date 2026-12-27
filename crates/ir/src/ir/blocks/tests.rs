use std::sync::Arc;

use vlk_base::target::Isa;
use vlk_types::types::Convention;

use crate::ir::cfg::{Cfg, Liveness};
use crate::ir::frame::Frame;
use crate::ir::{Block, Call, Cond, Expr, FunctionIr, RegRef, Stmt};

fn looping() -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::branch(0)]);
    ir.code.blocks.push(Block {
        start: 8,
        stmts: vec![Stmt::ret(Expr::reg(0, 64))],
    });
    ir
}

#[test]
fn what_was_made_is_kept_until_the_blocks_may_change() {
    let mut ir = looping();
    let made = (Cfg::of(&ir), Liveness::of(&ir), Frame::of(&ir));
    assert!(Arc::ptr_eq(&made.0, &Cfg::of(&ir)));
    assert!(Arc::ptr_eq(&made.1, &Liveness::of(&ir)));
    assert!(Arc::ptr_eq(&made.2, &Frame::of(&ir)));

    ir.code.blocks[0].stmts = vec![Stmt::branch(8)];
    assert_eq!(made.0.successors[0], [0]);
    assert_eq!(Cfg::of(&ir).successors[0], [1]);
    assert!(!made.1.enters(0, 0));
    assert!(Liveness::of(&ir).enters(0, 0));
    assert!(made.2.entry(1).is_none());
    assert!(Frame::of(&ir).entry(1).is_some());
}

#[test]
fn the_graph_holds_on_where_the_edges_stay_the_same() {
    let blocks = |last: Stmt| {
        let start = |start, stmts| Block { start, stmts };
        let call = || Stmt::from(Call::to(0x1000, Convention::SysV));
        let compare = Stmt::brif(Cond::Eq, Expr::reg(0, 64), Expr::number(0), 0x20);
        vec![
            start(0, vec![call(), compare]),
            start(0x10, vec![last]),
            start(0x20, vec![Stmt::ret(Expr::reg(0, 64))]),
            start(0x30, vec![Stmt::branch(0x20)]),
        ]
    };
    let set = || Stmt::assign(RegRef::new(3, 64), Expr::number(1));
    let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
    let mut check = |what: &str, same: bool, change: &dyn Fn(&mut Vec<Block>)| {
        ir.code.landing_pads = vec![(0x30, vec![(0, 0x10)])];
        ir.code.blocks = blocks(Stmt::branch(0x20)).into();
        let before = Cfg::of(&ir);
        change(&mut ir.code.blocks);
        let after = Cfg::of(&ir);
        assert_eq!(Arc::ptr_eq(&before, &after), same, "{what}");
        assert_eq!(
            *after,
            Cfg::new(&ir.code.blocks, &ir.code.landing_pads),
            "{what}"
        );
    };
    check("nothing", true, &|_| {});
    check("a statement after the last call", true, &|blocks| {
        blocks[0].stmts.insert(1, set())
    });
    check("no branch", true, &|blocks| blocks[1].stmts.clear());
    check("the call moves", false, &|blocks| {
        blocks[0].stmts.insert(0, set())
    });
    check("the call goes", false, &|blocks| {
        drop(blocks[0].stmts.remove(0))
    });
    check("another target", false, &|blocks| {
        blocks[1].stmts = vec![Stmt::branch(0x30)]
    });
    check("a target outside", false, &|blocks| {
        blocks[1].stmts = vec![Stmt::branch(0x40)]
    });
    check("a return", false, &|blocks| {
        blocks[1].stmts = vec![Stmt::ret(Expr::number(0))]
    });
    check("a branch before the last", false, &|blocks| {
        blocks[3].stmts.insert(0, Stmt::branch(0x10))
    });
    check("another start", false, &|blocks| blocks[3].start = 0x34);
    check("one block less", false, &|blocks| drop(blocks.pop()));
    check("one block more", false, &|blocks| {
        blocks.push(Block {
            start: 0x40,
            stmts: Vec::new(),
        })
    });
}

#[test]
fn a_changed_clone_leaves_the_original_what_was_made() {
    let ir = looping();
    let made = Cfg::of(&ir);
    let mut clone = ir.clone();
    assert!(Arc::ptr_eq(&made, &Cfg::of(&clone)));
    clone.code.blocks.pop();
    assert_eq!(Cfg::of(&clone).len(), 1);
    assert!(Arc::ptr_eq(&made, &Cfg::of(&ir)));
}

#[test]
fn other_inputs_than_the_blocks_are_compared() {
    let mut ir = looping();
    let (graph, frame) = (Cfg::of(&ir), Frame::of(&ir));
    ir.code.landing_pads = vec![(8, vec![(0, 8)])];
    assert!(!Arc::ptr_eq(&graph, &Cfg::of(&ir)));
    ir.code.landing_pads.clear();
    assert!(Arc::ptr_eq(&graph, &Cfg::of(&ir)));
    ir.declaration.convention = Convention::Win64;
    assert!(!Arc::ptr_eq(&frame, &Frame::of(&ir)));
}
