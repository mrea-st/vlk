use std::sync::Arc;

use vlk_base::target::Isa;
use vlk_types::types::Convention;

use crate::ir::cfg::{Cfg, Liveness};
use crate::ir::frame::Frame;
use crate::ir::{Block, Expr, FunctionIr, Stmt};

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
