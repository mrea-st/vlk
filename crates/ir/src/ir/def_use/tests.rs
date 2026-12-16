use super::{Definitions, Reads};
use crate::ir::{Block, Expr, RegRef, Stmt};

fn double(dest: u16, source: u16) -> Stmt {
    Stmt::Assign {
        dest: RegRef {
            index: dest,
            width: 64,
        },
        value: Expr::Bin {
            op: crate::ir::BinOp::Add,
            lhs: Box::new(Expr::reg(source, 64)),
            rhs: Box::new(Expr::reg(source, 64)),
        },
        at: None,
    }
}

fn blocks() -> Vec<Block> {
    vec![
        Block {
            start: 0,
            stmts: vec![double(1, 2), double(3, 1)],
        },
        Block {
            start: 8,
            stmts: vec![double(1, 1)],
        },
    ]
}

#[test]
fn reads_count_reading_statements_per_block() {
    let reads = Reads::new(&blocks());
    // A statement reading a register twice counts once.
    assert_eq!(reads.count(1), 2);
    assert_eq!((reads.in_block(0, 1), reads.in_block(1, 1)), (1, 1));
    assert!(reads.elsewhere(0, 1));
    assert!(!reads.elsewhere(0, 2));
    assert!(!reads.elsewhere(1, 3));
}

#[test]
fn definitions_list_each_writing_statement_once() {
    let definitions = Definitions::new(&blocks());
    assert_eq!(definitions.of(1), &[(0, 0), (1, 0)]);
    assert_eq!(definitions.of(3), &[(0, 1)]);
    assert_eq!(definitions.of(2), &[]);
}
