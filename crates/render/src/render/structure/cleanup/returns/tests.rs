use super::*;
use vlk_ir::ir::{Cond, Expr};

#[test]
fn nested_label_invalidates_constants_after_the_branch() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let mut nodes = vec![
        Node::Stmt(Stmt::assign(
            vlk_ir::ir::RegRef {
                index: variable,
                width: 64,
            },
            Expr::number(7),
        )),
        Node::If {
            width: 64,
            cond: Cond::Eq,
            lhs: Expr::reg(0, 64),
            rhs: Expr::number(0),
            then: vec![Node::Label(10)],
            els: Vec::new(),
            at: None,
        },
        Node::Stmt(Stmt::ret(Expr::reg(variable, 64))),
    ];
    return_known_constants(&mut nodes);
    assert!(
        matches!(nodes.last(), Some(Node::Stmt(Stmt { kind: StmtKind::Ret {
            value: Expr::Reg { index, .. },
            ..
        }, .. })) if *index == variable)
    );
}

#[test]
fn a_returned_constant_has_the_width_of_the_read() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let mut nodes = vec![
        Node::Stmt(Stmt::assign(
            vlk_ir::ir::RegRef {
                index: variable,
                width: 64,
            },
            Expr::number(0x1_0000_0001),
        )),
        Node::Stmt(Stmt::ret(Expr::reg(variable, 32))),
    ];
    return_known_constants(&mut nodes);
    assert!(matches!(
        nodes.as_slice(),
        [Node::Stmt(Stmt {
            kind: StmtKind::Ret {
                value: Expr::Const(1, _),
                ..
            },
            ..
        })]
    ));
}

#[test]
fn a_constant_every_way_on_sets_is_returned() {
    let variable = vlk_ir::ir::VARIABLE_BASE;
    let set = |value| {
        Node::Stmt(Stmt::assign(
            vlk_ir::ir::RegRef {
                index: variable,
                width: 64,
            },
            Expr::number(value),
        ))
    };
    let returned = || Node::Stmt(Stmt::ret(Expr::reg(variable, 64)));
    let test = |then, els| Node::If {
        width: 64,
        cond: Cond::Eq,
        lhs: Expr::reg(0, 64),
        rhs: Expr::number(0),
        then,
        els,
        at: None,
    };
    let last = |mut nodes: Vec<Node>| {
        return_known_constants(&mut nodes);
        match nodes.pop() {
            Some(Node::Stmt(Stmt {
                kind:
                    StmtKind::Ret {
                        value: Expr::Const(value, _),
                        ..
                    },
                ..
            })) => Some(value),
            _ => None,
        }
    };
    let same = vec![set(1), test(vec![set(1)], Vec::new()), returned()];
    assert_eq!(last(same), Some(1));
    let left = vec![
        set(1),
        test(vec![set(2), returned()], Vec::new()),
        returned(),
    ];
    assert_eq!(last(left), Some(1));
    let differs = vec![set(1), test(vec![set(2)], Vec::new()), returned()];
    assert_eq!(last(differs), None);
}
