use super::{order_switch_cases, share_switch_tails};
use crate::render::structure::Node;
use crate::render::structure::equivalence::assert_equivalent;
use vlk_ir::ir::{BinOp, Expr, Stmt};
use vlk_types::types::{CallKind, Convention, Registers};

const CELL: u64 = 0x1000;
const INDEX: u16 = 0;

/// `*CELL = *CELL * 8 + value`, so the order and number of runs show in memory.
fn record(value: u64) -> Node {
    let cell = Expr::Load {
        addr: Box::new(Expr::Const(CELL)),
        width: 8,
        signed: false,
    };
    Node::Stmt(Stmt::Store {
        addr: Expr::Const(CELL),
        value: Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Mul, cell, Expr::Const(8)),
            Expr::Const(value),
        ),
        width: 8,
        at: None,
    })
}

fn brk() -> Node {
    Node::Break { at: None }
}

fn jump(target: u64) -> Node {
    Node::Stmt(Stmt::Br {
        target: Some(target),
        at: None,
    })
}

fn call(outputs: Option<Registers>) -> Node {
    Node::Stmt(Stmt::Call {
        kind: CallKind::Invoke,
        target: Some(0x5000),
        through: None,
        convention: Convention::SysV,
        args: Some(Vec::new()),
        floats_named: false,
        outputs: vlk_ir::ir::fallback_call_outputs(
            Convention::SysV,
            vlk_base::target::Isa::X86_64,
            outputs,
        ),
        clobbers: Some(Registers::default()),
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    })
}

fn switch(width: u8, arms: Vec<(Vec<i64>, Vec<Node>)>, default: Option<Vec<Node>>) -> Vec<Node> {
    vec![
        Node::Switch {
            index: Expr::reg(INDEX, width),
            arms,
            default,
            at: None,
        },
        record(9),
        Node::Stmt(Stmt::Ret {
            value: Expr::Const(0),
            at: None,
        }),
    ]
}

fn arms(nodes: &[Node]) -> Vec<(Vec<i64>, usize)> {
    let Node::Switch { arms, .. } = &nodes[0] else {
        panic!("{nodes:?}")
    };
    arms.iter()
        .map(|(values, body)| (values.clone(), body.len()))
        .collect()
}

const VALUES: &[u64] = &[0, 1, 2, 3, 4, 5, 0x1_0000_0001, u64::MAX];

#[test]
fn shared_case_bodies_and_tails_keep_what_each_value_runs() {
    let shared_tail = || vec![record(3), record(4), brk()];
    let mut long = vec![record(1)];
    long.extend(shared_tail());
    let cases = [
        (
            "identical bodies",
            switch(
                64,
                vec![
                    (vec![0], vec![record(1), brk()]),
                    (vec![1], vec![record(2), brk()]),
                    (vec![2], vec![record(1), brk()]),
                ],
                None,
            ),
            vec![(vec![0, 2], 2), (vec![1], 2)],
        ),
        (
            "a body ending as another",
            switch(
                64,
                vec![(vec![0], long.clone()), (vec![1], shared_tail())],
                Some(vec![record(5), brk()]),
            ),
            vec![(vec![0], 1), (vec![1], 3)],
        ),
        (
            "a body ending as the default",
            switch(
                32,
                vec![(vec![0], long), (vec![1], vec![record(2), brk()])],
                Some(shared_tail()),
            ),
            vec![(vec![1], 2), (vec![0], 1)],
        ),
        (
            "calls with other results",
            switch(
                64,
                vec![
                    (vec![0], vec![call(None), brk()]),
                    (vec![1], vec![call(Some(Registers::default())), brk()]),
                ],
                None,
            ),
            vec![(vec![0], 2), (vec![1], 2)],
        ),
    ];
    for (name, before, shape) in cases {
        let mut after = before.clone();
        share_switch_tails(&mut after, true);
        assert_eq!(arms(&after), shape, "{name}: {after:#?}");
        assert_equivalent(name, &before, &after, &[(INDEX, VALUES)]);
    }
}

#[test]
fn growing_case_prefixes_become_range_tests_of_the_index() {
    // Each case runs the statements of the one before it and three more.
    let body = |case: u64| -> Vec<Node> {
        (0..3 * (case + 1))
            .map(record)
            .chain(std::iter::once(brk()))
            .collect()
    };
    for width in [32, 64] {
        let before = switch(
            width,
            (0..4).map(|case| (vec![case as i64], body(case))).collect(),
            Some(vec![brk()]),
        );
        let mut after = before.clone();
        share_switch_tails(&mut after, true);
        assert!(matches!(after[0], Node::If { .. }), "{after:#?}");
        assert_equivalent(
            &format!("prefixes at {width} bits"),
            &before,
            &after,
            &[(INDEX, VALUES)],
        );
    }
}

#[test]
fn case_bodies_are_ordered_to_fall_into_the_body_they_jump_to() {
    let before = switch(
        64,
        vec![
            (vec![0], vec![record(1), jump(0x200)]),
            (vec![1], vec![Node::Label(0x300), record(3), brk()]),
            (vec![2], vec![Node::Label(0x200), record(2), jump(0x300)]),
            (vec![3], vec![jump(0x300)]),
        ],
        Some(vec![record(4), brk()]),
    );
    let mut after = before.clone();
    order_switch_cases(&mut after);
    let order: Vec<Vec<i64>> = arms(&after).into_iter().map(|(values, _)| values).collect();
    assert_eq!(order, [vec![0], vec![2], vec![1, 3]], "{after:#?}");
    assert_equivalent("ordered cases", &before, &after, &[(INDEX, VALUES)]);
}
