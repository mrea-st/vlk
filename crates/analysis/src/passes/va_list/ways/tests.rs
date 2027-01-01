use vlk_base::target::Isa;
use vlk_ir::ir::{Call, Cond, Expr, Stmt};
use vlk_types::types::Convention;

use super::super::List;
use super::super::tests::{LIST, branch, field, function, give, jump, plus, read, set, value};

#[test]
fn ways_that_unwind_to_different_places_stay_apart() {
    let list = List {
        floating: false,
        pair: false,
        layout: Convention::SysV.variadic().expect("a list"),
        base: 0,
        sp: LIST,
        named: 1,
        named_floats: 0,
    };
    let call = || {
        Stmt::from(Call {
            args: Some(Vec::new()),
            ..Call::to(0x1000, Convention::SysV)
        })
    };
    for (pads, joined) in [
        (vec![(4, vec![(1, 3)])], true),
        (vec![(4, vec![(1, 2)]), (5, vec![(2, 3)])], false),
    ] {
        let mut ir = function(
            Isa::X86_64,
            false,
            vec![
                vec![branch(Cond::Cs, read(field(0), 4), 0x30, 2)],
                vec![call(), jump(3)],
                vec![call(), jump(3)],
                vec![give(Expr::number(0))],
                vec![give(Expr::number(1))],
                vec![give(Expr::number(2))],
            ],
        );
        ir.code.landing_pads = pads;
        super::join(&mut ir, &list);
        assert_eq!(
            ir.code.blocks[0].stmts.is_empty(),
            joined,
            "{}",
            ir.render()
        );
    }
}

#[test]
fn ways_cut_into_blocks_at_other_places_are_the_same() {
    let list = List {
        floating: false,
        pair: false,
        layout: Convention::SysV.variadic().expect("a list"),
        base: 0,
        sp: LIST,
        named: 1,
        named_floats: 0,
    };
    let first = || set(1, 8, read(value(3, 8), 8));
    let second = |by| set(2, 8, plus(value(1, 8), by));
    for (by, joined) in [(8, true), (16, false)] {
        let mut ir = function(
            Isa::X86_64,
            false,
            vec![
                vec![branch(Cond::Cs, read(field(0), 4), 0x30, 2)],
                vec![first(), second(8), jump(4)],
                vec![first(), jump(3)],
                vec![second(by), jump(4)],
                vec![give(value(2, 8))],
            ],
        );
        super::join(&mut ir, &list);
        assert_eq!(
            ir.code.blocks[0].stmts.is_empty(),
            joined,
            "{}",
            ir.render()
        );
    }
}
