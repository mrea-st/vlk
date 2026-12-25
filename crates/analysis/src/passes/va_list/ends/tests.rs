use super::*;
use vlk_ir::ir::Cond;

use crate::passes::va_list::tests::{branch, field, function, give, jump, value};
use vlk_base::target::Isa;

const FIRST: i64 = -24;
const SECOND: i64 = -56;

fn copy(to: i64, from: i64) -> Stmt {
    Stmt::machine(
        MachineInstruction::VaCopy(Layout::SysV),
        vec![field(to), field(from)],
        Vec::new(),
    )
}

/// What `insert` leaves of the blocks: `c` and the list for each `va_copy`, `e` and the list
/// for each `va_end`, and `r` for a return.
fn ended(blocks: Vec<Vec<Stmt>>) -> Vec<String> {
    let mut ir = function(Isa::X86_64, false, blocks);
    insert(&mut ir, Layout::SysV);
    let name = |list: &Expr| if *list == field(FIRST) { "1" } else { "2" };
    let shown = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Machine {
            instruction: MachineInstruction::VaCopy(_),
            inputs,
            ..
        } => format!("c{}", name(&inputs[0])),
        StmtKind::Machine {
            instruction: MachineInstruction::VaEnd(_),
            inputs,
            ..
        } => format!("e{}", name(&inputs[0])),
        StmtKind::Ret { .. } => "r".to_owned(),
        _ => String::new(),
    };
    ir.code
        .blocks
        .iter()
        .map(|block| block.stmts.iter().map(shown).collect())
        .collect()
}

#[test]
fn a_list_ends_before_it_starts_again() {
    let again = vec![copy(FIRST, 0), copy(FIRST, 0), give(value(1, 8))];
    assert_eq!(ended(vec![again]), ["c1e1c1r"]);
}

#[test]
fn a_list_of_one_branch_ends_with_it() {
    let if_not = |target| branch(Cond::Eq, value(1, 8), 0, target);
    let blocks = vec![
        vec![copy(FIRST, 0), if_not(2)],
        vec![copy(SECOND, FIRST)],
        vec![give(value(1, 8))],
    ];
    assert_eq!(ended(blocks), ["c1", "c2e2", "r"]);
    // The way from the second block to the return is one of two out of it and into there.
    let blocks = vec![
        vec![copy(FIRST, 0), if_not(3)],
        vec![copy(SECOND, FIRST), if_not(3)],
        vec![jump(2)],
        vec![give(value(1, 8))],
    ];
    assert_eq!(ended(blocks), ["c1", "c2", "", "r", "e2"]);
}

#[test]
fn a_list_that_only_one_return_leaves_open_ends_before_it() {
    let blocks = vec![
        vec![copy(FIRST, 0), branch(Cond::Eq, value(1, 8), 0, 2)],
        vec![copy(SECOND, FIRST), give(value(1, 8))],
        vec![give(value(1, 8))],
    ];
    assert_eq!(ended(blocks), ["c1", "c2e2r", "r"]);
}
