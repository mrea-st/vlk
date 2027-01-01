use super::*;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::va_list::{Layout, Start};
use vlk_types::types::Convention;

use crate::passes::va_list::tests::{function, give, put, read, set, value};

const SP: RegisterIndex = 4;
const FIRST: i64 = -24;
const SECOND: i64 = -56;
const AREA: i64 = -256;

fn at(offset: i64) -> Expr {
    address(SP, offset)
}

fn start() -> Stmt {
    Stmt::machine(
        MachineInstruction::VaStart(Start {
            layout: Layout::SysV,
            named: 1,
            named_floats: 0,
            first: 0,
            floats: 0,
            guarded: false,
            again: false,
        }),
        vec![at(FIRST), at(8), at(AREA)],
        Vec::new(),
    )
}

/// The statements after `start` as `mark` leaves them, and the lists it knows then.
fn marked(stmts: Vec<Stmt>) -> (Vec<Stmt>, Vec<i64>) {
    let first = List {
        floating: false,
        pair: false,
        layout: Convention::SysV.variadic().expect("a list"),
        base: FIRST,
        sp: SP,
        named: 1,
        named_floats: 0,
    };
    let mut lists = vec![first];
    let stmts = std::iter::once(start())
        .chain(stmts)
        .chain([give(value(1, 8))]);
    let mut ir = function(Isa::X86_64, false, vec![stmts.collect()]);
    mark(&mut ir, &mut lists, &start(), &[(AREA + 8, 40)]);
    let left = &ir.code.blocks[0].stmts;
    (
        left[1..left.len() - 1].to_vec(),
        lists.iter().map(|list| list.base).collect(),
    )
}

/// The first list moved past one argument in a register.
fn moved() -> Stmt {
    put(at(FIRST), Expr::number(16), 4)
}

fn copy_of(from: i64, by: i64, width: u8) -> Stmt {
    put(at(SECOND + by), read(at(from + by), width), width)
}

#[test]
fn a_list_set_to_what_va_start_leaves_starts_again() {
    let again = passed::start_again(
        &start(),
        &List {
            floating: false,
            pair: false,
            layout: Convention::SysV.variadic().expect("a list"),
            base: SECOND,
            sp: SP,
            named: 1,
            named_floats: 0,
        },
    );
    let again = vec![again.expect("a start")];
    // As its address and constants, and as a copy of a list just started.
    let stored = vec![
        put(at(SECOND + 16), at(AREA), 8),
        put(at(SECOND + 8), at(8), 8),
        put(at(SECOND), Expr::number(0x30_0000_0008), 8),
    ];
    assert_eq!(marked(stored), (again.clone(), vec![FIRST, SECOND]));
    let copied = [0, 8, 16].map(|by| copy_of(FIRST, by, 8)).to_vec();
    assert_eq!(marked(copied), (again, vec![FIRST, SECOND]));
}

#[test]
fn a_list_set_to_what_another_holds_is_a_copy() {
    let copy = Stmt::machine(
        MachineInstruction::VaCopy(Layout::SysV),
        vec![at(SECOND), at(FIRST)],
        Vec::new(),
    );
    // The fields in registers on the way, and the counts apart.
    let mut stmts = vec![moved(), set(1, 8, read(at(FIRST + 8), 8))];
    stmts.push(put(at(SECOND + 8), value(1, 8), 8));
    stmts.extend([copy_of(FIRST, 0, 4), copy_of(FIRST, 4, 4)]);
    stmts.push(copy_of(FIRST, 16, 8));
    let left = vec![moved(), set(1, 8, read(at(FIRST + 8), 8)), copy];
    assert_eq!(marked(stmts), (left, vec![FIRST, SECOND]));
}

#[test]
fn a_list_that_holds_only_a_part_of_another_is_no_copy() {
    let part = vec![moved(), copy_of(FIRST, 0, 8), copy_of(FIRST, 8, 8)];
    assert_eq!(marked(part.clone()), (part, vec![FIRST]));
    // The list moves on while it is copied.
    let torn = vec![
        copy_of(FIRST, 0, 8),
        moved(),
        copy_of(FIRST, 8, 8),
        copy_of(FIRST, 16, 8),
        put(at(SECOND + 4), Expr::number(64), 4),
    ];
    let (left, _) = marked(torn);
    assert!(!left.iter().any(|stmt| matches!(
        &stmt.kind,
        StmtKind::Machine {
            instruction: MachineInstruction::VaCopy(_),
            ..
        }
    )));
}
