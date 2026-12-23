use super::Memory;
use crate::ssa::Ssa;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind};

const SP: u16 = 31;

fn set(index: u16, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width: 64 }, value)
}

fn at(base: u16, offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::Const(offset as u64))
}

fn load(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 8,
        signed: false,
    }
}

fn store(addr: Expr, value: Expr) -> Stmt {
    Stmt::store(addr, value, 8)
}

fn named(blocks: Vec<Vec<Stmt>>) -> (Ssa, Memory) {
    let mut ir = FunctionIr::single_block(Isa::AArch64, Vec::new());
    assert_eq!(vlk_arch::arch::stack_pointer(ir.isa), SP);
    ir.blocks = (0u64..)
        .zip(blocks)
        .map(|(start, stmts)| Block { start, stmts })
        .collect();
    let mut ssa = crate::ssa::build(&ir).unwrap();
    let memory = Memory::name(&mut ssa, 64, false).unwrap();
    (ssa, memory)
}

fn assigned(ssa: &Ssa, block: usize, position: usize) -> Expr {
    match &ssa.ir.blocks[block].stmts[position] {
        Stmt {
            kind: StmtKind::Assign { value, .. },
            ..
        } => value.clone(),
        other => panic!("{other:?}"),
    }
}

#[test]
fn loads_of_one_place_with_no_write_between_them_are_one_value() {
    let (ssa, memory) = named(vec![vec![
        set(1, load(at(0, 8))),
        store(at(0, 16), Expr::Const(1)),
        set(2, load(at(0, 8))),
        store(at(3, 0), Expr::Const(1)),
        set(4, load(at(0, 8))),
        set(5, load(at(0, 16))),
    ]]);
    let first = assigned(&ssa, 0, 0);
    let Expr::Reg { index, .. } = first else {
        panic!("{first:?}");
    };
    assert_eq!(memory.read_of(index).unwrap().width, 8);
    assert_eq!(assigned(&ssa, 0, 2), first);
    // The other pointer may point there.
    assert_ne!(assigned(&ssa, 0, 4), first);
    assert!(matches!(assigned(&ssa, 0, 5), Expr::Reg { .. }));
}

#[test]
fn a_load_reads_what_every_path_stored() {
    let branch = Stmt {
        at: None,
        kind: StmtKind::Brif {
            cond: Cond::Eq,
            lhs: Expr::reg(1, 64),
            rhs: Expr::Const(0),
            target: 2,
        },
    };
    for (other, expected) in [(7, true), (8, false)] {
        let (ssa, _) = named(vec![
            vec![store(at(SP, -8), Expr::Const(7)), branch.clone()],
            vec![store(at(SP, -8), Expr::Const(other))],
            vec![set(2, load(at(SP, -8)))],
        ]);
        assert_eq!(
            assigned(&ssa, 2, 0) == Expr::Const(7),
            expected,
            "{:?}",
            assigned(&ssa, 2, 0)
        );
    }
}

#[test]
fn an_address_read_from_memory_is_followed() {
    let (ssa, _) = named(vec![vec![
        set(1, load(load(at(0, 0)))),
        set(2, load(at(0, 0))),
        set(3, load(at(2, 0))),
    ]]);
    assert_eq!(assigned(&ssa, 0, 2), assigned(&ssa, 0, 0));
}

#[test]
fn a_slot_written_once_before_the_read_holds_the_constant_across_other_writes() {
    let through = |register| store(at(register, 0), Expr::Const(1));
    let spilled = |stmts: Vec<Stmt>, read: usize| {
        let (ssa, memory) = named(vec![stmts]);
        let Expr::Reg { index, .. } = assigned(&ssa, 0, read) else {
            return None;
        };
        memory.spilled(&ssa, index)
    };
    let write = store(at(SP, -8), Expr::Const(0x4000));
    let read = set(1, load(at(SP, -8)));
    assert_eq!(
        spilled(vec![write.clone(), through(3), read.clone()], 2),
        Some(0x4000)
    );
    // Written after the read, and written twice.
    assert_eq!(spilled(vec![read.clone(), write.clone()], 0), None);
    let again = store(at(SP, -8), Expr::Const(0x5000));
    assert_eq!(spilled(vec![write, again, through(3), read], 3), None);
}

#[test]
fn memory_still_holds_a_value_until_it_is_written() {
    let blocks = [vec![
        set(1, load(at(0, 0))),
        set(2, Expr::Const(0)),
        store(at(3, 0), Expr::Const(0)),
        set(4, Expr::Const(0)),
    ]];
    let mut ir = FunctionIr::single_block(Isa::AArch64, blocks[0].clone());
    ir.blocks[0].start = 0;
    let mut ssa = crate::ssa::build(&ir).unwrap();
    let original = ssa.ir.blocks.clone();
    let mut memory = Memory::name(&mut ssa, 64, false).unwrap();
    let Expr::Reg { index, .. } = assigned(&ssa, 0, 0) else {
        panic!();
    };
    assert!(memory.holds(index, &original, 0, 2));
    assert!(!memory.holds(index, &original, 0, 3));
}
