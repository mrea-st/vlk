//! Variables of the printed code that join SSA webs no value connects. The webs are
//! rebuilt from SSA alone: live phis and full-width copies join values, and so do the
//! updates the printed C writes to one variable (pointer offsets, bit operations on
//! integers); anything else in one printed local is an unrelated reuse of its storage.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use vlk::ir::{Expr, FunctionIr, Stmt, VALUE_BASE, VARIABLE_BASE};

/// The variables of `function` that join unrelated webs once its structured nodes are
/// lowered and split as the printer does, one line each with the statements writing it.
pub fn unrelated(fixture: &std::path::Path, address: u64, ir: &FunctionIr) -> String {
    let mut nodes = vlk::render::structure::structure_best(ir);
    let split = vlk::render::structure::lower::split_variables(ir, &mut nodes);
    let mut details = String::new();
    for (variable, roots) in webs(&split).unrelated {
        writeln!(
            details,
            "{} {address:#x} {}: {roots} webs",
            fixture.display(),
            vlk::ir::reg_name(ir.isa, variable, 64)
        )
        .expect("writing to a String");
        for stmt in split.blocks.iter().flat_map(|block| &block.stmts) {
            if vlk::ir::visit::statement_writes(stmt).contains(&variable) {
                writeln!(details, "  {stmt:?}").expect("writing to a String");
            }
        }
    }
    details
}

fn root(parent: &mut [usize], mut value: usize) -> usize {
    while parent[value] != value {
        parent[value] = parent[parent[value]];
        value = parent[value];
    }
    value
}

fn join(parent: &mut [usize], a: u16, b: u16) {
    let a = root(parent, usize::from(a - VALUE_BASE));
    let b = root(parent, usize::from(b - VALUE_BASE));
    parent[a] = b;
}

pub struct Webs {
    pub unrelated: BTreeMap<u16, usize>,
    pub phis: usize,
    pub bindings: usize,
    pub unknown_successor_variables: usize,
}

pub fn webs(ir: &FunctionIr) -> Webs {
    let printed_types = vlk::analysis::variables::types(ir);
    let ssa = vlk::ssa::build(ir).expect("fixture fits SSA value indices");
    let mut parent: Vec<usize> = (0..ssa.origin.len()).collect();
    let mut needed = FxHashSet::default();
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        for operand in stmt.operands() {
            vlk::ir::visit::collect_reads(operand, &mut needed);
        }
    }
    for reads in ssa.implicit_reads.values() {
        needed.extend(reads.iter().map(|(_, value)| *value));
    }
    // Only live phis impose a relationship. Copies also carry the same value
    // between names; arithmetic and storage reuse do not.
    loop {
        let before = needed.len();
        for phi in ssa.phis.iter().flatten() {
            if needed.contains(&phi.value) {
                needed.extend(&phi.args);
            }
        }
        if needed.len() == before {
            break;
        }
    }
    let mut phi_joins = 0;
    for phi in ssa.phis.iter().flatten() {
        if needed.contains(&phi.value) {
            for arg in &phi.args {
                join(&mut parent, phi.value, *arg);
            }
            phi_joins += 1;
        }
    }
    let mut reads_by_definition = FxHashMap::default();
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let Stmt::Assign { dest, .. } = stmt {
            let mut reads = FxHashSet::default();
            for operand in stmt.operands() {
                vlk::ir::visit::collect_reads(operand, &mut reads);
            }
            reads_by_definition.insert(dest.index, reads.into_iter().collect::<Vec<_>>());
        }
    }
    for phi in ssa.phis.iter().flatten() {
        reads_by_definition.insert(phi.value, phi.args.clone());
    }
    for phi in ssa.phis.iter().flatten() {
        let origin = ssa.register_of(phi.value);
        if (origin < VARIABLE_BASE && !ir.params.iter().any(|param| param.index == origin))
            || !needed.contains(&phi.value)
        {
            continue;
        }
        let mut pending = vec![phi.value];
        let mut visited = FxHashSet::default();
        while let Some(value) = pending.pop() {
            if !visited.insert(value) || ssa.register_of(value) != origin {
                continue;
            }
            join(&mut parent, phi.value, value);
            if let Some(reads) = reads_by_definition.get(&value) {
                pending.extend(reads);
            }
        }
    }
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let Stmt::Assign {
            dest,
            value: Expr::Bin { .. },
            ..
        } = stmt
            && dest.width >= vlk::arch::pointer_bytes(ir.isa) * 8
        {
            let origin = ssa.register_of(dest.index);
            if origin < VARIABLE_BASE
                && ir
                    .params
                    .iter()
                    .any(|param| param.index == origin && !param.ty.is_pointer())
            {
                for operand in stmt.operands() {
                    let mut reads = FxHashSet::default();
                    vlk::ir::visit::collect_reads(operand, &mut reads);
                    for value in reads {
                        if ssa.register_of(value) == origin {
                            join(&mut parent, dest.index, value);
                        }
                    }
                }
            }
        }
        if let Stmt::Assign {
            dest,
            value: Expr::Reg { index, width },
            ..
        } = stmt
            && *width >= vlk::arch::pointer_bytes(ir.isa) * 8
            && dest.width >= vlk::arch::pointer_bytes(ir.isa) * 8
        {
            join(&mut parent, dest.index, *index);
        }
        if let Stmt::Assign {
            dest,
            value:
                Expr::Bin {
                    op: vlk::ir::BinOp::And | vlk::ir::BinOp::Or | vlk::ir::BinOp::Xor,
                    ..
                },
            ..
        } = stmt
            && dest.width >= vlk::arch::pointer_bytes(ir.isa) * 8
        {
            let origin = ssa.register_of(dest.index);
            if origin < VARIABLE_BASE
                || ir
                    .value_types
                    .get(&origin)
                    .is_some_and(vlk::types::CType::is_pointer)
                || ir.pointer_values.contains(&origin)
                || ir
                    .structures
                    .iter()
                    .any(|structure| structure.elements.contains(&origin))
            {
                continue;
            }
            for operand in stmt.operands() {
                let mut reads = FxHashSet::default();
                vlk::ir::visit::collect_reads(operand, &mut reads);
                for value in reads {
                    if ssa.register_of(value) == origin {
                        join(&mut parent, dest.index, value);
                    }
                }
            }
        }
        if let Stmt::Assign {
            dest,
            value:
                Expr::Bin {
                    op: vlk::ir::BinOp::Add | vlk::ir::BinOp::Sub,
                    lhs,
                    rhs,
                },
            ..
        } = stmt
            && dest.width >= vlk::arch::pointer_bytes(ir.isa) * 8
            && let (
                Expr::Reg {
                    index,
                    width: 32 | 64,
                },
                Expr::Const(_),
            ) = (lhs.as_ref(), rhs.as_ref())
        {
            let origin = ssa.register_of(dest.index);
            if ssa.register_of(*index) == origin
                && (printed_types
                    .get(&origin)
                    .is_some_and(vlk::types::CType::is_pointer)
                    || ir
                        .params
                        .iter()
                        .any(|param| param.index == origin && param.ty.is_pointer()))
            {
                join(&mut parent, dest.index, *index);
            }
        }
    }
    let mut definitions: BTreeMap<u16, BTreeSet<usize>> = BTreeMap::new();
    for stmt in ssa.ir.blocks.iter().flat_map(|block| &block.stmts) {
        let mut stmt = stmt.clone();
        for dest in vlk::ir::visit::statement_destinations_mut(&mut stmt) {
            let origin = ssa.register_of(dest.index);
            let local = origin >= VARIABLE_BASE
                || (vlk::arch::machine_registers().contains(&origin)
                    && origin != vlk::arch::stack_pointer(ir.isa)
                    && origin != vlk::arch::frame_pointer(ir.isa));
            if local && needed.contains(&dest.index) {
                definitions
                    .entry(origin)
                    .or_default()
                    .insert(root(&mut parent, usize::from(dest.index - VALUE_BASE)));
            }
        }
    }
    let bound_values = ssa
        .entry
        .values()
        .copied()
        .chain(
            ssa.implicit_reads
                .values()
                .flatten()
                .map(|(_, value)| *value),
        )
        .chain(
            ssa.implicit_writes
                .values()
                .flatten()
                .map(|(_, value)| *value),
        )
        .chain(
            ssa.ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .flat_map(Stmt::call_outputs)
                .map(|output| output.dest.index),
        );
    let mut bound: BTreeMap<u16, FxHashSet<usize>> = BTreeMap::new();
    for value in bound_values {
        bound
            .entry(ssa.register_of(value))
            .or_default()
            .insert(root(&mut parent, usize::from(value - VALUE_BASE)));
    }
    let unknown_successors = ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
        matches!(
            stmt,
            Stmt::BrIndirect { .. } | Stmt::Br { target: None, .. }
        )
    });
    let mut unrelated = BTreeMap::new();
    let fixed: FxHashSet<u16> = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::call_outputs)
        .map(|output| output.register)
        .collect();
    let mut bindings = 0;
    let mut unknown_successor_variables = 0;
    for (variable, roots) in definitions {
        if roots.len() < 2 {
            continue;
        }
        // Implicit ABI operands must retain their physical register binding.
        if unknown_successors {
            unknown_successor_variables += 1;
        } else if variable < VARIABLE_BASE
            && (fixed.contains(&variable)
                || (ir.declared_signature.is_some()
                    && ir.params.iter().any(|param| param.index == variable))
                || bound
                    .get(&variable)
                    .is_some_and(|bound| roots.iter().all(|root| bound.contains(root))))
        {
            bindings += 1;
        } else {
            unrelated.insert(variable, roots.len());
        }
    }
    Webs {
        unrelated,
        phis: phi_joins,
        bindings,
        unknown_successor_variables,
    }
}

fn assign(index: u16, width: u8, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: vlk::ir::RegRef { index, width },
        value,
        at: None,
    }
}

fn store(address: u16, value: u16) -> Stmt {
    Stmt::Store {
        addr: Expr::reg(address, 64),
        value: Expr::reg(value, 64),
        width: 8,
        at: None,
    }
}

fn ret(value: Expr) -> Stmt {
    Stmt::Ret { value, at: None }
}

fn block(start: u64, stmts: Vec<Stmt>) -> vlk::ir::Block {
    vlk::ir::Block { start, stmts }
}

fn function(blocks: Vec<vlk::ir::Block>) -> FunctionIr {
    let mut ir = FunctionIr::single_block(vlk::target::Isa::AArch64, Vec::new());
    ir.blocks = blocks;
    ir
}

#[test]
fn reused_storage_is_unrelated_until_the_printer_splits_it() {
    let variable = VARIABLE_BASE;
    let input = vlk::types::Param {
        index: 6,
        name: "input".into(),
        ty: vlk::types::CType::U64,
    };
    for (name, register, params, width, first) in [
        ("variable", variable, Vec::new(), 64, Expr::Const(7)),
        (
            "narrow first write",
            variable,
            Vec::new(),
            32,
            Expr::reg(0, 32),
        ),
        ("formal register", 6, vec![input], 64, Expr::Const(7)),
    ] {
        let mut ir = function(vec![block(
            0,
            vec![
                assign(register, width, first),
                store(7, register),
                assign(register, 64, Expr::Const(9)),
                ret(Expr::reg(register, 64)),
            ],
        )]);
        ir.params = params;
        assert_eq!(webs(&ir).unrelated.get(&register), Some(&2), "{name}");
        let mut nodes = vlk::render::structure::structure_best(&ir);
        let split = vlk::render::structure::lower::split_variables(&ir, &mut nodes);
        assert!(webs(&split).unrelated.is_empty(), "{name}");
    }
}

#[test]
fn phis_join_the_values_that_meet_in_one_variable() {
    use vlk::ir::{BinOp, Cond};

    let variable = VARIABLE_BASE;
    let branches = function(vec![
        block(
            0,
            vec![Stmt::Brif {
                cond: Cond::Ne,
                lhs: Expr::reg(6, 64),
                rhs: Expr::Const(0),
                target: 0x20,
                at: None,
            }],
        ),
        block(
            0x10,
            vec![
                assign(variable, 64, Expr::Const(7)),
                Stmt::Br {
                    target: Some(0x30),
                    at: None,
                },
            ],
        ),
        block(0x20, vec![assign(variable, 64, Expr::Const(9))]),
        block(0x30, vec![ret(Expr::reg(variable, 64))]),
    ]);
    let counter = function(vec![
        block(0, vec![assign(variable, 64, Expr::Const(0))]),
        block(
            0x10,
            vec![
                assign(
                    variable,
                    64,
                    Expr::bin(BinOp::Add, Expr::reg(variable, 64), Expr::Const(1)),
                ),
                Stmt::Brif {
                    cond: Cond::Ne,
                    lhs: Expr::reg(variable, 64),
                    rhs: Expr::reg(6, 64),
                    target: 0x10,
                    at: None,
                },
            ],
        ),
        block(0x20, vec![ret(Expr::reg(variable, 64))]),
    ]);
    for (name, ir) in [("branches", branches), ("counter", counter)] {
        let found = webs(&ir);
        assert!(found.unrelated.is_empty(), "{name}");
        assert!(found.phis > 0, "{name}");
    }
}

#[test]
fn implicit_call_operands_keep_their_register_binding() {
    use vlk::types::{CallKind, Convention};

    let call = Stmt::Call {
        kind: CallKind::Invoke,
        target: Some(0x1000),
        through: None,
        convention: Convention::Aapcs64,
        args: None,
        floats_named: false,
        clobbers: None,
        outputs: vlk::ir::fallback_call_outputs(
            Convention::Aapcs64,
            vlk::target::Isa::AArch64,
            None,
        ),
        via: None,
        pushed_args: 0,
        stack_depth: 0,
        argument_bytes: None,
        at: None,
    };
    let found = webs(&function(vec![block(
        0,
        vec![
            assign(8, 64, Expr::Const(0x2000)),
            call.clone(),
            assign(8, 64, Expr::Const(0x3000)),
            call,
            ret(Expr::Const(0)),
        ],
    )]));
    assert!(found.unrelated.is_empty());
    assert_eq!(found.bindings, 1);
    let mut stmts = vec![
        assign(8, 64, Expr::reg(0, 64)),
        store(1, 8),
        assign(8, 64, Expr::reg(2, 64)),
        ret(Expr::reg(8, 64)),
    ];
    let found = webs(&function(vec![block(0, stmts.clone())]));
    assert_eq!(found.unrelated.get(&8), Some(&2));
    assert_eq!(found.bindings, 0);
    stmts[3] = Stmt::BrIndirect {
        target: Expr::reg(8, 64),
        at: None,
    };
    let found = webs(&function(vec![block(0, stmts)]));
    assert!(found.unrelated.is_empty());
    assert_eq!(found.unknown_successor_variables, 1);
}
