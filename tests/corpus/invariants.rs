//! Properties every decompiled function should have, checked in the corpus
//! pass of tests/golden.rs. Current violations are listed in
//! tests/golden/invariants.txt: a new one fails the test, and a fixed one must
//! be removed from the list with `VLK_BLESS=1 cargo test --test suite golden::`.

use rustc_hash::FxHashSet;
use std::path::Path;
use vlk_arch::arch::RegisterIndex;

use vlk::ir::visit;
use vlk::ir::{Call, FunctionIr, MachineInstruction, Stmt, StmtKind};
use vlk::loader::Function;
use vlk::render::structure::{Node, structure_best};
use vlk::service::Binary;
use vlk::target::Isa;
use vlk::types::CType;

const BUDGETS: [usize; 4] = [0, 96, 240, 2000];

/// The violations of `function`, whose printed C is `text` when it
/// decompiles: cards over their budget, effects the structured body drops,
/// a body that runs off its end, undefined values printed, and registers read
/// without a value.
pub(crate) fn violations(
    binary: &mut Binary,
    fixture: &Path,
    function: &Function,
    text: Option<&str>,
) -> Vec<String> {
    let isa = binary.image().isa;
    let mut found = Vec::new();
    let label = format!(
        "{} {} {}",
        fixture.display(),
        vlk::addr::format(function.addr),
        function.name.as_deref().unwrap_or("-")
    );
    for budget in BUDGETS {
        let card = binary
            .card(function.addr, budget, None)
            .unwrap_or_else(|error| panic!("{label}: {error}"));
        if card.approx_tokens > budget.max(96) {
            found.push(format!(
                "{label}: card of {} tokens over a budget of {budget}",
                card.approx_tokens
            ));
        }
    }
    let Some(text) = text else {
        return found;
    };
    if without_strings(text).contains("/* undefined */") {
        found.push(format!("{label}: prints an undefined value"));
    }
    let analysis = binary
        .analysis(function.addr, None)
        .unwrap_or_else(|error| panic!("{label}: {error}"));
    let nodes = structure_best(&analysis.ir);
    let reachable = reachable(&analysis.ir);
    for effect in dropped_effects(&analysis.ir, &nodes, &reachable) {
        found.push(format!("{label}: the pseudo-C drops `{effect}`"));
    }
    if !ir_runs_off_the_end(&analysis.ir, &reachable) && falls_through(&nodes) {
        found.push(format!(
            "{label}: the pseudo-C runs off the end without a return"
        ));
    }
    let mut unassigned: Vec<RegisterIndex> =
        unassigned_reads(&analysis.ir, isa).into_iter().collect();
    unassigned.sort_unstable();
    for register in unassigned {
        found.push(format!(
            "{label}: reads {} without assigning it",
            vlk::ir::reg_name(isa, register, 64)
        ));
    }
    found
}

/// True when a reachable path leaves the last block without a return, jump
/// or trap, as after a call that does not return.
fn ir_runs_off_the_end(ir: &FunctionIr, reachable: &FxHashSet<usize>) -> bool {
    let last = ir.code.blocks.len().saturating_sub(1);
    reachable.contains(&last)
        && !matches!(
            ir.code.blocks[last].stmts.last(),
            Some(
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                } | Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                } | Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                } | Stmt {
                    kind: StmtKind::Switch { .. },
                    ..
                }
            )
        )
}

fn falls_through(nodes: &[Node]) -> bool {
    // A `break` in a `switch` leaves the switch, not the loop around it.
    fn breaks(nodes: &[Node]) -> bool {
        nodes.iter().any(|node| match node {
            Node::Break { .. } => true,
            Node::If { then, els, .. } => breaks(then) || breaks(els),
            _ => false,
        })
    }
    match nodes.last() {
        None | Some(Node::Break { .. }) => true,
        Some(Node::Label(_)) => true,
        Some(Node::Continue { .. }) => false,
        // A body that ends in a call ends in one that does not return.
        Some(Node::Stmt(stmt)) => !matches!(
            &stmt.kind,
            StmtKind::Ret { .. }
                | StmtKind::Call(_)
                | StmtKind::Trap(_)
                | StmtKind::ExceptionReturn
                | StmtKind::Br { .. }
                | StmtKind::BrIndirect { .. }
                | StmtKind::Switch { .. }
        ),
        Some(Node::If { then, els, .. }) => falls_through(then) || falls_through(els),
        Some(Node::DoWhile { .. } | Node::While { .. }) => true,
        Some(Node::Forever { body }) => breaks(body),
        // A case that falls through runs into the next one, and the last into
        // the default, which follows the cases.
        Some(Node::Switch { arms, default, .. }) => match default {
            Some(default) => {
                falls_through(default)
                    || breaks(default)
                    || arms.iter().any(|(_, body)| breaks(body))
            }
            // No other value reaches a switch without a default.
            None => arms.iter().any(|(_, body)| breaks(body)),
        },
    }
}

fn reachable(ir: &FunctionIr) -> FxHashSet<usize> {
    let position = |target: &u64| {
        ir.code
            .blocks
            .iter()
            .position(|block| block.start == *target)
    };
    let mut seen = FxHashSet::default();
    let mut pending = vec![0];
    while let Some(index) = pending.pop() {
        if index >= ir.code.blocks.len() || !seen.insert(index) {
            continue;
        }
        let next = index + 1;
        match ir.code.blocks[index].stmts.last() {
            Some(Stmt {
                kind: StmtKind::Br { target, .. },
                ..
            }) => pending.extend(position(target)),
            Some(
                Stmt {
                    kind: StmtKind::Brif { target, .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::BrifFlags { target, .. },
                    ..
                },
            ) => {
                pending.extend(position(target));
                pending.push(next);
            }
            Some(Stmt {
                kind: StmtKind::Switch { cases, default, .. },
                ..
            }) => {
                pending.extend(cases.iter().filter_map(|(_, target)| position(target)));
                pending.extend(default.as_ref().and_then(position));
            }
            Some(
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                }
                | Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                },
            ) => {}
            _ => pending.push(next),
        }
    }
    seen
}

/// What a statement does, to look for in the structured code: a return as
/// one, whose value the execution tests compare, as the structuring may put
/// the constant a path left in its place.
fn effect(stmt: &Stmt) -> String {
    match stmt {
        Stmt {
            kind: StmtKind::Ret { .. },
            ..
        } => "return".to_owned(),
        other => {
            let mut other = other.clone();
            match &mut other {
                Stmt {
                    at,
                    kind: StmtKind::Store { .. },
                }
                | Stmt {
                    at,
                    kind: StmtKind::Call(_),
                } => *at = None,
                _ => {}
            }
            format!("{other:?}")
        }
    }
}

#[test]
fn effect_comparison_ignores_origins_and_retains_memory_operands() {
    let original = Stmt {
        at: Some(0x10),
        kind: StmtKind::Store {
            addr: vlk::ir::Expr::number(0x1000),
            value: vlk::ir::Expr::number(7),
            width: 4,
        },
    };
    let mut other = original.clone();
    let Stmt {
        at,
        kind: StmtKind::Store { .. },
    } = &mut other
    else {
        panic!("a store");
    };
    *at = Some(0x20);
    assert_eq!(effect(&other), effect(&original));
    let StmtKind::Store { value, .. } = &mut other.kind else {
        panic!("a store");
    };
    *value = vlk::ir::Expr::number(8);
    assert_ne!(effect(&other), effect(&original));
    let StmtKind::Store { addr, value, .. } = &mut other.kind else {
        panic!("a store");
    };
    *value = vlk::ir::Expr::number(7);
    *addr = vlk::ir::Expr::number(0x2000);
    assert_ne!(effect(&other), effect(&original));
    let StmtKind::Store { addr, width, .. } = &mut other.kind else {
        panic!("a store");
    };
    *addr = vlk::ir::Expr::number(0x1000);
    *width = 8;
    assert_ne!(effect(&other), effect(&original));
}

/// The stores, calls, returns and unsupported instructions of the reachable
/// IR that the structured body leaves out; folding may rewrite assignments
/// and branches, but never drops an effect or an exit.
fn dropped_effects(ir: &FunctionIr, nodes: &[Node], reachable: &FxHashSet<usize>) -> Vec<String> {
    fn collect(nodes: &[Node], kept: &mut FxHashSet<String>) {
        for node in nodes {
            match node {
                Node::Stmt(stmt) => {
                    kept.insert(effect(stmt));
                }
                Node::If { then, els, .. } => {
                    collect(then, kept);
                    collect(els, kept);
                }
                Node::DoWhile { body, .. } | Node::Forever { body } => collect(body, kept),
                Node::While { prefix, body, .. } => {
                    collect(prefix, kept);
                    collect(body, kept);
                }
                Node::Switch { arms, default, .. } => {
                    for (_, body) in arms {
                        collect(body, kept);
                    }
                    collect(default.as_deref().unwrap_or_default(), kept);
                }
                Node::Label(_) | Node::Break { .. } | Node::Continue { .. } => {}
            }
        }
    }
    let mut kept = FxHashSet::default();
    collect(nodes, &mut kept);
    let mut dropped: Vec<String> = ir
        .code
        .blocks
        .iter()
        .enumerate()
        .filter(|(index, _)| reachable.contains(index))
        .flat_map(|(_, block)| &block.stmts)
        .filter(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Store { .. }
                    | StmtKind::Call(_)
                    | StmtKind::Machine { .. }
                    | StmtKind::Unsupported { .. }
                    | StmtKind::Trap(_)
                    | StmtKind::ExceptionReturn
                    | StmtKind::Ret { .. }
            )
        })
        .map(effect)
        .filter(|effect| !kept.contains(effect))
        .collect();
    dropped.sort();
    dropped.dedup();
    dropped
}

fn without_strings(text: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    let mut escaped = false;
    for c in text.chars() {
        match (inside, escaped, c) {
            (true, true, _) => escaped = false,
            (true, false, '\\') => escaped = true,
            (true, false, '"') => inside = false,
            (true, false, _) => {}
            (false, _, '"') => inside = true,
            (false, _, other) => out.push(other),
        }
    }
    out
}

/// Registers the body reads that are neither parameters nor assigned, apart from the
/// stack, frame and link registers and the callee-saved ones a prologue spills. A body
/// with an unsupported instruction, which may write any register, is not checked.
fn unassigned_reads(ir: &FunctionIr, isa: Isa) -> FxHashSet<RegisterIndex> {
    let stmts = || ir.code.blocks.iter().flat_map(|block| &block.stmts);
    if stmts().any(|stmt| matches!(&stmt.kind, StmtKind::Unsupported { .. })) {
        return FxHashSet::default();
    }
    let mut written: FxHashSet<RegisterIndex> = ir
        .declaration
        .params
        .iter()
        .map(|param| param.index)
        .collect();
    // A landing pad receives the exception and its selector.
    written.extend([vlk::ir::EXCEPTION, vlk::ir::SELECTOR]);
    // Without a declaration, the setup kept for the list tells of them.
    let keeps_list = stmts().any(|stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Machine {
                instruction: MachineInstruction::Kept { .. },
                ..
            }
        )
    });
    // A variadic function's further arguments arrive in the argument
    // registers its declaration leaves unnamed, one of 128 bits in both halves
    // of a vector register.
    if ir.declaration.variadic || keeps_list {
        written.extend(ir.declaration.convention.arguments());
        for low in ir.declaration.convention.float_arguments() {
            written.insert(*low);
            if vlk::arch::vector_half(isa, low + 1) == Some(true) {
                written.insert(low + 1);
            }
        }
    }
    let mut read = FxHashSet::default();
    for stmt in stmts() {
        match &stmt.kind {
            StmtKind::Machine {
                inputs, outputs, ..
            } => {
                written.extend(outputs.iter().map(|output| output.index));
                for input in inputs {
                    visit::collect_reads(input, &mut read);
                }
            }
            StmtKind::Assign { dest, value, .. } => {
                written.insert(dest.index);
                visit::collect_reads(value, &mut read);
            }
            StmtKind::Store { addr, value, .. } => {
                visit::collect_reads(addr, &mut read);
                visit::collect_reads(value, &mut read);
            }
            StmtKind::Brif { lhs, rhs, .. } => {
                visit::collect_reads(lhs, &mut read);
                visit::collect_reads(rhs, &mut read);
            }
            StmtKind::BrIndirect { target, .. } => visit::collect_reads(target, &mut read),
            StmtKind::Switch { index, .. } => visit::collect_reads(index, &mut read),
            StmtKind::Ret { value, .. } if ir.declaration.ret_type != CType::Void => {
                visit::collect_reads(value, &mut read)
            }
            StmtKind::Call(call) => {
                let Call {
                    through,
                    args,
                    outputs,
                    ..
                } = &**call;
                written.extend(outputs.iter().map(|output| output.dest.index));
                written.extend(
                    stmt.call_clobbers().into_iter().filter(|register| {
                        !outputs.iter().any(|output| output.register == *register)
                    }),
                );
                read.extend(
                    stmt.preserved_output_sources()
                        .map(|(_, register)| register),
                );
                for value in through.iter().chain(args.iter().flatten()) {
                    visit::collect_reads(value, &mut read);
                }
            }
            StmtKind::Ret { .. }
            | StmtKind::BrifFlags { .. }
            | StmtKind::Br { .. }
            | StmtKind::Unsupported { .. }
            | StmtKind::Trap(_)
            | StmtKind::ExceptionReturn => {}
        }
    }
    // What a caller leaves in a register the convention keeps, or passes a
    // float or the address of a result in. On x86, a partial write keeps the
    // other bits of rax, whose al also counts a variadic call's vectors.
    let convention = ir.declaration.convention;
    let exempt = |register: &RegisterIndex| {
        !convention.clobbered().contains(*register)
            || convention.float_arguments().contains(register)
            || convention.indirect_result() == Some(*register)
            || matches!(isa, Isa::X86_64 | Isa::I386) && *register == vlk::arch::RETURN
    };
    read.retain(|register| !written.contains(register) && !exempt(register));
    read
}
