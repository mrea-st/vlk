use rustc_hash::FxHashMap;

use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::Convention;

use crate::render::structure::Node;

/// A call reached with several formats passes what the longest of them reads; printed
/// once for each, it passes what that one reads.
pub(in crate::render) fn trim(
    nodes: &mut [Node],
    ir: &FunctionIr,
    strings: &FxHashMap<u64, &str>,
) -> Vec<(Stmt, Stmt)> {
    let mut changed = Vec::new();
    if !ir.callee_named_arguments.is_empty() {
        trim_sequence(nodes, ir, strings, &mut changed);
    }
    changed
}

fn trim_sequence(
    nodes: &mut [Node],
    ir: &FunctionIr,
    strings: &FxHashMap<u64, &str>,
    changed: &mut Vec<(Stmt, Stmt)>,
) {
    let mut held: FxHashMap<u16, u64> = FxHashMap::default();
    for node in nodes {
        match node {
            Node::Stmt(stmt) => statement(stmt, ir, strings, &mut held, changed),
            other => {
                held.clear();
                for body in other.bodies_mut() {
                    trim_sequence(body, ir, strings, changed);
                }
            }
        }
    }
}

fn statement(
    stmt: &mut Stmt,
    ir: &FunctionIr,
    strings: &FxHashMap<u64, &str>,
    held: &mut FxHashMap<u16, u64>,
    changed: &mut Vec<(Stmt, Stmt)>,
) {
    let before = stmt.clone();
    let mut trimmed = false;
    if let StmtKind::Call(Call {
        target: Some(target),
        convention: convention @ (Convention::O32 | Convention::N64),
        args: Some(args),
        ..
    }) = &mut stmt.kind
        && let Some(named) = ir.callee_named_arguments.get(target)
        && let Some(format) = args.get(usize::from(*named) - 1)
        && let Some(address) = match format {
            Expr::Const(address) => Some(*address),
            Expr::Reg { index, .. } => held.get(index).copied(),
            _ => None,
        }
        && let Some(text) = strings.get(&address)
        && let Some((words, skipped)) =
            vlk_analysis::analysis::variadic::argument_words(*convention, text, usize::from(*named))
    {
        // Each argument printed is one word while none was skipped. A text that asks
        // for nothing need not be a format.
        if words > usize::from(*named) && skipped.is_empty() && words < args.len() {
            args.truncate(words);
            trimmed = true;
        }
    }
    if trimmed {
        changed.push((before, stmt.clone()));
    }
    match stmt {
        Stmt {
            kind:
                StmtKind::Assign {
                    dest,
                    value: Expr::Const(value),
                    ..
                },
            ..
        } => {
            held.insert(dest.index, *value);
        }
        other => {
            for register in vlk_ir::ir::visit::statement_writes(other) {
                held.remove(&register);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use rustc_hash::FxHashMap;

    use super::trim;
    use crate::render::structure::Node;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{Call, Cond, Expr, FunctionIr, RegRef, Stmt, StmtKind};
    use vlk_types::types::{CallKind, Convention};

    const CALLEE: u64 = 0x2000;

    fn call(args: Vec<Expr>) -> Stmt {
        Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                target: Some(CALLEE),
                args: Some(args),
                floats_named: true,
                outputs: vlk_ir::ir::fallback_call_outputs(
                    Convention::O32,
                    vlk_base::target::Isa::Mips32,
                    None,
                ),
                ..Call::new(CallKind::Invoke, Convention::O32)
            }),
        }
    }

    fn set(index: u16, value: u64) -> Node {
        Node::Stmt(Stmt::assign(
            RegRef { index, width: 64 },
            Expr::Const(value),
        ))
    }

    fn arguments(node: &Node) -> usize {
        match node {
            Node::Stmt(Stmt {
                kind:
                    StmtKind::Call(Call {
                        args: Some(args), ..
                    }),
                ..
            }) => args.len(),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_call_keeps_what_the_format_of_its_own_path_reads() {
        let mut ir = FunctionIr::single_block(Isa::Mips32, Vec::new());
        ir.callee_named_arguments.insert(CALLEE, 1);
        let strings =
            FxHashMap::from_iter([(0x100, "no value"), (0x200, "%d of %s"), (0x300, "%lld")]);
        let four = || {
            vec![
                Expr::reg(70, 64),
                Expr::reg(1, 64),
                Expr::reg(2, 64),
                Expr::reg(3, 64),
            ]
        };
        let mut nodes = vec![Node::If {
            at: None,
            cond: Cond::Eq,
            lhs: Expr::reg(9, 64),
            rhs: Expr::Const(0),
            then: vec![set(70, 0x100), Node::Stmt(call(four()))],
            els: vec![set(70, 0x200), Node::Stmt(call(four()))],
        }];
        // The format is set outside the sequence the call is in: left alone.
        nodes.push(Node::Stmt(call(four())));
        // A 64-bit value skips a word, so the words are not the arguments.
        nodes.push(set(70, 0x300));
        nodes.push(Node::Stmt(call(four())));
        // A constant text that may be no format.
        let mut constant = four();
        constant[0] = Expr::Const(0x100);
        nodes.push(Node::Stmt(call(constant)));
        let changed = trim(&mut nodes, &ir, &strings);
        let Node::If { then, els, .. } = &nodes[0] else {
            panic!("{nodes:?}");
        };
        assert_eq!(arguments(&then[1]), 4);
        assert_eq!(arguments(&els[1]), 3);
        assert_eq!(arguments(&nodes[1]), 4);
        assert_eq!(arguments(&nodes[3]), 4);
        assert_eq!(arguments(&nodes[4]), 4);
        assert_eq!(changed.len(), 1);
        // A function with no such callee is left as it is.
        ir.callee_named_arguments.clear();
        let mut nodes = vec![set(70, 0x200), Node::Stmt(call(four()))];
        assert!(trim(&mut nodes, &ir, &strings).is_empty());
        assert_eq!(arguments(&nodes[1]), 4);
    }
}
