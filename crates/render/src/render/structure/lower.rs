//! Structured code as blocks for value analysis and behavior checks. Labels
//! keep their addresses; the joins and exits the structure implies take
//! addresses of their own.

use super::Node;
use vlk_ir::ir::{Block, Cond, Expr, FunctionIr, Stmt};

#[cfg(test)]
mod tests;

/// Addresses for the blocks structure implies, far from any code.
const SYNTHETIC: u64 = 0xf000_0000_0000_0000;

struct Lowering {
    blocks: Vec<Block>,
    next: u64,
    locations: Vec<(usize, usize)>,
    used: rustc_hash::FxHashSet<u64>,
}

impl Lowering {
    fn fresh_address(&mut self) -> u64 {
        loop {
            self.next = self.next.checked_add(1).unwrap_or(0);
            if self.used.insert(self.next) {
                return self.next;
            }
        }
    }

    fn push(&mut self, stmt: Stmt) {
        self.blocks.last_mut().expect("a block").stmts.push(stmt);
    }

    fn record_location(&mut self) {
        let block = self.blocks.len() - 1;
        self.locations.push((block, self.blocks[block].stmts.len()));
    }

    fn begin(&mut self, start: u64) {
        self.push(Stmt::Br {
            target: Some(start),
            at: None,
        });
        self.blocks.push(Block {
            start,
            stmts: Vec::new(),
        });
    }

    fn branch(&mut self, cond: Cond, lhs: &Expr, rhs: &Expr, target: u64, at: Option<u64>) {
        self.record_location();
        self.push(Stmt::Brif {
            cond,
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            target,
            at,
        });
        let next = self.fresh_address();
        self.blocks.push(Block {
            start: next,
            stmts: Vec::new(),
        });
    }

    /// Ends the block with `stmt`, which leaves it, and starts an unreachable one.
    fn leave(&mut self, stmt: Stmt) {
        self.push(stmt);
        let next = self.fresh_address();
        self.blocks.push(Block {
            start: next,
            stmts: Vec::new(),
        });
    }

    fn nodes(&mut self, nodes: &[Node], exit: Option<u64>, repeat: Option<u64>) {
        for node in nodes {
            self.node(node, exit, repeat);
        }
    }

    fn node(&mut self, node: &Node, exit: Option<u64>, repeat: Option<u64>) {
        match node {
            Node::Stmt(stmt) => {
                self.record_location();
                match stmt {
                    Stmt::Call { .. }
                    | Stmt::Br { .. }
                    | Stmt::Ret { .. }
                    | Stmt::Trap { .. }
                    | Stmt::ExceptionReturn { .. }
                    | Stmt::BrIndirect { .. }
                    | Stmt::Switch { .. } => self.leave(stmt.clone()),
                    Stmt::Brif { .. } | Stmt::BrifFlags { .. } => {
                        self.push(stmt.clone());
                        let next = self.fresh_address();
                        self.blocks.push(Block {
                            start: next,
                            stmts: Vec::new(),
                        });
                    }
                    _ => self.push(stmt.clone()),
                }
            }
            Node::Label(address) => self.begin(*address),
            Node::Break { at } => self.leave(Stmt::Br {
                target: exit,
                at: *at,
            }),
            Node::Continue { at } => self.leave(Stmt::Br {
                target: repeat,
                at: *at,
            }),
            Node::If {
                cond,
                lhs,
                rhs,
                then,
                els,
                ..
            } => {
                let (taken, join) = (self.fresh_address(), self.fresh_address());
                self.branch(*cond, lhs, rhs, taken, node.origin());
                self.nodes(els, exit, repeat);
                self.leave(Stmt::Br {
                    target: Some(join),
                    at: None,
                });
                self.begin(taken);
                self.nodes(then, exit, repeat);
                self.begin(join);
            }
            Node::Forever { body } => {
                let (header, after) = (self.fresh_address(), self.fresh_address());
                self.begin(header);
                self.nodes(body, Some(after), Some(header));
                self.leave(Stmt::Br {
                    target: Some(header),
                    at: None,
                });
                self.begin(after);
            }
            Node::While {
                prefix,
                cond,
                lhs,
                rhs,
                body,
                ..
            } => {
                let (header, after) = (self.fresh_address(), self.fresh_address());
                self.begin(header);
                self.nodes(prefix, Some(after), Some(header));
                self.branch(cond.invert(), lhs, rhs, after, node.origin());
                self.nodes(body, Some(after), Some(header));
                self.leave(Stmt::Br {
                    target: Some(header),
                    at: None,
                });
                self.begin(after);
            }
            Node::DoWhile {
                cond,
                lhs,
                rhs,
                body,
                ..
            } => {
                let (header, test, after) = (
                    self.fresh_address(),
                    self.fresh_address(),
                    self.fresh_address(),
                );
                self.begin(header);
                self.nodes(body, Some(after), Some(test));
                self.begin(test);
                self.branch(*cond, lhs, rhs, header, node.origin());
                self.begin(after);
            }
            Node::Switch {
                index,
                arms,
                default,
                ..
            } => {
                let after = self.fresh_address();
                let labels: Vec<u64> = arms.iter().map(|_| self.fresh_address()).collect();
                let fallback = default.as_ref().map(|_| self.fresh_address());
                let cases = arms
                    .iter()
                    .zip(&labels)
                    .flat_map(|((values, _), label)| {
                        values.iter().map(move |value| (*value, *label))
                    })
                    .collect();
                self.record_location();
                self.leave(Stmt::Switch {
                    index: index.clone(),
                    cases,
                    default: Some(fallback.unwrap_or(after)),
                    at: node.origin(),
                });
                // An arm that does not leave falls into the next one, as in C.
                for ((_, body), label) in arms.iter().zip(&labels) {
                    self.begin(*label);
                    self.nodes(body, Some(after), repeat);
                }
                if let (Some(body), Some(label)) = (default, fallback) {
                    self.begin(label);
                    self.nodes(body, Some(after), repeat);
                }
                self.begin(after);
            }
        }
    }
}

pub fn lower(ir: &FunctionIr, nodes: &[Node]) -> FunctionIr {
    lowered(ir, nodes).0
}

fn lowered(ir: &FunctionIr, nodes: &[Node]) -> (FunctionIr, Vec<(usize, usize)>) {
    // Execution starts in an empty block that falls into the code.
    let mut lowering = Lowering {
        blocks: Vec::new(),
        next: SYNTHETIC,
        locations: Vec::new(),
        used: ir.blocks.iter().map(|block| block.start).collect(),
    };
    let start = lowering.fresh_address();
    lowering.blocks.push(Block {
        start,
        stmts: Vec::new(),
    });
    lowering.nodes(nodes, None, None);
    lowering.push(Stmt::Trap { at: None });
    let mut lowered = ir.clone();
    lowered.blocks = lowering.blocks;
    (lowered, lowering.locations)
}

/// Splits independent values after all control-flow transformations have finished.
pub fn split_variables(ir: &FunctionIr, nodes: &mut Vec<Node>) -> FunctionIr {
    let Some((mut lowered, locations)) = split_variables_before_copy_coalescing(ir, nodes) else {
        return ir.clone();
    };
    let types = vlk_analysis::analysis::variables::types(&lowered);
    coalesce_render_variables(&mut lowered, nodes, &locations, &types);
    lowered
}

pub(crate) fn split_variables_before_copy_coalescing(
    ir: &FunctionIr,
    nodes: &mut Vec<Node>,
) -> Option<(FunctionIr, Vec<(usize, usize)>)> {
    if !vlk_analysis::passes::printed_variables::splits(ir) {
        return None;
    }
    let (mut lowered, mut locations) = lowered(ir, nodes);
    let statements =
        vlk_analysis::passes::printed_variables::split(ir, &mut lowered, &mut locations);
    rewrite(nodes, &mut statements.into_iter());
    Some((lowered, locations))
}

pub(crate) fn coalesce_render_variables(
    lowered: &mut FunctionIr,
    nodes: &mut Vec<Node>,
    locations: &[(usize, usize)],
    types: &std::collections::BTreeMap<u16, vlk_types::types::CType>,
) {
    if let Some(statements) =
        vlk_analysis::passes::printed_variables::coalesce(lowered, locations, types)
    {
        rewrite(nodes, &mut statements.into_iter());
    }
}

fn rewrite(nodes: &mut Vec<Node>, statements: &mut impl Iterator<Item = (Stmt, bool)>) {
    let mut index = 0;
    while index < nodes.len() {
        match &mut nodes[index] {
            Node::Stmt(stmt) => {
                let (mut renamed, remove) = statements.next().expect("recorded statement");
                if remove {
                    nodes.remove(index);
                    continue;
                }
                for (operand, value) in stmt.operands_mut().into_iter().zip(renamed.operands()) {
                    *operand = value.clone();
                }
                for (dest, renamed) in vlk_ir::ir::visit::statement_destinations_mut(stmt)
                    .into_iter()
                    .zip(vlk_ir::ir::visit::statement_destinations_mut(&mut renamed))
                {
                    dest.index = renamed.index;
                }
            }
            Node::If {
                lhs,
                rhs,
                then,
                els,
                ..
            } => {
                rewrite_test(lhs, rhs, statements);
                rewrite(els, statements);
                rewrite(then, statements);
            }
            Node::While {
                prefix,
                lhs,
                rhs,
                body,
                ..
            } => {
                rewrite(prefix, statements);
                rewrite_test(lhs, rhs, statements);
                rewrite(body, statements);
            }
            Node::DoWhile { lhs, rhs, body, .. } => {
                rewrite(body, statements);
                rewrite_test(lhs, rhs, statements);
            }
            Node::Forever { body } => rewrite(body, statements),
            Node::Switch {
                index,
                arms,
                default,
                ..
            } => {
                let Some((Stmt::Switch { index: renamed, .. }, false)) = statements.next() else {
                    unreachable!("recorded switch");
                };
                *index = renamed;
                for (_, body) in arms {
                    rewrite(body, statements);
                }
                if let Some(body) = default {
                    rewrite(body, statements);
                }
            }
            Node::Label(_) | Node::Break { .. } | Node::Continue { .. } => {}
        }
        index += 1;
    }
}

fn rewrite_test(
    lhs: &mut Expr,
    rhs: &mut Expr,
    statements: &mut impl Iterator<Item = (Stmt, bool)>,
) {
    let Some((Stmt::Brif { lhs: a, rhs: b, .. }, false)) = statements.next() else {
        unreachable!("recorded condition");
    };
    *lhs = a;
    *rhs = b;
}
