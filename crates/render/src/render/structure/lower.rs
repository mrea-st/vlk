//! Structured code as blocks for value analysis and behavior checks. Labels
//! keep their addresses; the joins and exits the structure implies take
//! addresses of their own.

use super::Node;
use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::function::Code;
use vlk_ir::ir::{Block, Cond, Expr, FunctionIr, Stmt, StmtKind};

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
        self.push(Stmt::branch(start));
        self.blocks.push(Block {
            start,
            stmts: Vec::new(),
        });
    }

    fn branch(
        &mut self,
        cond: Cond,
        width: u8,
        lhs: &Expr,
        rhs: &Expr,
        target: u64,
        at: Option<u64>,
    ) {
        self.record_location();
        self.push(Stmt::branch_if(cond, width, lhs.clone(), rhs.clone(), target).with_origin(at));
        let next = self.fresh_address();
        self.blocks.push(Block {
            start: next,
            stmts: Vec::new(),
        });
    }

    /// Leaves for a place of the loop around, which a statement outside any loop has none of.
    fn leave_to(&mut self, target: Option<u64>, at: Option<u64>) {
        let stmt = target.map_or_else(
            || Stmt::unsupported("a loop exit outside a loop"),
            Stmt::branch,
        );
        self.leave(stmt.with_origin(at));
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
                match &stmt.kind {
                    StmtKind::Call(_)
                    | StmtKind::Br { .. }
                    | StmtKind::Ret { .. }
                    | StmtKind::Trap(_)
                    | StmtKind::ExceptionReturn
                    | StmtKind::BrIndirect { .. }
                    | StmtKind::Switch { .. } => self.leave(stmt.clone()),
                    StmtKind::Brif { .. } | StmtKind::BrifFlags { .. } => {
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
            Node::Break { at } => self.leave_to(exit, *at),
            Node::Continue { at } => self.leave_to(repeat, *at),
            Node::If {
                cond,
                width,
                lhs,
                rhs,
                then,
                els,
                ..
            } => {
                let (taken, join) = (self.fresh_address(), self.fresh_address());
                self.branch(*cond, *width, lhs, rhs, taken, node.origin());
                self.nodes(els, exit, repeat);
                self.leave(Stmt::branch(join));
                self.begin(taken);
                self.nodes(then, exit, repeat);
                self.begin(join);
            }
            Node::Forever { body } => {
                let (header, after) = (self.fresh_address(), self.fresh_address());
                self.begin(header);
                self.nodes(body, Some(after), Some(header));
                self.leave(Stmt::branch(header));
                self.begin(after);
            }
            Node::While {
                prefix,
                cond,
                width,
                lhs,
                rhs,
                body,
                ..
            } => {
                let (header, after) = (self.fresh_address(), self.fresh_address());
                self.begin(header);
                self.nodes(prefix, Some(after), Some(header));
                self.branch(cond.invert(), *width, lhs, rhs, after, node.origin());
                self.nodes(body, Some(after), Some(header));
                self.leave(Stmt::branch(header));
                self.begin(after);
            }
            Node::DoWhile {
                cond,
                width,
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
                self.branch(*cond, *width, lhs, rhs, header, node.origin());
                self.begin(after);
            }
            Node::Switch {
                width,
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
                self.leave(Stmt {
                    at: node.origin(),
                    kind: StmtKind::Switch {
                        width: *width,
                        index: index.clone(),
                        cases,
                        default: Some(fallback.unwrap_or(after)),
                        open: false,
                    },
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

/// The structured code `nodes` of `ir` as blocks, its landing pads reached from the calls
/// it holds.
pub(crate) fn printed(ir: &FunctionIr, nodes: &[Node]) -> FunctionIr {
    let mut printed = lower(ir, nodes);
    vlk_analysis::passes::printed_variables::exception_edges(ir, &mut printed);
    printed
}

fn lowered(ir: &FunctionIr, nodes: &[Node]) -> (FunctionIr, Vec<(usize, usize)>) {
    let mut used: rustc_hash::FxHashSet<u64> =
        ir.code.blocks.iter().map(|block| block.start).collect();
    super::node::for_each(nodes, &mut |node| {
        if let Node::Label(label) = node {
            used.insert(*label);
        }
    });
    // Execution starts in an empty block that falls into the code.
    let mut lowering = Lowering {
        blocks: Vec::new(),
        next: SYNTHETIC,
        locations: Vec::new(),
        used,
    };
    let start = lowering.fresh_address();
    lowering.blocks.push(Block {
        start,
        stmts: Vec::new(),
    });
    lowering.nodes(nodes, None, None);
    lowering.push(Stmt::trap());
    (with_blocks(ir, lowering.blocks), lowering.locations)
}

/// `ir` with `blocks` as its code.
fn with_blocks(ir: &FunctionIr, blocks: Vec<Block>) -> FunctionIr {
    FunctionIr {
        code: Code {
            blocks: blocks.into(),
            landing_pads: ir.code.landing_pads.clone(),
            variable_registers: ir.code.variable_registers.clone(),
            debug_registers: ir.code.debug_registers.clone(),
            addresses: ir.code.addresses.clone(),
            constant_tables: ir.code.constant_tables.clone(),
        },
        name: ir.name.clone(),
        declaration: ir.declaration.clone(),
        types: ir.types.clone(),
        frame: ir.frame.clone(),
        calls: ir.calls.clone(),
        ..*ir
    }
}

/// Splits independent values after all control-flow transformations have finished.
pub fn split_variables(ir: &FunctionIr, nodes: &mut Vec<Node>) -> FunctionIr {
    let Some((mut lowered, locations)) =
        split_variables_before_copy_coalescing(ir, nodes, &mut None)
    else {
        return ir.clone();
    };
    let types = vlk_analysis::types::variables::types(&lowered);
    coalesce_render_variables(&mut lowered, nodes, &locations, &types, &mut None);
    lowered
}

pub(crate) fn split_variables_before_copy_coalescing(
    ir: &FunctionIr,
    nodes: &mut Vec<Node>,
    writes: &mut Option<Writes>,
) -> Option<(FunctionIr, Vec<(usize, usize)>)> {
    if !vlk_analysis::passes::printed_variables::splits(ir) {
        return None;
    }
    let (mut lowered, mut locations) = lowered(ir, nodes);
    let statements =
        vlk_analysis::passes::printed_variables::split(ir, &mut lowered, &mut locations);
    rewrite(nodes, &mut statements.into_iter(), writes);
    Some((lowered, locations))
}

/// Whether any variables were coalesced.
pub(crate) fn coalesce_render_variables(
    lowered: &mut FunctionIr,
    nodes: &mut Vec<Node>,
    locations: &[(usize, usize)],
    types: &std::collections::BTreeMap<RegisterIndex, vlk_types::types::CType>,
    writes: &mut Option<Writes>,
) -> bool {
    let coalesced = vlk_analysis::passes::printed_variables::coalesce(lowered, locations, types);
    let Some(statements) = coalesced else {
        return false;
    };
    let mut joined = writes.is_some().then(Writes::new);
    rewrite(nodes, &mut statements.into_iter(), &mut joined);
    if let (Some(writes), Some(joined)) = (writes, joined) {
        let joined: FxHashMap<_, _> = joined.into_iter().map(|(_, of, to)| (of, to)).collect();
        for (_, _, variable) in writes {
            *variable = joined.get(variable).copied().unwrap_or(*variable);
        }
    }
    true
}

/// Which variable each write is of, by its instruction and the variable it was of before.
pub(crate) type Writes = Vec<(u64, RegisterIndex, RegisterIndex)>;

/// The writes of a function whose variables stay as they are.
pub(crate) fn unsplit(ir: &FunctionIr) -> Writes {
    let statements = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let instructions = statements.filter_map(|stmt| Some((stmt.at?, stmt)));
    let writes = instructions.flat_map(|(at, stmt)| {
        let destinations = vlk_ir::ir::visit::statement_destinations(stmt);
        destinations.map(move |dest| (at, dest.index, dest.index))
    });
    writes.collect()
}

/// Puts `statements` in place of those of `nodes`, and notes in `writes` what they write.
fn rewrite(
    nodes: &mut Vec<Node>,
    statements: &mut impl Iterator<Item = (Stmt, bool)>,
    writes: &mut Option<Writes>,
) {
    let mut index = 0;
    while index < nodes.len() {
        match &mut nodes[index] {
            Node::Stmt(stmt) => {
                let (mut renamed, remove) = statements.next().expect("recorded statement");
                if let (Some(writes), Some(at)) = (writes.as_mut(), stmt.at) {
                    let before = vlk_ir::ir::visit::statement_destinations(stmt);
                    let after = vlk_ir::ir::visit::statement_destinations(&renamed);
                    let both = before.zip(after);
                    writes.extend(both.map(|(before, after)| (at, before.index, after.index)));
                }
                if remove {
                    nodes.remove(index);
                    continue;
                }
                for (operand, value) in stmt.operands_mut().into_iter().zip(renamed.operands_mut())
                {
                    std::mem::swap(operand, value);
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
                rewrite(els, statements, writes);
                rewrite(then, statements, writes);
            }
            Node::While {
                prefix,
                lhs,
                rhs,
                body,
                ..
            } => {
                rewrite(prefix, statements, writes);
                rewrite_test(lhs, rhs, statements);
                rewrite(body, statements, writes);
            }
            Node::DoWhile { lhs, rhs, body, .. } => {
                rewrite(body, statements, writes);
                rewrite_test(lhs, rhs, statements);
            }
            Node::Forever { body } => rewrite(body, statements, writes),
            Node::Switch {
                index,
                arms,
                default,
                ..
            } => {
                let Some((
                    Stmt {
                        kind: StmtKind::Switch { index: renamed, .. },
                        ..
                    },
                    false,
                )) = statements.next()
                else {
                    unreachable!("recorded switch");
                };
                *index = renamed;
                for (_, body) in arms {
                    rewrite(body, statements, writes);
                }
                if let Some(body) = default {
                    rewrite(body, statements, writes);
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
    let Some((
        Stmt {
            kind: StmtKind::Brif { lhs: a, rhs: b, .. },
            ..
        },
        false,
    )) = statements.next()
    else {
        unreachable!("recorded condition");
    };
    *lhs = a;
    *rhs = b;
}
