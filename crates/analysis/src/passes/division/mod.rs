//! Divisions by constants, which compilers compute by multiplying and shifting.

mod form;
mod recognize;
mod value;
mod wide;

#[cfg(test)]
mod smt_tests;
#[cfg(test)]
mod tests;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::visit::{children, children_mut, collect_reads};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::Extension;

use crate::passes::copies::expr_size;
use crate::ssa::Ssa;
use form::Found;
use recognize::{Division, Written};
use value::{Graph, Id, Node};
use vlk_ir::ir::frame::MayBeVolatile;

/// Rewrites values that are quotients and remainders by a constant as `x / d` and `x % d`.
/// Says whether there was any.
pub fn recover_divisions(ir: &mut FunctionIr) -> bool {
    crate::observer::checked(
        "passes::division::recover_divisions",
        ir,
        recover_divisions_unchecked,
    )
}

fn recover_divisions_unchecked(ir: &mut FunctionIr) -> bool {
    if !rounds(ir) || !may_have_divisions(ir) {
        return false;
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return false;
    };
    let found = recognize::find(&Values::of(ir, &ssa, false).graph);
    if found.is_empty() {
        return false;
    }
    let values = Values::of(ir, &ssa, true);
    let edits = Rewrite::new(ir, &ssa, &values, &found).edits();
    let any = !edits.replaced.is_empty();
    edits.apply(ir, &values);
    any
}

/// Whether anything in the function is rounded: a part of a value taken other than its low 32
/// bits, or an operation that takes one. Without that [`Graph::may_divide`] finds nothing.
fn rounds(ir: &FunctionIr) -> bool {
    fn cut(bits: u32) -> bool {
        bits < 64 && bits != 32
    }
    fn cuts(expr: &Expr) -> bool {
        let own = match expr {
            Expr::Reg { width, .. } => cut(u32::from(*width)),
            Expr::SignExtend { width, .. } => cut(u32::from(*width) * 8),
            Expr::Select(select) => cut(u32::from(select.width)),
            Expr::Bin { op, rhs, .. } => match op {
                BinOp::And => !matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)),
                // Of what is shifted by a multiple of 8, a narrower integer may be left.
                BinOp::Shl => !matches!(rhs.as_ref(), Expr::Const(count, _) if count % 8 != 0),
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Or | BinOp::Xor => false,
                _ => true,
            },
            Expr::Const(..) | Expr::Load { .. } | Expr::Apply { .. } => false,
        };
        own || (children(expr).into_iter()).any(cuts)
    }
    let mut extensions = ir.declaration.entry_extensions.values();
    extensions.any(|extension| cut(u32::from(extension.bits)))
        || (ir.declaration.ret_type.integer()).is_some_and(|(bits, _)| cut(bits))
        || (ir.code.blocks.iter().flat_map(|block| &block.stmts)).any(|stmt| {
            matches!(&stmt.kind, StmtKind::Assign { dest, .. } if cut(u32::from(dest.width)))
                || (stmt.operands().into_iter()).any(cuts)
        })
}

/// Whether the function has the operations a quotient cannot be computed without: one that
/// scales by more than a shift or by the sign, or a sum of two values and one that rounds.
fn may_have_divisions(ir: &FunctionIr) -> bool {
    let (mut rounds, mut sums) = (false, false);
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
        .any(|expr| {
            may_divide(expr) || {
                rounds |= has(expr, |op| matches!(op, BinOp::And | BinOp::Shr), true);
                sums |= has(expr, |op| matches!(op, BinOp::Add | BinOp::Sub), false);
                rounds && sums
            }
        })
}

/// Whether `expr` has one of the operations, with a constant on the right or without one.
fn has(expr: &Expr, operation: fn(BinOp) -> bool, constant: bool) -> bool {
    matches!(expr, Expr::Bin { op, rhs, .. }
        if operation(*op) && matches!(rhs.as_ref(), Expr::Const(..)) == constant)
        || children(expr)
            .into_iter()
            .any(|child| has(child, operation, constant))
}

/// Whether `expr` has an operation that scales by more than a shift, or by the sign.
fn may_divide(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Bin {
            op: BinOp::Mul
                | BinOp::MulHigh
                | BinOp::MulHighS
                | BinOp::Sar
                | BinOp::DivU
                | BinOp::DivS,
            ..
        } | Expr::Select(_)
    ) || is_sign(expr)
        || children(expr).into_iter().any(may_divide)
}

/// Whether `expr` is the highest bit of an integer.
fn is_sign(expr: &Expr) -> bool {
    matches!(expr, Expr::Bin { op: BinOp::Shr, rhs, .. }
        if matches!(rhs.as_ref(), Expr::Const(7 | 15 | 31 | 63, _)))
}

/// A statement by its block and its position there.
type Place = (usize, usize);

/// Where a value of the SSA form is set.
#[derive(Clone, Copy)]
enum Definition {
    /// At the start of the block, by the paths that meet there or by the caller.
    Start(usize),
    At(Place),
}

/// What each expression of a function computes.
struct Values {
    graph: Graph,
    of: FxHashMap<RegisterIndex, Id>,
    /// Whether the rest is kept, which only a rewrite asks for.
    placed: bool,
    defined: FxHashMap<RegisterIndex, Definition>,
    /// The nodes of each statement's operands and all they contain, outermost first.
    parts: FxHashMap<Place, Vec<Id>>,
    /// The registers that hold a value, with the width they are read at.
    names: FxHashMap<Id, Vec<(RegisterIndex, u8)>>,
    /// The expressions other than registers that compute a value, by their statement and
    /// their number in its parts, those of a block after those of the blocks before it.
    computed: FxHashMap<Id, Vec<(Place, usize)>>,
    /// The part of each returned value that its type keeps.
    returned: FxHashMap<Place, Id>,
}

/// The loads of the frame since its last change, which read the same each time.
type Loaded = FxHashMap<(Id, u8), Id>;

impl Values {
    fn of(ir: &FunctionIr, ssa: &Ssa, placed: bool) -> Self {
        let mut values = Self {
            graph: Graph::default(),
            of: FxHashMap::default(),
            placed,
            defined: FxHashMap::default(),
            parts: FxHashMap::default(),
            names: FxHashMap::default(),
            computed: FxHashMap::default(),
            returned: FxHashMap::default(),
        };
        let extensions = crate::ssa::extended_values(ssa);
        // Nothing is computed from the others.
        let mut read = FxHashSet::default();
        let stmts = ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts);
        for operand in stmts.flat_map(Stmt::operands) {
            collect_reads(operand, &mut read);
        }
        for value in ssa.entry.values().filter(|value| read.contains(value)) {
            let mut node = values.graph.leaf(64);
            if let Some(extension) = extensions.get(value) {
                let (bits, width) = (u32::from(extension.bits), u32::from(extension.width));
                let extended = if extension.signed {
                    values.graph.signed(node, bits)
                } else {
                    values.graph.low(node, bits)
                };
                if width == 64 {
                    node = extended;
                } else {
                    values.graph.assume(node, bits, width, extended);
                }
            }
            values.define(*value, node, Definition::Start(0));
        }
        let kept = match ir.declaration.ret_type.integer() {
            Some((bits, _)) if bits < 64 => Some(bits),
            _ => None,
        };
        let volatile = MayBeVolatile::of(ir);
        let unreachable =
            (1..ir.code.blocks.len()).filter(|block| !ssa.cfg.dominators().reachable(*block));
        let mut pending: Vec<usize> = unreachable.chain([0]).collect();
        let mut parts = Vec::new();
        while let Some(block) = pending.pop() {
            for phi in ssa.phis[block]
                .iter()
                .filter(|phi| read.contains(&phi.value))
            {
                let node = values.graph.leaf(64);
                values.define(phi.value, node, Definition::Start(block));
            }
            let mut loaded = Loaded::default();
            let stmts = ir.code.blocks[block]
                .stmts
                .iter()
                .zip(&ssa.ir.code.blocks[block].stmts);
            for (position, (stmt, renamed)) in stmts.enumerate() {
                let place = (block, position);
                parts.clear();
                for (expr, renamed) in stmt.operands().into_iter().zip(renamed.operands()) {
                    values.read(expr, renamed, place, &volatile, &mut loaded, &mut parts);
                }
                match &renamed.kind {
                    StmtKind::Assign { dest, .. } => {
                        let node = values.graph.low(parts[0], u32::from(dest.width));
                        // The statement's value is what the register then holds.
                        parts[0] = node;
                        values.define(dest.index, node, Definition::At(place));
                    }
                    StmtKind::Ret { .. } => {
                        if let Some(bits) = kept {
                            values
                                .returned
                                .insert(place, values.graph.low(parts[0], bits));
                        }
                    }
                    _ => {
                        loaded.clear();
                        let written = vlk_ir::ir::visit::statement_writes(renamed).into_iter();
                        for value in written.filter(|value| read.contains(value)) {
                            let node = values.graph.leaf(64);
                            values.define(value, node, Definition::At(place));
                        }
                    }
                }
                if placed {
                    values.parts.insert(place, parts.clone());
                }
            }
            pending.extend(ssa.cfg.dominators().children(block));
        }
        values
    }

    /// The values whose low bits `node` is, where those are a whole integer.
    fn holders(&self, node: Id) -> Vec<RegisterIndex> {
        let bits = self.graph.bits(node);
        if recognize::whole(bits) != bits {
            return Vec::new();
        }
        let extended = self.graph.find(Node::Signed(node, bits));
        let cut = match self.graph.node(node) {
            Node::Low(whole, _) => Some(whole),
            _ => None,
        };
        extended
            .into_iter()
            .chain(cut)
            .filter_map(|wide| self.names.get(&wide))
            .flatten()
            .filter(|(_, width)| u32::from(*width) >= bits)
            .map(|(value, _)| *value)
            .collect()
    }

    fn define(&mut self, value: RegisterIndex, node: Id, definition: Definition) {
        self.of.insert(value, node);
        if !self.placed {
            return;
        }
        self.defined.insert(value, definition);
        let width = recognize::whole(self.graph.bits(node)) as u8;
        self.names.entry(node).or_default().push((value, width));
    }

    fn read(
        &mut self,
        expr: &Expr,
        renamed: &Expr,
        place: Place,
        volatile: &MayBeVolatile,
        loaded: &mut Loaded,
        parts: &mut Vec<Id>,
    ) -> Id {
        let at = parts.len();
        parts.push(0);
        // No node is made of more, and none of the arguments of `Expr::Apply`.
        let mut inner = [0; 4];
        let children = children(expr).into_iter().zip(children(renamed));
        for (position, (child, renamed)) in children.enumerate() {
            let node = self.read(child, renamed, place, volatile, loaded, parts);
            if let Some(inner) = inner.get_mut(position) {
                *inner = node;
            }
        }
        let graph = &mut self.graph;
        let node = match expr {
            Expr::Const(value, _) => graph.constant(*value),
            Expr::Reg { width, .. } => {
                let &Expr::Reg { index, .. } = renamed else {
                    unreachable!("renaming keeps the shape of an expression")
                };
                let width = u32::from(*width);
                let node = match self.of.get(&index) {
                    Some(node) => graph.low(*node, width),
                    None => graph.leaf(width),
                };
                if self.placed {
                    let names = self.names.entry(node).or_default();
                    if !names.contains(&(index, width as u8)) {
                        names.push((index, width as u8));
                    }
                }
                node
            }
            Expr::Load { width, signed, .. } => {
                let bits = u32::from(*width) * 8;
                // Each read that may be volatile is its own.
                let whole = if bits > 64 || volatile.reads(expr) {
                    graph.leaf(bits.min(64))
                } else {
                    *loaded
                        .entry((inner[0], *width))
                        .or_insert_with(|| graph.leaf(bits))
                };
                if *signed {
                    graph.signed(whole, bits)
                } else {
                    whole
                }
            }
            Expr::SignExtend { width, .. } => graph.signed(inner[0], u32::from(*width) * 8),
            Expr::Bin { op, width, .. } => graph.bin(*op, u32::from(*width), inner[0], inner[1]),
            Expr::Select(select) => graph.select(
                select.cond,
                u32::from(select.width),
                [inner[0], inner[1]],
                [inner[2], inner[3]],
            ),
            Expr::Apply { .. } => graph.leaf(64),
        };
        parts[at] = node;
        if self.placed && !matches!(expr, Expr::Reg { .. } | Expr::Const(..)) {
            self.computed.entry(node).or_default().push((place, at));
        }
        node
    }
}

/// How a statement refers to the dividend of a division.
#[derive(Clone)]
enum Dividend {
    Register(RegisterIndex),
    /// A temporary that keeps it.
    Kept(Kept),
    /// The expression that computes it, in the same statement.
    Computed(Expr),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kept {
    /// What the value of the SSA form was when it was set.
    Value(RegisterIndex, u8),
    /// What an expression first computes at a statement.
    Node(Id, Place),
    /// The low part that an expression at a statement extends by its sign.
    Extended(Id, Place),
}

/// What changes in a function.
#[derive(Default)]
struct Edits {
    /// The expressions replaced, by their number in the statement's parts.
    replaced: FxHashMap<Place, Vec<(usize, Expr)>>,
    /// The temporaries set before a statement.
    kept: Vec<(Place, Stmt)>,
    /// The values a statement computes that a temporary then holds.
    held: FxHashMap<(Place, Id), Expr>,
}

struct Rewrite<'a> {
    ir: &'a FunctionIr,
    ssa: &'a Ssa,
    values: &'a Values,
    found: &'a Found,
    writes: FxHashMap<RegisterIndex, usize>,
}

impl<'a> Rewrite<'a> {
    fn new(ir: &'a FunctionIr, ssa: &'a Ssa, values: &'a Values, found: &'a Found) -> Self {
        let mut writes = FxHashMap::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                *writes.entry(register).or_default() += 1;
            });
        }
        Self {
            ir,
            ssa,
            values,
            found,
            writes,
        }
    }

    fn edits(&self) -> Edits {
        let mut divisions: Vec<(Place, usize, Division, Written)> = Vec::new();
        for (block, code) in self.ssa.ir.code.blocks.iter().enumerate() {
            for (position, stmt) in code.stmts.iter().enumerate() {
                let place = (block, position);
                let mut part = 0;
                for operand in stmt.operands() {
                    self.collect(operand, place, &mut part, &mut divisions);
                }
            }
        }
        // A dividend no register holds is computed in place only where nothing else needs it.
        let mut shared: FxHashMap<Id, bool> = FxHashMap::default();
        for (place, _, division, written) in &divisions {
            let alone = self
                .computed(division.dividend, *place)
                .is_some_and(|(_, computed, _)| computed == *place);
            *shared.entry(division.dividend).or_default() |=
                !alone || written.reads_the_dividend_twice();
        }
        let mut edits = Edits::default();
        let mut temporaries = None;
        let mut kept: FxHashMap<Kept, RegisterIndex> = FxHashMap::default();
        for (place, part, division, written) in divisions {
            let shared = shared[&division.dividend];
            let Some(dividend) = self.dividend(&division, place, shared) else {
                continue;
            };
            let width = recognize::whole(division.bits) as u8;
            let dividend = match dividend {
                Dividend::Register(register) => Expr::reg(register, width),
                Dividend::Computed(expr) => expr,
                Dividend::Kept(what) => {
                    let temporary = match kept.get(&what) {
                        Some(temporary) => *temporary,
                        None => {
                            let unused = temporaries.get_or_insert_with(|| {
                                let mut unused = vlk_ir::ir::visit::unused_temporaries(self.ir);
                                unused.reverse();
                                unused
                            });
                            let Some(temporary) = unused.pop() else {
                                continue;
                            };
                            self.keep(what, temporary, width, &mut edits);
                            kept.insert(what, temporary);
                            temporary
                        }
                    };
                    Expr::reg(temporary, width)
                }
            };
            let mut left = None;
            let read = match &self.ir.code.blocks[place.0].stmts[place.1].kind {
                StmtKind::Assign { dest, .. } if part == 0 => u32::from(dest.width),
                StmtKind::Ret { .. } if part == 0 => {
                    let extension = self
                        .ir
                        .declaration
                        .convention
                        .result_extension(&self.ir.declaration.ret_type);
                    match (extension, self.ir.declaration.ret_type.integer()) {
                        (Some(extension), _) if division.width >= u32::from(extension.width) => {
                            u32::from(extension.width)
                        }
                        (_, Some((bits, _))) if bits < 64 => {
                            left = extension;
                            bits.max(8)
                        }
                        _ => 64,
                    }
                }
                _ => 64,
            };
            let mut replacement = expression(&dividend, &division, &written, read);
            // The convention has the callee extend the bits its type keeps.
            if let Some(extension) = left {
                replacement = extended(replacement, extension);
            }
            edits
                .replaced
                .entry(place)
                .or_default()
                .push((part, replacement));
        }
        edits
    }

    /// The outermost quotients and remainders in an expression.
    fn collect(
        &self,
        expr: &Expr,
        place: Place,
        part: &mut usize,
        divisions: &mut Vec<(Place, usize, Division, Written)>,
    ) {
        let at = *part;
        let node = self.values.parts[&place][at];
        // A caller reads no more of a result than its type keeps.
        let node = match self.values.returned.get(&place) {
            Some(returned) if at == 0 && !self.is_written(node) => *returned,
            _ => node,
        };
        if let Some(division) = self.found.get(&node)
            && let Some(written) = division.written
            && !self.found_within(expr, node, place, at)
        {
            divisions.push((place, at, *division, written));
            *part += expr_size(expr);
            return;
        }
        *part += 1;
        for child in children(expr) {
            self.collect(child, place, part, divisions);
        }
    }

    fn is_written(&self, node: Id) -> bool {
        self.found
            .get(&node)
            .is_some_and(|division| division.written.is_some())
    }

    /// Whether the expression, `node` at `at` among the parts of the statement, only reads a
    /// quotient or remainder that is found where it is computed, at its width or another.
    fn found_within(&self, expr: &Expr, mut node: Id, place: Place, at: usize) -> bool {
        let inner = match expr {
            Expr::Reg { index, .. } => {
                return self
                    .values
                    .of
                    .get(index)
                    .is_some_and(|value| self.is_written(*value));
            }
            Expr::SignExtend { value, .. } => value,
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(..)) => lhs,
            _ => return false,
        };
        let read = self.values.parts[&place][at + 1];
        while node != read {
            let (Node::Low(inner, _) | Node::Signed(inner, _)) = self.values.graph.node(node)
            else {
                return false;
            };
            node = inner;
        }
        self.is_written(read) || self.found_within(inner, read, place, at + 1)
    }

    fn dividend(&self, division: &Division, place: Place, shared: bool) -> Option<Dividend> {
        let node = division.dividend;
        let names = self.values.names.get(&node).map_or(&[][..], Vec::as_slice);
        let mut names = names.iter().filter(|(value, _)| self.is_set(*value, place));
        if let Some((value, _)) = names
            .clone()
            .find(|(value, _)| self.available(*value, place))
        {
            return Some(Dividend::Register(self.ssa.register_of(*value)));
        }
        let whole = recognize::whole(division.bits) as u8;
        let mut holders = self.values.holders(node);
        holders.retain(|value| self.is_set(*value, place));
        if let Some(value) = holders.iter().find(|value| self.available(**value, place)) {
            return Some(Dividend::Register(self.ssa.register_of(*value)));
        }
        if let Some((value, width)) = names.next() {
            return Some(Dividend::Kept(Kept::Value(*value, *width)));
        }
        let Some((computed, at, expr)) = self.computed(node, place) else {
            let value = *holders.first()?;
            return Some(Dividend::Kept(Kept::Value(value, whole)));
        };
        Some(if shared && computed == node {
            Dividend::Kept(Kept::Node(node, at))
        } else if shared {
            Dividend::Kept(Kept::Extended(computed, at))
        } else if computed == node || division.signed {
            Dividend::Computed(expr.clone())
        } else {
            let low = Expr::number(mask(division.bits));
            Dividend::Computed(Expr::bin(BinOp::And, expr.clone(), low))
        })
    }

    /// The expression that computes `node` on every way to the statement at `place` or in it,
    /// or that extends it by its sign, as a signed load does what it reads: the value of the
    /// expression, its place and itself.
    fn computed(&self, node: Id, place: Place) -> Option<(Id, Place, &'a Expr)> {
        let graph = &self.values.graph;
        let extended = || graph.find(Node::Signed(node, graph.bits(node)));
        let find = |id: Id| {
            let places = self.values.computed.get(&id)?;
            let (at, part) = places.iter().find(|(at, _)| {
                if at.0 == place.0 {
                    at.1 <= place.1
                } else {
                    self.dominates(at.0, place.0)
                }
            })?;
            let mut part = *part;
            let operands = self.ir.code.blocks[at.0].stmts[at.1].operands();
            let expr = operands
                .into_iter()
                .find_map(|operand| numbered(operand, &mut part))?;
            Some((id, *at, expr))
        };
        find(node).or_else(|| find(extended()?))
    }

    fn dominates(&self, block: usize, other: usize) -> bool {
        self.ssa.cfg.dominators().dominates(block, other)
    }

    /// Whether the value is set on every way to the statement at `place`.
    fn is_set(&self, value: RegisterIndex, place: Place) -> bool {
        match self.values.defined.get(&value) {
            Some(Definition::Start(block)) => self.dominates(*block, place.0),
            Some(Definition::At(at)) if at.0 == place.0 => at.1 < place.1,
            Some(Definition::At(at)) => self.dominates(at.0, place.0),
            None => false,
        }
    }

    /// Whether the register of a value set before the statement at `place` still holds it
    /// where that starts.
    fn available(&self, value: RegisterIndex, (block, position): Place) -> bool {
        let register = self.ssa.register_of(value);
        let written = self.writes.get(&register).copied().unwrap_or(0);
        let defined = self.values.defined.get(&value).copied();
        let alone = match defined {
            Some(Definition::At(_)) => written == 1,
            Some(Definition::Start(0)) => written == 0,
            _ => false,
        };
        if alone {
            return true;
        }
        let stmts = &self.ir.code.blocks[block].stmts[..position];
        let writes = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register);
        if let Some(last) = stmts.iter().rposition(writes) {
            return matches!(defined, Some(Definition::At(place)) if place == (block, last));
        }
        // Nothing here writes the register, so a read of the value anywhere up to the
        // statement shows that the block starts with it.
        self.ssa.phis[block].iter().any(|phi| phi.value == value)
            || self.ssa.ir.code.blocks[block].stmts[..=position]
                .iter()
                .flat_map(Stmt::operands)
                .any(|operand| vlk_ir::ir::visit::count_register(operand, value) > 0)
    }

    fn keep(&self, what: Kept, temporary: RegisterIndex, width: u8, edits: &mut Edits) {
        let (place, value) = match what {
            Kept::Value(value, width) => {
                let place = match self.values.defined[&value] {
                    Definition::Start(block) => (block, 0),
                    Definition::At((block, position)) => (block, position + 1),
                };
                (place, Expr::reg(self.ssa.register_of(value), width))
            }
            Kept::Node(node, place) | Kept::Extended(node, place) => {
                let (_, _, expr) = self
                    .computed(node, place)
                    .expect("the statement that computes it");
                let held = Expr::reg(temporary, width);
                let held = match what {
                    Kept::Extended(..) => Expr::SignExtend {
                        value: Box::new(held),
                        width: width / 8,
                    },
                    _ => held,
                };
                edits.held.insert((place, node), held);
                (place, expr.clone())
            }
        };
        let copy = Stmt::assign(
            RegRef {
                index: temporary,
                width,
            },
            value,
        );
        edits.kept.push((place, copy));
    }
}

/// The part of `expr` with the number `part`, counted from `expr` itself, outermost first;
/// where it has none, `part` is what is left to count.
fn numbered<'e>(expr: &'e Expr, part: &mut usize) -> Option<&'e Expr> {
    if *part == 0 {
        return Some(expr);
    }
    *part -= 1;
    children(expr)
        .into_iter()
        .find_map(|child| numbered(child, part))
}

/// What `written` says of the dividend, for a reader of its low `read` bits.
fn expression(dividend: &Expr, division: &Division, written: &Written, read: u32) -> Expr {
    let divisor = i128::from(division.divisor);
    let divided =
        |divisor, remainder, read| divided(dividend.clone(), division, divisor, remainder, read);
    if written.alone(division.signed) {
        let remainder = written.quotients == 0;
        let divisor = if written.quotients < 0 {
            -divisor
        } else {
            divisor
        };
        return divided(divisor, remainder, read);
    }
    let number = if division.signed && division.bits < division.width {
        Expr::SignExtend {
            value: Box::new(dividend.clone()),
            width: (division.bits / 8) as u8,
        }
    } else {
        dividend.clone()
    };
    let mut terms = Vec::new();
    if written.dividends != 0 {
        terms.push((written.dividends, number));
    }
    if written.quotients != 0 {
        terms.push((written.quotients, divided(divisor, false, 64)));
    }
    if written.remainders != 0 {
        terms.push((written.remainders, divided(divisor, true, 64)));
    }
    // What is added comes before what is taken away.
    terms.sort_by_key(|(times, _)| *times < 0);
    let sum = terms
        .into_iter()
        .fold(None, |sum, (times, value)| {
            let value = match times.unsigned_abs() {
                1 => value,
                times => Expr::bin(BinOp::Mul, value, Expr::number(times as u64)),
            };
            Some(match (sum, times < 0) {
                (None, false) => value,
                (sum, true) => Expr::bin(BinOp::Sub, sum.unwrap_or(Expr::number(0)), value),
                (Some(sum), false) => Expr::bin(BinOp::Add, sum, value),
            })
        })
        .unwrap_or(Expr::number(0));
    if division.width < 64 && division.width < read {
        Expr::bin(BinOp::And, sum, Expr::number(mask(division.width)))
    } else {
        sum
    }
}

fn extended(value: Expr, extension: Extension) -> Expr {
    if extension.signed {
        Expr::SignExtend {
            value: Box::new(value),
            width: extension.bits / 8,
        }
    } else {
        Expr::bin(
            BinOp::And,
            value,
            Expr::number(mask(u32::from(extension.bits))),
        )
    }
}

/// The quotient or remainder, for a reader of its low `read` bits.
fn divided(dividend: Expr, division: &Division, divisor: i128, remainder: bool, read: u32) -> Expr {
    let op = match (division.signed, remainder) {
        (false, false) => BinOp::DivU,
        (false, true) => BinOp::ModU,
        (true, false) => BinOp::DivS,
        (true, true) => BinOp::ModS,
    };
    let divisor = divisor as u64;
    let extended = |value: Expr| Expr::SignExtend {
        value: Box::new(value),
        width: (division.bits / 8) as u8,
    };
    let (value, bits) = if division.signed && division.bits < 32 {
        // C divides narrow integers as `int`.
        (
            Expr::op(op, 64, extended(dividend), Expr::number(divisor)),
            64,
        )
    } else {
        let divisor = Expr::number(divisor & mask(division.bits));
        let value = Expr::op(op, recognize::whole(division.bits) as u8, dividend, divisor);
        if division.signed && division.bits < division.width.min(read) {
            (extended(value), 64)
        } else {
            (value, division.bits)
        }
    };
    if division.width < bits && division.width < read {
        Expr::bin(BinOp::And, value, Expr::number(mask(division.width)))
    } else {
        value
    }
}

impl Edits {
    fn apply(self, ir: &mut FunctionIr, values: &Values) {
        let mut changed: Vec<Place> = self.replaced.keys().copied().collect();
        changed.extend(self.held.keys().map(|(place, _)| *place));
        changed.sort_unstable();
        changed.dedup();
        for place in changed {
            let replaced = self.replaced.get(&place).map_or(&[][..], Vec::as_slice);
            let parts = &values.parts[&place];
            let mut part = 0;
            let mut replace = |at: usize| {
                replaced
                    .iter()
                    .find(|(part, _)| *part == at)
                    .map(|(_, expr)| expr)
                    .or_else(|| self.held.get(&(place, parts[at])))
                    .cloned()
            };
            for operand in ir.code.blocks[place.0].stmts[place.1].operands_mut() {
                replace_parts(operand, &mut part, &mut replace);
            }
        }
        let mut kept = self.kept;
        // From the end, so that the places before stay what they are.
        kept.sort_by_key(|(place, _)| std::cmp::Reverse(*place));
        for ((block, position), stmt) in kept {
            ir.code.blocks[block].stmts.insert(position, stmt);
        }
    }
}

fn replace_parts(
    expr: &mut Expr,
    part: &mut usize,
    replace: &mut impl FnMut(usize) -> Option<Expr>,
) {
    let at = *part;
    if let Some(replacement) = replace(at) {
        *part += expr_size(expr);
        *expr = replacement;
        return;
    }
    *part += 1;
    for child in children_mut(expr) {
        replace_parts(child, part, replace);
    }
}
