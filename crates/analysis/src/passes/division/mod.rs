//! Divisions by constants, which compilers compute by multiplying and shifting.

mod form;
mod recognize;
mod value;
mod wide;

#[cfg(test)]
mod smt_tests;
#[cfg(test)]
mod tests;

use rustc_hash::FxHashMap;

use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::visit::{children, children_mut};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind};

use crate::passes::frame::reads_outside_frame;
use crate::ssa::Ssa;
use form::Found;
use recognize::Division;
use value::{Graph, Id, Node};

/// Rewrites values that are quotients and remainders by a constant as `x / d` and `x % d`.
pub fn recover_divisions(ir: &mut FunctionIr) {
    crate::passes::checked(
        "passes::division::recover_divisions",
        ir,
        recover_divisions_unchecked,
    )
}

fn recover_divisions_unchecked(ir: &mut FunctionIr) {
    let stmts = || ir.blocks.iter().flat_map(|block| &block.stmts);
    if !stmts().flat_map(Stmt::operands).any(may_divide) {
        return;
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return;
    };
    let values = Values::of(ir, &ssa);
    let found = recognize::find(&values.graph);
    if found.is_empty() {
        return;
    }
    let edits = Rewrite::new(ir, &ssa, &values, &found).edits();
    edits.apply(ir, &values);
}

/// Whether `expr` has an operation a quotient cannot be computed without.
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
        }
    ) || children(expr).into_iter().any(may_divide)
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
    of: FxHashMap<u16, Id>,
    defined: FxHashMap<u16, Definition>,
    /// The nodes of each statement's operands and all they contain, outermost first.
    parts: FxHashMap<Place, Vec<Id>>,
    /// The registers that hold a value, with the width they are read at.
    names: FxHashMap<Id, Vec<(u16, u8)>>,
    /// The expressions other than registers that compute a value, by their statement and
    /// their number in its parts, those of a block after those of the blocks before it.
    computed: FxHashMap<Id, Vec<(Place, usize)>>,
}

/// The loads of the frame since its last change, which read the same each time.
type Loaded = FxHashMap<(Id, u8), Id>;

impl Values {
    fn of(ir: &FunctionIr, ssa: &Ssa) -> Self {
        let mut values = Self {
            graph: Graph::default(),
            of: FxHashMap::default(),
            defined: FxHashMap::default(),
            parts: FxHashMap::default(),
            names: FxHashMap::default(),
            computed: FxHashMap::default(),
        };
        // An extension that ends below 64 bits says nothing of the bits above it.
        let mut extended = crate::ssa::extended_values(ssa);
        extended.retain(|_, extension| extension.width == 64);
        for value in ssa.entry.values() {
            let mut node = values.graph.leaf(64);
            if let Some(extension) = extended.get(value) {
                let bits = u32::from(extension.bits);
                node = if extension.signed {
                    values.graph.signed(node, bits)
                } else {
                    values.graph.low(node, bits)
                };
            }
            values.define(*value, node, Definition::Start(0));
        }
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        let unreachable =
            (1..ir.blocks.len()).filter(|block| !ssa.cfg.dominators().reachable(*block));
        let mut pending: Vec<usize> = unreachable.chain([0]).collect();
        while let Some(block) = pending.pop() {
            for phi in &ssa.phis[block] {
                let node = values.graph.leaf(64);
                values.define(phi.value, node, Definition::Start(block));
            }
            let mut loaded = Loaded::default();
            let stmts = ir.blocks[block]
                .stmts
                .iter()
                .zip(&ssa.ir.blocks[block].stmts);
            for (position, (stmt, renamed)) in stmts.enumerate() {
                let place = (block, position);
                let mut parts = Vec::new();
                for (expr, renamed) in stmt.operands().into_iter().zip(renamed.operands()) {
                    values.read(expr, renamed, place, sp, &mut loaded, &mut parts);
                }
                match &renamed.kind {
                    StmtKind::Assign { dest, .. } => {
                        let node = values.graph.low(parts[0], u32::from(dest.width));
                        // The statement's value is what the register then holds.
                        parts[0] = node;
                        values.define(dest.index, node, Definition::At(place));
                    }
                    _ => {
                        loaded.clear();
                        for value in vlk_ir::ir::visit::statement_writes(renamed) {
                            let node = values.graph.leaf(64);
                            values.define(value, node, Definition::At(place));
                        }
                    }
                }
                values.parts.insert(place, parts);
            }
            pending.extend(ssa.cfg.dominators().children(block));
        }
        values
    }

    fn define(&mut self, value: u16, node: Id, definition: Definition) {
        self.of.insert(value, node);
        self.defined.insert(value, definition);
        let width = recognize::whole(self.graph.bits(node)) as u8;
        self.names.entry(node).or_default().push((value, width));
    }

    fn read(
        &mut self,
        expr: &Expr,
        renamed: &Expr,
        place: Place,
        sp: u16,
        loaded: &mut Loaded,
        parts: &mut Vec<Id>,
    ) -> Id {
        let at = parts.len();
        parts.push(0);
        let mut inner = Vec::new();
        for (child, renamed) in children(expr).into_iter().zip(children(renamed)) {
            inner.push(self.read(child, renamed, place, sp, loaded, parts));
        }
        let graph = &mut self.graph;
        let node = match expr {
            Expr::Const(value, _) => graph.constant(*value),
            Expr::Reg { width, .. } => {
                let &Expr::Reg { index, .. } = renamed else {
                    unreachable!("renaming keeps the shape of an expression")
                };
                let node = match self.of.get(&index) {
                    Some(node) => graph.low(*node, u32::from(*width)),
                    None => graph.leaf(u32::from(*width)),
                };
                let names = self.names.entry(node).or_default();
                if !names.contains(&(index, *width)) {
                    names.push((index, *width));
                }
                node
            }
            Expr::Load { width, signed, .. } => {
                let bits = u32::from(*width) * 8;
                // Memory outside the frame may be volatile: each read of it is its own.
                let whole = if bits > 64 || reads_outside_frame(expr, sp) {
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
            Expr::Select { cond, width, .. } => graph.select(
                *cond,
                u32::from(*width),
                [inner[0], inner[1]],
                [inner[2], inner[3]],
            ),
            Expr::Apply { .. } => graph.leaf(64),
        };
        parts[at] = node;
        if !matches!(expr, Expr::Reg { .. } | Expr::Const(..)) {
            self.computed.entry(node).or_default().push((place, at));
        }
        node
    }
}

/// How a statement refers to the dividend of a division.
#[derive(Clone)]
enum Dividend {
    Register(u16),
    /// A temporary that keeps it.
    Kept(Kept),
    /// The expression that computes it, in the same statement.
    Computed(Expr),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kept {
    /// What the value of the SSA form was when it was set.
    Value(u16, u8),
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
    writes: FxHashMap<u16, usize>,
}

impl<'a> Rewrite<'a> {
    fn new(ir: &'a FunctionIr, ssa: &'a Ssa, values: &'a Values, found: &'a Found) -> Self {
        let mut writes = FxHashMap::default();
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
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
        let mut divisions = Vec::new();
        for (block, code) in self.ssa.ir.blocks.iter().enumerate() {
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
        for (place, _, division) in &divisions {
            let alone = self
                .computed(division.dividend, *place)
                .is_some_and(|(_, computed, _)| computed == *place);
            *shared.entry(division.dividend).or_default() |= !alone;
        }
        let mut edits = Edits::default();
        let mut temporaries = None;
        let mut kept: FxHashMap<Kept, u16> = FxHashMap::default();
        for (place, part, division) in divisions {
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
            let assigned = match &self.ir.blocks[place.0].stmts[place.1].kind {
                StmtKind::Assign { dest, .. } if part == 0 => u32::from(dest.width),
                _ => 64,
            };
            let replacement = divided(dividend, &division, assigned);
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
        divisions: &mut Vec<(Place, usize, Division)>,
    ) {
        let at = *part;
        let node = self.values.parts[&place][at];
        if let Some(division) = self.found.get(&node)
            && !self.found_within(expr, node)
        {
            divisions.push((place, at, *division));
            *part += size(expr);
            return;
        }
        *part += 1;
        for child in children(expr) {
            self.collect(child, place, part, divisions);
        }
    }

    /// Whether the expression only reads a quotient or remainder that is found where it is
    /// computed, at its width or another.
    fn found_within(&self, expr: &Expr, node: Id) -> bool {
        if let Expr::Reg { index, .. } = expr {
            return self
                .values
                .of
                .get(index)
                .is_some_and(|value| self.found.contains_key(value));
        }
        let view = match expr {
            Expr::SignExtend { .. } => true,
            Expr::Bin {
                op: BinOp::And,
                rhs,
                ..
            } => matches!(rhs.as_ref(), Expr::Const(..)),
            _ => false,
        };
        let mut node = node;
        while view
            && let Node::Low(inner, _) | Node::Signed(inner, _) = self.values.graph.node(node)
        {
            if self.found.contains_key(&inner) {
                return true;
            }
            node = inner;
        }
        false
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
        if let Some((value, width)) = names.next() {
            return Some(Dividend::Kept(Kept::Value(*value, *width)));
        }
        let (computed, at, expr) = self.computed(node, place)?;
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
            let operands = self.ir.blocks[at.0].stmts[at.1].operands();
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
    fn is_set(&self, value: u16, place: Place) -> bool {
        match self.values.defined.get(&value) {
            Some(Definition::Start(block)) => self.dominates(*block, place.0),
            Some(Definition::At(at)) if at.0 == place.0 => at.1 < place.1,
            Some(Definition::At(at)) => self.dominates(at.0, place.0),
            None => false,
        }
    }

    /// Whether the register of a value set before the statement at `place` still holds it
    /// where that starts.
    fn available(&self, value: u16, (block, position): Place) -> bool {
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
        let stmts = &self.ir.blocks[block].stmts[..position];
        let writes = |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register);
        if let Some(last) = stmts.iter().rposition(writes) {
            return matches!(defined, Some(Definition::At(place)) if place == (block, last));
        }
        // Nothing here writes the register, so a read of the value anywhere up to the
        // statement shows that the block starts with it.
        self.ssa.phis[block].iter().any(|phi| phi.value == value)
            || self.ssa.ir.blocks[block].stmts[..=position]
                .iter()
                .flat_map(Stmt::operands)
                .any(|operand| vlk_ir::ir::visit::count_register(operand, value) > 0)
    }

    fn keep(&self, what: Kept, temporary: u16, width: u8, edits: &mut Edits) {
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

fn size(expr: &Expr) -> usize {
    1 + children(expr).into_iter().map(size).sum::<usize>()
}

/// The quotient or remainder, for a reader of its low `read` bits.
fn divided(dividend: Expr, division: &Division, read: u32) -> Expr {
    let op = match (division.signed, division.remainder) {
        (false, false) => BinOp::DivU,
        (false, true) => BinOp::ModU,
        (true, false) => BinOp::DivS,
        (true, true) => BinOp::ModS,
    };
    let divisor = division.divisor as u64;
    let extended = |value: Expr| Expr::SignExtend {
        value: Box::new(value),
        width: (division.bits / 8) as u8,
    };
    let (value, bits) = if division.signed && division.bits < 32 {
        // C divides narrow integers as `int`.
        (Expr::bin(op, extended(dividend), Expr::number(divisor)), 64)
    } else {
        let divisor = Expr::number(divisor & mask(division.bits));
        let value = Expr::op(op, division.bits as u8, dividend, divisor);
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
            for operand in ir.blocks[place.0].stmts[place.1].operands_mut() {
                replace_parts(operand, &mut part, &mut replace);
            }
        }
        let mut kept = self.kept;
        // From the end, so that the places before stay what they are.
        kept.sort_by_key(|(place, _)| std::cmp::Reverse(*place));
        for ((block, position), stmt) in kept {
            ir.blocks[block].stmts.insert(position, stmt);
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
        *part += size(expr);
        *expr = replacement;
        return;
    }
    *part += 1;
    for child in children_mut(expr) {
        replace_parts(child, part, replace);
    }
}
