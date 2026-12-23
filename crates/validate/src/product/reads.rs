//! How often each side reads memory outside its frame. The comparison takes such memory to
//! change by the function's own stores and calls alone, so that two reads give one value.
//! Where it is volatile or another thread writes it, the second may give a value that the
//! original never saw.

use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::FxHashMap;
use vlk_ir::ir::cfg::{self, Cfg, Forward, Place};
use vlk_ir::ir::{BinOp, Block, Expr, Parts, Stmt, StmtKind, visit};

use super::dead_stores::{Frame, unused};
use super::{Application, Verdict};

/// The refutation where a path of the rewritten side reads such memory more often. A load may
/// be split, joined with its neighbours or moved to another block, as long as no path has more
/// of them. One that is gone is left to [`super::Assumption::PlainLoads`]: the values that
/// remain are ones the original saw. So is one whose value goes where nothing reads it: a pass
/// that repeats a load in place of what holds its value leaves the first for a later pass to
/// drop.
pub(super) fn more(application: &Application) -> Option<Verdict> {
    read_more(application, &|_| false)?;
    let index = cfg::index(&application.after);
    let frame = Frame::of(application, 1);
    read_more(application, &|at| {
        unused(application, frame.as_ref(), &index, at)
    })
}

/// The same, with the loads of the statements of the rewritten side that `gone` names left out.
fn read_more(application: &Application, gone: &dyn Fn((usize, usize)) -> bool) -> Option<Verdict> {
    let frames = [Frame::of(application, 0), Frame::of(application, 1)];
    let sides = [&application.before, &application.after];
    let mut reads = [0, 1].map(|side| {
        (0..sides[side].len())
            .map(|block| outside(application, sides[side], frames[side].as_ref(), block))
            .collect::<Vec<_>>()
    });
    for (block, statements) in reads[1].iter_mut().enumerate() {
        for (number, loads) in statements.iter_mut().enumerate() {
            if !loads.is_empty() && gone((block, number)) {
                loads.clear();
            }
        }
    }
    let more = |block: usize| {
        let refuted = Verdict::NotProved {
            what: format!(
                "block {:#x}: the rewritten side reads memory outside the frame more often",
                application.before[block].start
            ),
            state: "whatever the registers and memory hold".to_owned(),
        };
        // Only where no other address reaches either frame does each lie outside it.
        let apart = |frame: &Option<Frame>| frame.as_ref().is_some_and(|frame| !frame.escaped);
        if frames.iter().all(apart) {
            refuted
        } else {
            refuted.unsure("a load added may be from the frame")
        }
    };
    let graphs = sides.map(|blocks| Cfg::open(blocks, &application.landing_pads));
    let graph = &graphs[0];
    let [old, new] = [0, 1].map(|side| {
        reads[side]
            .iter()
            .map(|read| read.concat())
            .collect::<Vec<Loads>>()
    });
    if let Some(block) = grown(&added(&old, &new), graph) {
        return Some(more(block));
    }
    // As many loads may still read one place again where the original read another.
    let [old, new] = [0, 1].map(|side| again(sides[side], &graphs[side], &reads[side]));
    let block = grown(&added(&old, &new), graph)?;
    Some(more(block).unsure("the original may read twice what the rewritten side does"))
}

/// How many more loads each block of the rewritten side has.
fn added(old: &[Loads], new: &[Loads]) -> Vec<i64> {
    old.iter()
        .zip(new)
        .map(|(old, new)| {
            let count = if new.len() > old.len() {
                spans(new).max(old.len())
            } else {
                new.len()
            };
            count as i64 - old.len() as i64
        })
        .collect()
}

/// A block where a path has more loads added than are gone.
fn grown(added: &[i64], graph: &Cfg) -> Option<usize> {
    if added.iter().all(|&added| added <= 0) {
        return None;
    }
    let mut added = added.to_vec();
    added.resize(graph.len(), 0);
    // The most reads added on a path to where each block starts. A path without a loop has at
    // most every block, so what still grows after as many passes grows on a loop.
    let mut most: Vec<Option<i64>> = vec![None; added.len()];
    *most.first_mut()? = Some(0);
    for pass in 0..=added.len() {
        let mut grown = None;
        for (block, added) in added.iter().enumerate() {
            let Some(leaving) = most[block].map(|most| most + added) else {
                continue;
            };
            for &next in &graph.successors[block] {
                if most[next].is_none_or(|most| most < leaving) {
                    most[next] = Some(leaving);
                    // The way to anywhere is no block of the function.
                    grown = Some(if graph.anywhere == Some(next) {
                        block
                    } else {
                        next
                    });
                }
            }
        }
        match grown {
            None => break,
            Some(block) if pass == added.len() => return Some(block),
            Some(_) => {}
        }
    }
    (0..added.len()).find(|&block| {
        graph.successors[block].is_empty()
            && most[block].is_some_and(|most| most + added[block] > 0)
    })
}

type Loads<'a> = Vec<(&'a Expr, u8)>;

/// The address and width of each load of a block, by statement, that is neither from the frame
/// nor from the binary's constant data, on the path through its selects that has the most.
fn outside<'a>(
    application: &Application,
    blocks: &'a [Block],
    frame: Option<&Frame>,
    block: usize,
) -> Vec<Loads<'a>> {
    let constant = |addr: &Expr, width: u8| {
        matches!(addr, Expr::Const(address, _) if (0..u64::from(width))
            .all(|byte| application.constant_reads.contains_key(&address.wrapping_add(byte))))
    };
    let mut all = Vec::new();
    let mut fields = Fields {
        all: &application.list_fields,
        read: BTreeSet::new(),
    };
    for (number, stmt) in blocks[block].stmts.iter().enumerate() {
        let counted = |addr: &Expr, width: u8| {
            !constant(addr, width)
                && frame.is_none_or(|frame| frame.slot(addr, (block, number)).is_none())
        };
        let mut kept = Vec::new();
        for operand in stmt.operands() {
            let back = match &stmt.kind {
                StmtKind::Store { addr, value, width } if std::ptr::eq(operand, value) => {
                    Some((addr, *width))
                }
                _ => None,
            };
            loads(operand, back, &counted, &mut fields, &mut kept);
        }
        fields.pass(stmt);
        all.push(kept);
    }
    all
}

/// Of the loads of each block, those of a byte that some path there has read before.
fn again<'a>(blocks: &[Block], cfg: &Cfg, reads: &[Vec<Loads<'a>>]) -> Vec<Loads<'a>> {
    let start = || (!blocks.is_empty()).then_some(0);
    let mut values = Values::default();
    let entries = cfg::forward(
        &mut values,
        blocks,
        cfg,
        start().map(|block| (block, Registers::new())),
    );
    let mut places: Vec<Vec<Vec<(Value, u8)>>> = reads
        .iter()
        .map(|block| vec![Vec::new(); block.len()])
        .collect();
    let mut found = Vec::new();
    cfg::visit(&mut values, blocks, &entries, |registers, at, _| {
        if !reads[at.block][at.position].is_empty() {
            found.push((at, registers.clone()));
        }
    });
    for (at, registers) in found {
        places[at.block][at.position] = reads[at.block][at.position]
            .iter()
            .map(|&(addr, width)| (values.of(&registers, addr), width))
            .collect();
    }
    let mut analysis = Again {
        values: &values,
        places: &places,
        anywhere: cfg.anywhere,
    };
    let entries = cfg::forward(
        &mut analysis,
        blocks,
        cfg,
        start().map(|block| (block, BTreeSet::new())),
    );
    let mut found = vec![Vec::new(); blocks.len()];
    cfg::visit(&mut analysis, blocks, &entries, |read, at, _| {
        let loads = &reads[at.block][at.position];
        let repeated = repeated(&values, &places, &mut read.clone(), at);
        found[at.block].extend(repeated.into_iter().map(|number| loads[number]));
    });
    found
}

/// The bytes read on some path.
struct Again<'a> {
    values: &'a Values,
    places: &'a [Vec<Vec<(Value, u8)>>],
    anywhere: Option<usize>,
}

impl Forward for Again<'_> {
    type State = BTreeSet<Value>;

    fn step(&mut self, read: &mut Self::State, at: Place, _: &Stmt) {
        repeated(self.values, self.places, read, at);
    }

    fn join(&self, known: &mut Self::State, other: &Self::State, block: usize) -> bool {
        let before = known.len();
        // No statement stands there to forget the values made there.
        let anew = |(node, _): &&Value| {
            self.anywhere == Some(block) && self.values.made[*node].contains(&(block, None))
        };
        known.extend(other.iter().filter(|value| !anew(value)));
        known.len() > before
    }
}

/// Which loads of the statement at `at` read a byte of `read`, to which all of them are added.
fn repeated(
    values: &Values,
    places: &[Vec<Vec<(Value, u8)>>],
    read: &mut BTreeSet<Value>,
    at: Place,
) -> Vec<usize> {
    // A value made here is another one than the last time.
    read.retain(|(node, _)| {
        let made = &values.made[*node];
        !made.contains(&(at.block, Some(at.position)))
            && (at.position > 0 || !made.contains(&(at.block, None)))
    });
    let mut repeated = Vec::new();
    for (number, &((node, offset), width)) in places[at.block][at.position].iter().enumerate() {
        let bytes = (0..width).map(|past| (node, offset.wrapping_add(i64::from(past))));
        if bytes.clone().any(|byte| read.contains(&byte)) {
            repeated.push(number);
        }
        read.extend(bytes);
    }
    repeated
}

/// A node of [`Values`] and what is added to it.
type Value = (usize, i64);

/// What each register holds that the function has written; any other holds what it entered with.
type Registers = BTreeMap<u16, Held>;

#[derive(Clone, PartialEq)]
enum Held {
    Value(Value),
    /// Another value on each way into this block.
    Met(usize),
}

/// The values of one side's registers, by how they are computed from those the function
/// enters with, those that calls and instructions leave and those that differ where ways meet.
#[derive(Default)]
struct Values {
    nodes: FxHashMap<Node, usize>,
    /// Where the values each node is computed from are made anew: before a statement, or
    /// where a block is entered.
    made: Vec<BTreeSet<(usize, Option<usize>)>>,
    /// The bits each node may have set.
    ones: Vec<u64>,
}

#[derive(PartialEq, Eq, Hash)]
enum Node {
    Entry(u16),
    Made((usize, Option<usize>), u16),
    Applied(Parts, Vec<Value>),
}

impl Values {
    fn node(&mut self, node: Node) -> Value {
        let made = match &node {
            Node::Entry(_) => BTreeSet::new(),
            Node::Made(at, _) => BTreeSet::from([*at]),
            Node::Applied(_, operands) => operands
                .iter()
                .flat_map(|(operand, _)| self.made[*operand].clone())
                .collect(),
        };
        let next = self.nodes.len();
        let number = *self.nodes.entry(node).or_insert(next);
        if number == next {
            self.made.push(made);
            self.ones.push(u64::MAX);
        }
        (number, 0)
    }

    /// The bits `kept` of `value`, which `node` stands for where it may have others.
    fn masked(&mut self, value: Value, kept: u64, node: Node) -> Value {
        let ones = match value {
            (node, 0) => self.ones[node],
            _ => u64::MAX,
        };
        if ones & !kept == 0 {
            return value;
        }
        let masked = self.node(node);
        self.ones[masked.0] = ones & kept;
        masked
    }

    fn register(&mut self, registers: &Registers, register: u16) -> Value {
        match registers.get(&register) {
            Some(Held::Value(value)) => *value,
            Some(Held::Met(block)) => self.node(Node::Made((*block, None), register)),
            None => self.node(Node::Entry(register)),
        }
    }

    fn narrow(&mut self, value: Value, width: u8) -> Value {
        match width {
            64.. => value,
            _ => {
                let node = Node::Applied(Parts::Reg(0, width), vec![value]);
                self.masked(value, vlk_ir::ir::semantics::mask(width.into()), node)
            }
        }
    }

    fn of(&mut self, registers: &Registers, expr: &Expr) -> Value {
        match expr {
            Expr::Reg { index, width } => {
                let value = self.register(registers, *index);
                self.narrow(value, *width)
            }
            Expr::Const(value, _) => {
                let (zero, _) = self.node(Node::Applied(Parts::Const(0), Vec::new()));
                (zero, *value as i64)
            }
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                width: 64,
                lhs,
                rhs,
            } if let Expr::Const(offset, _) = **rhs => {
                let (node, past) = self.of(registers, lhs);
                let offset = offset as i64;
                let past = match op {
                    BinOp::Add => past.wrapping_add(offset),
                    _ => past.wrapping_sub(offset),
                };
                (node, past)
            }
            Expr::Bin {
                op: BinOp::And,
                width: 64,
                lhs,
                rhs,
            } if let Expr::Const(kept, _) = **rhs => {
                let operands = [lhs, rhs].map(|operand| self.of(registers, operand));
                let node = Node::Applied(expr.parts(), operands.to_vec());
                self.masked(operands[0], kept, node)
            }
            _ => {
                let operands = visit::children(expr)
                    .into_iter()
                    .map(|child| self.of(registers, child))
                    .collect();
                self.node(Node::Applied(expr.parts(), operands))
            }
        }
    }
}

impl Forward for Values {
    type State = Registers;

    fn step(&mut self, registers: &mut Self::State, at: Place, stmt: &Stmt) {
        if let StmtKind::Assign { dest, value } = &stmt.kind {
            let value = self.of(registers, value);
            let value = self.narrow(value, dest.width);
            registers.insert(dest.index, Held::Value(value));
            return;
        }
        visit::for_each_write(stmt, |register| {
            let made = Node::Made((at.block, Some(at.position)), register);
            registers.insert(register, Held::Value(self.node(made)));
        });
    }

    fn join(&self, known: &mut Self::State, other: &Self::State, block: usize) -> bool {
        let before = known.clone();
        for (&register, held) in other {
            if known.get(&register) != Some(held) {
                known.insert(register, Held::Met(block));
            }
        }
        for (register, held) in known.iter_mut() {
            if !other.contains_key(register) {
                *held = Held::Met(block);
            }
        }
        *known != before
    }
}

/// The fields of argument lists `va_arg` reads. The statements it stands for name a field
/// again wherever they need its value, where the code reads it once.
struct Fields<'a> {
    all: &'a [(Expr, u8)],
    /// Which of them were read or written on the way, with no call since.
    read: BTreeSet<usize>,
}

impl Fields<'_> {
    /// Whether the load is one of a field whose value is known.
    fn known(&mut self, addr: &Expr, width: u8) -> bool {
        let field = self
            .all
            .iter()
            .position(|(at, of)| at == addr && *of == width);
        field.is_some_and(|field| !self.read.insert(field))
    }

    fn pass(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Assign { dest, .. } => self
                .read
                .retain(|&field| !visit::reads_register(&self.all[field].0, dest.index)),
            StmtKind::Store { addr, width, .. } => {
                self.known(addr, *width);
            }
            StmtKind::Call(_) | StmtKind::Machine { .. } => self.read.clear(),
            _ => {}
        }
    }
}

/// Adds the loads of `expr` that are `counted`. One that is the whole value stored `back` where it was read
/// stands for a store not made.
fn loads<'a>(
    expr: &'a Expr,
    back: Option<(&Expr, u8)>,
    counted: &dyn Fn(&Expr, u8) -> bool,
    fields: &mut Fields,
    found: &mut Vec<(&'a Expr, u8)>,
) {
    match expr {
        Expr::Load { addr, width, .. }
            if back.is_some_and(|(at, of)| *at == **addr && of == *width) => {}
        Expr::Load { addr, width, .. } => {
            loads(addr, None, counted, fields, found);
            if !fields.known(addr, *width) && counted(addr, *width) {
                found.push((addr, *width));
            }
        }
        Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
            loads(lhs, None, counted, fields, found);
            loads(rhs, None, counted, fields, found);
            let before = fields.read.clone();
            let mut arms = [Vec::new(), Vec::new()];
            loads(then, back, counted, fields, &mut arms[0]);
            let read = std::mem::replace(&mut fields.read, before);
            loads(els, back, counted, fields, &mut arms[1]);
            // The next select on the same comparison takes the same arm, which has read
            // what that arm needs again.
            fields.read.extend(read);
            let [then, els] = arms;
            found.extend(if then.len() > els.len() { then } else { els });
        }
        _ => {
            for child in visit::children(expr) {
                loads(child, None, counted, fields, found);
            }
        }
    }
}

/// How many loads these are where one that starts at the byte another ends at counts with it,
/// as the parts of a wider load that was split do.
fn spans(loads: &[(&Expr, u8)]) -> usize {
    let mut placed: Vec<(&Expr, i64, u8)> = loads
        .iter()
        .map(|&(addr, width)| {
            let (base, offset) = vlk_ir::ir::memory::split_offset(addr);
            (base, offset, width)
        })
        .collect();
    placed.sort_by_key(|&(_, offset, _)| offset);
    // How many spans of a base end at each byte.
    let mut ends: FxHashMap<(&Expr, i64), usize> = FxHashMap::default();
    let mut count = 0;
    for (base, offset, width) in placed {
        match ends.get_mut(&(base, offset)).filter(|open| **open > 0) {
            Some(open) => *open -= 1,
            None => count += 1,
        }
        *ends.entry((base, offset + i64::from(width))).or_default() += 1;
    }
    count
}
