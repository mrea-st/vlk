//! How often each side reads memory outside its frame. The comparison takes such memory to
//! change by the function's own stores and calls alone, so that two reads give one value.
//! Where it is volatile or another thread writes it, the second may give a value that the
//! original never saw.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;
use vlk_ir::ir::cfg::{self, Cfg, Forward, Place};
use vlk_ir::ir::{BinOp, Block, Expr, Parts, Select, Stmt, StmtKind, TEMP_BASE, visit};

use super::dead_stores::{Frame, unused};
use super::{Application, Verdict};

/// The refutation where a path of the rewritten side reads such memory more often. A load may
/// be split, joined with its neighbours or moved to another block, as long as no path has more
/// of them. One that is gone is left to [`super::Assumption::PlainLoads`]: the values that
/// remain are ones the original saw. So is one whose value goes where nothing reads it: a pass
/// that repeats a load in place of what holds its value leaves the first for a later pass to
/// drop.
pub(super) fn more(application: &Application) -> Option<Verdict> {
    let starts = |blocks: &[Block]| blocks.iter().map(|block| block.start).collect::<Vec<_>>();
    if starts(&application.before) != starts(&application.after) {
        return None;
    }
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
    match grown(&added(&old, &new), graph) {
        Some(Grown::Within(block)) => return Some(more(block)),
        // Around such a loop the rewritten side may only be ahead of the original.
        Some(Grown::Forever(blocks)) => {
            let verdict = more(blocks[0]);
            return Some(if blocks.iter().all(|&block| old[block].is_empty()) {
                verdict
            } else {
                verdict.unsure("a loop without an end may read as often on both sides")
            });
        }
        None => {}
    }
    let named = [0, 1].map(|side| {
        let frame = frames[side].as_ref();
        Named::of(application, side, &graphs[side], &reads[side], frame)
    });
    match elsewhere(application, &named, graph) {
        Places::More { block, moved } => {
            let refuted = Verdict::NotProved {
                what: format!(
                    "block {:#x}: the rewritten side reads memory the original does not",
                    application.before[block].start
                ),
                state: "whatever memory holds, with the registers on entry apart".to_owned(),
            };
            return Some(if moved {
                refuted.unsure("two addresses may be equal where one is read for the other")
            } else {
                refuted
            });
        }
        Places::Same => return None,
        Places::Unknown => {}
    }
    // As many loads may still read one place again where the original read another.
    let [old, new] = [0, 1].map(|side| named[side].again(sides[side], &graphs[side], &reads[side]));
    let block = grown(&added(&old, &new), graph)?.block();
    Some(more(block).unsure("the original may read twice what the rewritten side does"))
}

/// Where a value lies that both sides name alike: a constant, or past what a register holds
/// on entry.
type Fixed = (Option<RegisterIndex>, i64);

enum Places {
    /// A path through this block reads a place more often than the original, and whether
    /// one of another base is read less often.
    More {
        block: usize,
        moved: bool,
    },
    Same,
    /// The address of a load is computed in a way the two sides may name differently.
    Unknown,
}

/// Whether some path of the rewritten side reads a byte more often, where every load of both
/// sides is at a [`Fixed`] place.
fn elsewhere(application: &Application, named: &[Named; 2], graph: &Cfg) -> Places {
    let fixed = |side: &Named, (node, offset): Value| -> Option<Fixed> {
        let base = side.values.fixed(node)?;
        let shared = |register: RegisterIndex| {
            register < TEMP_BASE
                && register != application.stack_entries.0
                && !application.entry_pairs.contains_key(&register)
                && !application.entry_halves.contains_key(&register)
        };
        base.is_none_or(shared).then_some((base, offset))
    };
    // Of the arms of a select, the count takes the one with the most loads, wherever they are.
    let sides = [&application.before, &application.after];
    if sides.iter().any(|blocks| {
        let stmts = blocks.iter().flat_map(|block| &block.stmts);
        stmts.flat_map(Stmt::operands).any(chooses)
    }) {
        return Places::Unknown;
    }
    let mut added: BTreeMap<Fixed, BTreeMap<usize, i64>> = BTreeMap::new();
    for (side, by) in named.iter().zip([-1, 1]) {
        for (block, statements) in side.places.iter().enumerate() {
            for &(place, width) in statements.iter().flatten() {
                let Some((base, offset)) = fixed(side, place) else {
                    return Places::Unknown;
                };
                for past in 0..width {
                    let byte = (base, offset.wrapping_add(past.into()));
                    *added.entry(byte).or_default().entry(block).or_default() += by;
                }
            }
        }
    }
    let more = added.iter().find_map(|((base, _), blocks)| {
        if blocks.values().all(|&added| added <= 0) {
            return None;
        }
        let mut all = vec![0; graph.len()];
        for (&block, &added) in blocks {
            all[block] = added;
        }
        Some((*base, grown(&all, graph)?))
    });
    match more {
        Some((base, Grown::Within(block))) => Places::More {
            block,
            moved: added.iter().any(|((other, _), blocks)| {
                *other != base && blocks.values().any(|&added| added < 0)
            }),
        },
        Some((_, Grown::Forever(_))) => Places::Unknown,
        None => Places::Same,
    }
}

/// Whether `expr` has a select that loads on both of its arms.
fn chooses(expr: &Expr) -> bool {
    expr.as_select()
        .is_some_and(|select| visit::reads_memory(&select.then) && visit::reads_memory(&select.els))
        || visit::children(expr).into_iter().any(chooses)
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

/// Where a path has more loads added than are gone.
enum Grown {
    /// On a path that ends, or more with each time around a loop.
    Within(usize),
    /// All along a loop through these blocks, which no way leads from to an end.
    Forever(Vec<usize>),
}

impl Grown {
    fn block(&self) -> usize {
        match self {
            Self::Within(block) => *block,
            Self::Forever(blocks) => blocks[0],
        }
    }
}

fn grown(added: &[i64], graph: &Cfg) -> Option<Grown> {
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
            Some(block) if pass == added.len() => return Some(Grown::Within(block)),
            Some(_) => {}
        }
    }
    let ends = |block: usize| graph.successors[block].is_empty();
    let within = (0..added.len())
        .find(|&block| ends(block) && most[block].is_some_and(|most| most + added[block] > 0));
    if let Some(block) = within {
        return Some(Grown::Within(block));
    }
    // Of the blocks with loads added, none of which leads to an end, those with a way on
    // that keeps them.
    let mut ending: Vec<bool> = (0..added.len()).map(ends).collect();
    while let Some(block) = (0..added.len())
        .find(|&block| !ending[block] && graph.successors[block].iter().any(|&next| ending[next]))
    {
        ending[block] = true;
    }
    let mut kept: Vec<bool> = (0..added.len())
        .map(|block| !ending[block] && most[block].is_some_and(|most| most > 0))
        .collect();
    while let Some(block) = (0..added.len()).find(|&block| {
        let leaving = most[block].map(|most| most + added[block]);
        let goes_on = |&next: &usize| kept[next] && most[next] == leaving;
        kept[block] && !graph.successors[block].iter().any(goes_on)
    }) {
        kept[block] = false;
    }
    let blocks: Vec<usize> = (0..added.len())
        .filter(|&block| kept[block] && graph.anywhere != Some(block))
        .collect();
    (!blocks.is_empty()).then_some(Grown::Forever(blocks))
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

/// The places the loads of one side read, by how their addresses are computed.
struct Named<'f> {
    values: Values<'f>,
    places: Vec<Vec<Vec<(Value, u8)>>>,
}

impl<'f> Named<'f> {
    fn of(
        application: &'f Application,
        side: usize,
        cfg: &Cfg,
        reads: &[Vec<Loads>],
        frame: Option<&'f Frame>,
    ) -> Self {
        let blocks = [&application.before, &application.after][side];
        let mut values = Values::new(application, frame);
        let start = (!blocks.is_empty()).then(|| (0, Registers::new()));
        let entries = cfg::forward(&mut values, blocks, cfg, start);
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
                .map(|&(addr, width)| (values.of(&registers, at, addr), width))
                .collect();
        }
        Self { values, places }
    }

    /// Of the loads of each block, those of a byte that some path there has read before.
    fn again<'a>(&self, blocks: &[Block], cfg: &Cfg, reads: &[Vec<Loads<'a>>]) -> Vec<Loads<'a>> {
        let Self { values, places } = self;
        let mut analysis = Again {
            values,
            places,
            anywhere: cfg.anywhere,
        };
        let start = (!blocks.is_empty()).then(|| (0, BTreeSet::new()));
        let entries = cfg::forward(&mut analysis, blocks, cfg, start);
        let mut found = vec![Vec::new(); blocks.len()];
        cfg::visit(&mut analysis, blocks, &entries, |read, at, _| {
            let loads = &reads[at.block][at.position];
            let repeated = repeated(values, places, &mut read.clone(), at);
            found[at.block].extend(repeated.into_iter().map(|number| loads[number]));
        });
        found
    }
}

/// The bytes read on some path.
struct Again<'a> {
    values: &'a Values<'a>,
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

/// What holds a value from one statement to the next.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Keeper {
    Register(RegisterIndex),
    /// The bytes of the frame at a distance from the stack pointer on entry, and how many.
    Slot(i64, u8),
    /// All memory but the slots, by the last statement that may have written there.
    Memory,
}

/// What each keeper holds that the function has written; any other holds what it entered with.
type Registers = BTreeMap<Keeper, Held>;

#[derive(Clone, PartialEq)]
enum Held {
    Value(Value),
    /// Another value on each way into this block.
    Met(usize),
}

/// The values of one side's registers, by how they are computed from those the function
/// enters with, those that calls and instructions leave and those that differ where ways meet.
struct Values<'f> {
    application: &'f Application,
    frame: Option<&'f Frame>,
    nodes: FxHashMap<Node, usize>,
    /// Where the values each node is computed from are made anew: before a statement, or
    /// where a block is entered.
    made: Vec<BTreeSet<(usize, Option<usize>)>>,
    /// The bits each node may have set.
    ones: Vec<u64>,
    /// What the nodes that are the low bits of a value are cut from, and those bits.
    cut: BTreeMap<usize, (Value, u64)>,
    /// The keeper and the block of each node that stands for what ways into it differ in.
    met: BTreeMap<usize, (usize, Keeper)>,
    /// The register a node is the entry value of, or none for the constants.
    fixed: BTreeMap<usize, Option<RegisterIndex>>,
}

#[derive(PartialEq, Eq, Hash)]
enum Node {
    Entry(Keeper),
    Made((usize, Option<usize>), Keeper),
    Applied(Parts, Vec<Value>),
}

/// The node of the constants, which are what is added to it.
const ZERO: usize = 0;

impl<'f> Values<'f> {
    fn new(application: &'f Application, frame: Option<&'f Frame>) -> Self {
        let mut values = Self {
            application,
            frame,
            nodes: FxHashMap::default(),
            made: Vec::new(),
            ones: Vec::new(),
            cut: BTreeMap::new(),
            met: BTreeMap::new(),
            fixed: BTreeMap::new(),
        };
        values.node(Node::Applied(Parts::Const(0), Vec::new()));
        values
    }

    fn fixed(&self, node: usize) -> Option<Option<RegisterIndex>> {
        self.fixed.get(&node).copied()
    }

    fn node(&mut self, node: Node) -> Value {
        let fixed = match &node {
            Node::Entry(Keeper::Register(register)) => Some(Some(*register)),
            Node::Applied(Parts::Const(0), _) => Some(None),
            _ => None,
        };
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
            self.fixed.extend(fixed.map(|fixed| (number, fixed)));
        }
        (number, 0)
    }

    /// The bits `kept` of `value`.
    fn masked(&mut self, value: Value, kept: u64) -> Value {
        if value.0 == ZERO {
            return (ZERO, value.1 & kept as i64);
        }
        let ones = match value {
            (node, 0) => self.ones[node],
            _ => u64::MAX,
        };
        if ones & !kept == 0 {
            return value;
        }
        // What the low bits of a sum are does not depend on higher ones of its operands.
        let whole = match self.cut.get(&value.0) {
            Some(&((node, past), low)) if kept & !low == 0 => (node, past.wrapping_add(value.1)),
            _ => value,
        };
        let operands = vec![whole, (ZERO, kept as i64)];
        let masked = self.node(Node::Applied(Parts::Bin(BinOp::And, 64), operands));
        self.ones[masked.0] &= ones & kept;
        if kept & kept.wrapping_add(1) == 0 {
            self.cut.insert(masked.0, (whole, kept));
        }
        masked
    }

    fn held(&mut self, registers: &Registers, keeper: Keeper) -> Value {
        match registers.get(&keeper) {
            Some(Held::Value(value)) => *value,
            Some(Held::Met(block)) => {
                let met = self.node(Node::Made((*block, None), keeper));
                self.met.insert(met.0, (*block, keeper));
                met
            }
            None => self.node(Node::Entry(keeper)),
        }
    }

    fn hold(&mut self, registers: &mut Registers, keeper: Keeper, value: Value) {
        if value == self.node(Node::Entry(keeper)) {
            registers.remove(&keeper);
            return;
        }
        let held = match (self.met.get(&value.0), value.1) {
            (Some(&(block, met)), 0) if met == keeper => Held::Met(block),
            _ => Held::Value(value),
        };
        registers.insert(keeper, held);
    }

    /// Has `keeper` hold a value that only the statement `at` knows.
    fn make(&mut self, registers: &mut Registers, at: Place, keeper: Keeper) {
        let made = self.node(Node::Made((at.block, Some(at.position)), keeper));
        self.hold(registers, keeper, made);
    }

    fn slot(&self, at: Place, addr: &Expr) -> Option<i64> {
        self.frame?.slot(addr, (at.block, at.position))
    }

    /// The bytes a load reads, before a narrower one is extended.
    fn loaded(&mut self, registers: &Registers, at: Place, load: &Expr) -> Value {
        let Expr::Load { addr, width, .. } = load else {
            unreachable!("only a load is loaded");
        };
        let bytes = Parts::Load(*width, false);
        let place = self.of(registers, at, addr);
        if let (ZERO, address) = place
            && let Some(value) = self.constant(address as u64, *width)
        {
            return (ZERO, value as i64);
        }
        let mut operands = vec![place];
        let Some(start) = self.slot(at, addr) else {
            operands.push(self.held(registers, Keeper::Memory));
            return self.node(Node::Applied(bytes, operands));
        };
        let slot = Keeper::Slot(start, *width);
        let private = self.frame.is_some_and(|frame| !frame.escaped);
        let sharing = sharing(registers, start, *width);
        if registers.contains_key(&slot) || private && sharing.is_empty() {
            return self.held(registers, slot);
        }
        if !private {
            operands.push(self.held(registers, Keeper::Memory));
        }
        for slot in sharing {
            operands.push(self.held(registers, slot));
        }
        self.node(Node::Applied(bytes, operands))
    }

    /// What the binary's constant data holds at `address`.
    fn constant(&self, address: u64, width: u8) -> Option<u64> {
        let byte = |past: u8| {
            let read = &self.application.constant_reads;
            read.get(&address.wrapping_add(past.into())).copied()
        };
        let past = 0..width.min(8);
        let mut bytes = past.map(byte).collect::<Option<Vec<u8>>>()?;
        if !self.application.big_endian {
            bytes.reverse();
        }
        let joined = |value: u64, byte: u8| value << 8 | u64::from(byte);
        (width <= 8).then(|| bytes.into_iter().fold(0, joined))
    }

    fn store(&mut self, registers: &mut Registers, at: Place, stmt: &Stmt) {
        let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
        else {
            return;
        };
        let Some(start) = self.slot(at, addr) else {
            return self.reach(registers, at);
        };
        let value = self.of(registers, at, value);
        let value = self.narrow(value, width.saturating_mul(8));
        for slot in sharing(registers, start, *width) {
            self.make(registers, at, slot);
        }
        registers.insert(Keeper::Slot(start, *width), Held::Value(value));
    }

    /// Goes past what may write any memory that is not private to the function.
    fn reach(&mut self, registers: &mut Registers, at: Place) {
        self.make(registers, at, Keeper::Memory);
        if self.frame.is_none_or(|frame| frame.escaped) {
            registers.retain(|keeper, _| !matches!(keeper, Keeper::Slot(..)));
        }
    }

    fn narrow(&mut self, value: Value, width: u8) -> Value {
        self.masked(value, vlk_ir::ir::semantics::mask(width.into()))
    }

    fn of(&mut self, registers: &Registers, at: Place, expr: &Expr) -> Value {
        match expr {
            Expr::Reg { index, width } => {
                let value = self.held(registers, Keeper::Register(*index));
                self.narrow(value, *width)
            }
            Expr::Const(value, _) => (ZERO, *value as i64),
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                width: 64,
                lhs,
                rhs,
            } => {
                let [a, b] = [lhs, rhs].map(|operand| self.of(registers, at, operand));
                match (op, a, b) {
                    (BinOp::Add, (node, past), (ZERO, by))
                    | (BinOp::Add, (ZERO, by), (node, past)) => (node, past.wrapping_add(by)),
                    (_, (node, past), (ZERO, by)) => (node, past.wrapping_sub(by)),
                    _ => self.node(Node::Applied(expr.parts(), vec![a, b])),
                }
            }
            Expr::Bin {
                op: BinOp::And,
                width: 64,
                lhs,
                rhs,
            } if let Expr::Const(kept, _) = **rhs => {
                let value = self.of(registers, at, lhs);
                self.masked(value, kept)
            }
            Expr::Load { width, signed, .. } => {
                let value = self.loaded(registers, at, expr);
                if *signed {
                    return self.node(Node::Applied(Parts::SignExtend(*width), vec![value]));
                }
                if value.1 == 0 {
                    let bits = u32::from(*width) * 8;
                    self.ones[value.0] &= vlk_ir::ir::semantics::mask(bits);
                }
                value
            }
            _ => {
                let operands = visit::children(expr)
                    .into_iter()
                    .map(|child| self.of(registers, at, child))
                    .collect();
                self.node(Node::Applied(expr.parts(), operands))
            }
        }
    }
}

/// The slots of `registers` that hold some of the bytes, but not just them.
fn sharing(registers: &Registers, start: i64, width: u8) -> Vec<Keeper> {
    let end = |start: i64, width: u8| start.saturating_add(width.into());
    let shares = |keeper: &Keeper| match *keeper {
        Keeper::Slot(other, bytes) => {
            (other, bytes) != (start, width)
                && other < end(start, width)
                && start < end(other, bytes)
        }
        _ => false,
    };
    registers.keys().copied().filter(shares).collect()
}

impl Forward for Values<'_> {
    type State = Registers;

    fn step(&mut self, registers: &mut Self::State, at: Place, stmt: &Stmt) {
        if let StmtKind::Assign { dest, value } = &stmt.kind {
            let value = self.of(registers, at, value);
            let value = self.narrow(value, dest.width);
            self.hold(registers, Keeper::Register(dest.index), value);
            return;
        }
        match &stmt.kind {
            StmtKind::Store { .. } => self.store(registers, at, stmt),
            StmtKind::Call(_) | StmtKind::Machine { .. } => {
                let written = stmt.machine_memory();
                let lost = |keeper: &Keeper| match (keeper, self.frame) {
                    (Keeper::Slot(start, width), Some(frame)) => {
                        written.is_some_and(|(_, accessed)| accessed.writes)
                            || frame.passed_on(stmt, (at.block, at.position), *start, *width)
                    }
                    _ => false,
                };
                let lost: Vec<Keeper> = registers.keys().copied().filter(lost).collect();
                for slot in lost {
                    self.make(registers, at, slot);
                }
                self.reach(registers, at);
            }
            _ => {}
        }
        visit::for_each_write(stmt, |register| {
            self.make(registers, at, Keeper::Register(register));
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
        Expr::Select(select) => {
            let Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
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
