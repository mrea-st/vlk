//! Finds the arguments the code takes from a list. The code from some
//! statement on runs once for every count of registers the list may have
//! taken, with the arguments it loads kept as symbols. Where every run comes
//! by one place with the list as a sequence of `va_arg` leaves it, and with
//! the same values in the registers and the frame, that sequence stands for
//! the code in between, whatever branches it took.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{self, Cfg, UnusedStarts};
use vlk_ir::ir::frame::apart;
use vlk_ir::ir::va_list::Arg;
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, MachineInstruction, RegRef, Stmt, StmtKind};

use super::contents::{Contents, Frame};
use super::counts::Counts;
use super::{
    ARGUMENT, FLOAT_TOP, Held, Known, List, STACK, State, TOP, UNKNOWN, address, fresh_register,
    list_reached, loop_seed, mentions_list, reads_double, reads_slots, references_ranges, slot,
    step_held, take_argument,
};

/// The arguments of a region, from here down.
const ARGUMENTS: RegisterIndex = RegisterIndex::MAX - 5;

/// The constants and frame addresses that frame slots hold.
pub(super) type Slots = FxHashMap<(i64, u8), Expr>;

/// A field of another list and the one of this list that is the same there.
type Alike = ((i64, u8), (i64, u8));

/// What is known where a run starts.
struct Entry {
    at: (usize, usize),
    /// The counts of each class the list may hold there.
    counts: [Vec<i64>; 2],
    slots: Slots,
    alike: Vec<Alike>,
    /// Registers with their values in terms of the list.
    registers: Vec<(RegisterIndex, Expr)>,
    symbols: FxHashSet<RegisterIndex>,
    bits: u32,
    /// Those of the registers that hold a field again as each turn of a loop
    /// ends.
    fields: Vec<(RegisterIndex, (i64, u8))>,
}

/// Where a run stands before a statement.
#[derive(Clone)]
struct Point {
    at: (usize, usize),
    state: State,
    /// Where each register was set last, and how many bits of it.
    origins: FxHashMap<RegisterIndex, (Option<u64>, u8)>,
}

/// The registers of each class taken as a run starts, where it depends on them.
type Taken = [Option<i64>; 2];

struct Run {
    counts: Taken,
    before: Point,
    /// The places past the first load of an argument, numbered in the order it comes by them.
    ends: FxHashMap<(usize, usize), usize>,
    here: Point,
}

/// One argument: its class, its width, and whether it is read signed.
struct Read {
    class: usize,
    width: u8,
    signed: bool,
}

/// One more argument of the sequence a region may stand for.
struct Taking {
    /// The classes it can be of: more than one where each finds it at the same places.
    classes: Vec<usize>,
    width: u8,
    /// Where each run finds it.
    places: Vec<Expr>,
}

struct Region {
    end: (usize, usize),
    reads: Vec<Read>,
    /// What the region leaves in the frame and in registers read past it.
    leaves: Vec<Stmt>,
}

/// One list with what is known of it before each statement.
struct Search<'a> {
    ir: &'a FunctionIr,
    classes: &'a [List],
    /// The fields of the other lists, each with that of this one.
    others: Vec<Alike>,
    slots: Vec<Option<Slots>>,
    counts: [Counts<'a>; 2],
}

impl<'a> Search<'a> {
    fn new(ir: &'a FunctionIr, classes: &'a [List], lists: &[Vec<List>]) -> Self {
        let list = &classes[0];
        let others = lists
            .iter()
            .filter(|other| other[0].base != list.base)
            .flat_map(|other| other[0].fields().into_iter().zip(list.fields()));
        Self {
            ir,
            classes,
            others: others.collect(),
            slots: constant_slots(ir, list),
            counts: [0, 1].map(|class| Counts::of(ir, classes, class)),
        }
    }

    /// Where an access to the list may start in `block`, which is entered with `held`.
    fn entries(&self, frame: &Frame, block: usize, held: &Contents) -> Vec<Entry> {
        let ir = self.ir;
        let list = &self.classes[0];
        let fields = list.fields();
        let Some(mut known) = self.slots[block].clone() else {
            return Vec::new();
        };
        let alike = |held: &Contents| -> Vec<Alike> {
            let same = |((other, width), (own, _)): &Alike| Frame::same(held, *other, *own, *width);
            self.others.iter().copied().filter(same).collect()
        };
        let mut before = held.clone();
        let mut entries = Vec::new();
        for (position, stmt) in ir.code.blocks[block].stmts.iter().enumerate() {
            let alike = alike(&before);
            let same: Vec<(i64, u8)> = alike.iter().map(|(other, _)| *other).collect();
            // A compiler that knows the count may move it before the read.
            let starts = matches!(&stmt.kind, StmtKind::Store { addr, width, .. }
                if slot(addr, list.sp).is_some_and(|at| fields.contains(&(at, *width))))
                || stmt.operands().into_iter().any(|expr| {
                    reads_slots(expr, list.sp, &fields) || reads_slots(expr, list.sp, &same)
                });
            if starts {
                entries.push(Entry {
                    at: (block, position),
                    counts: Default::default(),
                    slots: known.clone(),
                    alike,
                    registers: Vec::new(),
                    symbols: FxHashSet::default(),
                    bits: 0,
                    fields: Vec::new(),
                });
            }
            step_slots(&mut known, stmt, list, ir.big_endian);
            frame.step(&mut before, stmt);
        }
        for mut entry in loop_entries(ir, list, block, &self.slots) {
            let mut before = held.clone();
            for stmt in &ir.code.blocks[block].stmts[..entry.at.1] {
                frame.step(&mut before, stmt);
            }
            entry.alike = alike(&before);
            entries.push(entry);
        }
        for entry in &mut entries {
            entry.counts = self.counts.each_ref().map(|class| class.before(entry.at));
        }
        entries
    }
}

/// `ir` with one region replaced with the arguments it takes from one of `lists`, each given
/// by its classes. The part of an access that takes its argument from the stack looks like a
/// whole one, so one that starts with no register left comes last.
pub(super) fn recover(
    ir: &FunctionIr,
    lists: &[Vec<List>],
    frame: &Frame,
    fresh: &mut FxHashSet<RegisterIndex>,
) -> Option<FunctionIr> {
    let contents = frame.entries(ir);
    let searches: Vec<Search> = lists
        .iter()
        .map(|classes| Search::new(ir, classes, lists))
        .collect();
    let entries = contents.iter().enumerate().flat_map(|(block, held)| {
        let held = held.as_ref();
        searches.iter().flat_map(move |search| {
            let entries = held.map(|held| search.entries(frame, block, held));
            let entries = entries.into_iter().flatten();
            entries.map(move |entry| (search.classes, entry))
        })
    });
    let (last, first): (Vec<_>, Vec<_>) = entries.partition(|(classes, entry)| {
        let mut counts = entry.counts.iter().zip(*classes);
        counts.any(|(counts, class)| {
            !counts.is_empty() && !counts.iter().any(|count| class.in_registers(*count))
        })
    });
    first.into_iter().chain(last).find_map(|(classes, entry)| {
        let region = find(ir, classes, &entry)?;
        replace(ir, classes, &entry, region, fresh)
    })
}

/// The entries of a loop headed by `block` whose compiler keeps fields of the
/// list in registers from one turn to the next.
fn loop_entries(ir: &FunctionIr, list: &List, block: usize, slots: &[Option<Slots>]) -> Vec<Entry> {
    let known = slots[block].clone().unwrap_or_default();
    let mut entries = Vec::new();
    if let Some(fields) = held_at(ir, list, block).filter(|fields| !fields.is_empty()) {
        // What comes before may read another list.
        let uses = |stmt: &Stmt| {
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            let mut registers = writes.into_iter().chain(reads);
            registers.any(|register| fields.iter().any(|(held, _)| *held == register))
                || stmt
                    .operands()
                    .into_iter()
                    .any(|expr| mentions_list(expr, list))
        };
        let stmts = &ir.code.blocks[block].stmts;
        let from = stmts.iter().position(uses).unwrap_or(0);
        let mut slots = known.clone();
        for stmt in &stmts[..from] {
            step_slots(&mut slots, stmt, list, ir.big_endian);
        }
        entries.push(Entry {
            at: (block, from),
            counts: Default::default(),
            slots,
            alike: Vec::new(),
            registers: Vec::new(),
            symbols: FxHashSet::default(),
            bits: 0,
            fields,
        });
    }
    if let Some(seed) = loop_seed(ir, list, block) {
        entries.push(Entry {
            at: (block, 0),
            counts: Default::default(),
            slots: known,
            alike: Vec::new(),
            registers: seed.values,
            symbols: seed.symbols,
            bits: seed.bits,
            fields: Vec::new(),
        });
    }
    entries
}

/// The slots of the frame that hold a constant or a frame address as each
/// block starts, on whatever way it is reached.
pub(super) fn constant_slots(ir: &FunctionIr, list: &List) -> Vec<Option<Slots>> {
    cfg::forward(
        &mut cfg::analysis(
            |known: &mut Slots, _, stmt| step_slots(known, stmt, list, ir.big_endian),
            cfg::agree,
        ),
        &ir.code.blocks,
        &Cfg::of(ir),
        [(0, Slots::default())],
    )
}

pub(super) fn step_slots(known: &mut Slots, stmt: &Stmt, list: &List, big_endian: bool) {
    match &stmt.kind {
        StmtKind::Store {
            addr, value, width, ..
        } => {
            let Some(at) = slot(addr, list.sp) else {
                known.clear();
                return;
            };
            let stored: Vec<((i64, u8), Expr)> = match value {
                Expr::Const(..) => {
                    vec![((at, *width), value.clone().low(width.saturating_mul(8)))]
                }
                Expr::Load {
                    addr, width: read, ..
                } if read == width
                    && let Some(from) = slot(addr, list.sp) =>
                {
                    known
                        .iter()
                        .filter(|((start, size), _)| {
                            *start >= from && start + i64::from(*size) <= from + i64::from(*width)
                        })
                        .map(|((start, size), value)| ((at + start - from, *size), value.clone()))
                        .collect()
                }
                value => slot(value, list.sp)
                    .map(|offset| ((at, *width), address(list.sp, offset)))
                    .into_iter()
                    .collect(),
            };
            known.retain(|slot, _| apart(*slot, (at, *width)));
            known.extend(stored);
        }
        StmtKind::Machine {
            instruction: MachineInstruction::VaArg(_),
            inputs,
            ..
        } if let Some(base) = inputs.first().and_then(|input| slot(input, list.sp)) => {
            let size = list.layout.list.descriptor().size;
            known.retain(|(at, width), _| *at >= base + size || at + i64::from(*width) <= base);
        }
        StmtKind::Machine {
            instruction:
                MachineInstruction::VaStart(_)
                | MachineInstruction::VaCopy(_)
                | MachineInstruction::VaEnd(_),
            ..
        } => {
            let stores = vlk_ir::ir::va_list::expansion(stmt, big_endian);
            for store in stores.into_iter().flatten() {
                step_slots(known, &store, list, big_endian);
            }
        }
        StmtKind::Assign { .. }
        | StmtKind::Br { .. }
        | StmtKind::Brif { .. }
        | StmtKind::BrifFlags { .. }
        | StmtKind::Switch { .. } => {}
        _ => known.clear(),
    }
}

/// The registers that hold a field of the list where control first enters
/// the loop at `start`, and are read from there; none where it is no loop.
fn held_at(ir: &FunctionIr, list: &List, start: usize) -> Option<Vec<(RegisterIndex, (i64, u8))>> {
    let cfg = Cfg::of(ir);
    let within = cfg.after([start]);
    if !within[start] {
        return None;
    }
    let reached = list_reached(ir, list);
    let mut analysis = cfg::analysis(
        |known: &mut Known, _, stmt| step_held(stmt, list, reached, known),
        cfg::agree,
    );
    let entry = cfg::forward(
        &mut analysis,
        &ir.code.blocks,
        &cfg,
        [(0, Known::default())],
    );
    let leaving = cfg::leaving(&mut analysis, &ir.code.blocks, entry);
    let live = &cfg::live_in(ir)[start];
    let mut held: Option<Vec<(RegisterIndex, (i64, u8))>> = None;
    for &before in cfg.predecessors[start]
        .iter()
        .filter(|before| !within[**before])
    {
        let known = leaving[before].as_ref()?;
        let holds = |(register, field): &(RegisterIndex, (i64, u8))| {
            known
                .get(&(*register, true))
                .is_some_and(|held| held.past == 0 && held.field == *field)
        };
        held = Some(match held {
            Some(held) => held.into_iter().filter(holds).collect(),
            None => known
                .iter()
                .filter(|((register, exact), held)| {
                    *exact && held.past == 0 && live.contains(register)
                })
                .map(|((register, _), held)| (*register, held.field))
                .collect(),
        });
    }
    held
}

fn field_value(state: &State, (offset, width): (i64, u8), sp: RegisterIndex) -> Expr {
    state.read(offset, width).unwrap_or(Expr::Load {
        addr: Box::new(address(sp, offset)),
        width,
        signed: false,
    })
}

/// The list as `counts` registers of each class taken leave it.
fn before(ir: &FunctionIr, list: &List, entry: &Entry, counts: Taken) -> State {
    let descriptor = list.layout.list.descriptor();
    let mut state = State::new(ir);
    state.symbols.clone_from(&entry.symbols);
    state.bits = entry.bits;
    state.memory.extend(
        entry
            .slots
            .iter()
            .filter(|((offset, _), _)| !list.holds(*offset))
            .map(|(slot, value)| (*slot, value.clone())),
    );
    if list.layout.has_register_area() {
        for (top, register) in descriptor.tops.into_iter().zip([TOP, float_top(list)]) {
            let field = (list.base + top, descriptor.pointer);
            state.memory.insert(field, Expr::reg(register, 64));
        }
    }
    let pointer = (list.stack(), descriptor.pointer);
    state.memory.insert(pointer, Expr::reg(STACK, 64));
    for (count, offset) in counts.iter().zip(descriptor.offsets) {
        if let (Some(count), Some(offset)) = (count, offset) {
            let field = (list.base + offset, descriptor.counter);
            state.memory.insert(field, list.counter(*count));
        }
    }
    for (other, own) in &entry.alike {
        let value = field_value(&state, *own, list.sp);
        state.memory.retain(|slot, _| apart(*slot, *other));
        state.memory.insert(*other, value);
    }
    state.regs.extend(entry.registers.iter().cloned());
    for (register, field) in &entry.fields {
        let value = field_value(&state, *field, list.sp);
        state.regs.insert(*register, value);
    }
    state
}

fn float_top(list: &List) -> RegisterIndex {
    let [general, floating] = list.layout.list.descriptor().tops;
    if general == floating { TOP } else { FLOAT_TOP }
}

/// The region from `entry` to the nearest place where one can end.
fn find(ir: &FunctionIr, classes: &[List], entry: &Entry) -> Option<Region> {
    let liveness = cfg::Liveness::of(ir);
    let loops = Cfg::of(ir).natural_loops();
    // A region from before a loop into it would take the arguments of the first turn alone.
    let splits_loop = |(block, position): (usize, usize)| {
        loops.iter().any(|(header, body)| {
            body.contains(&block)
                && !body.contains(&entry.at.0)
                && (block, position) != (*header, 0)
        })
    };
    // A run that has loaded an argument need not go on into the next one, so
    // it is told apart by further counts only where that is not enough.
    [false, true].into_iter().find_map(|further| {
        let mut runs = runs(ir, classes, entry, further)?;
        let mut ends: Vec<_> = runs.first()?.ends.clone().into_iter().collect();
        ends.sort_unstable_by_key(|(_, number)| *number);
        ends.into_iter()
            .map(|(end, _)| end)
            .filter(|end| !splits_loop(*end))
            .find_map(|end| {
                if !runs.iter().all(|run| run.ends.contains_key(&end)) {
                    return None;
                }
                for run in &mut runs {
                    run.reach(ir, &classes[0], end)?;
                }
                let mut live = liveness.at_end(end.0);
                let after = ir.code.blocks[end.0].stmts.iter().enumerate().skip(end.1);
                for (position, stmt) in after.rev() {
                    live.before(position, stmt);
                }
                ordered(ir, classes, entry, &runs, &live)
            })
    })
}

/// The runs from `entry` for every count they depend on.
fn runs(ir: &FunctionIr, classes: &[List], entry: &Entry, further: bool) -> Option<Vec<Run>> {
    let mut found = Vec::new();
    let mut pending: Vec<Taken> = vec![entry.counts.each_ref().map(|counts| {
        let [count] = counts.as_slice() else {
            return None;
        };
        Some(*count)
    })];
    while let Some(counts) = pending.pop() {
        let before = Point {
            at: statement_from(ir, entry.at)?,
            state: before(ir, &classes[0], entry, counts),
            origins: FxHashMap::default(),
        };
        let (ends, stopped) = run(ir, &classes[0], before.clone());
        let depends = stopped.filter(|_| further || ends.is_empty());
        let class = depends.and_then(|point| {
            (0..2).find(|class| {
                counts[*class].is_none()
                    && depends_on_count(ir, &classes[*class], entry, point.at, &point.state)
            })
        });
        match class {
            Some(class) => pending.extend(entry.counts[class].iter().map(|count| {
                let mut counts = counts;
                counts[class] = Some(*count);
                counts
            })),
            None if ends.is_empty() => return None,
            None => found.push(Run {
                counts,
                here: before.clone(),
                before,
                ends,
            }),
        }
    }
    Some(found)
}

/// Whether the statement at `at` reads the count of the class of `list`, or a
/// register that `state` knows as computed from it.
fn depends_on_count(
    ir: &FunctionIr,
    list: &List,
    entry: &Entry,
    (block, position): (usize, usize),
    state: &State,
) -> bool {
    let Some(offset) = list.offset() else {
        return false;
    };
    let own = (offset, list.layout.list.descriptor().counter);
    let alike = entry.alike.iter().filter(|(_, field)| *field == own);
    let field: Vec<(i64, u8)> = alike.map(|(other, _)| *other).chain([own]).collect();
    let stmt = &ir.code.blocks[block].stmts[position];
    stmt.operands()
        .into_iter()
        .any(|expr| reads_slots(expr, list.sp, &field))
        || vlk_ir::ir::visit::statement_reads(stmt)
            .iter()
            .filter_map(|register| state.regs.get(register))
            .any(|value| reads_slots(value, list.sp, &field))
}

/// Runs the code from `point` on and gives each place past the first load of an argument, up
/// to the first statement whose effect is not known, with the run before that statement.
fn run(
    ir: &FunctionIr,
    list: &List,
    mut point: Point,
) -> (FxHashMap<(usize, usize), usize>, Option<Point>) {
    let mut ends = FxHashMap::default();
    let mut seen = FxHashSet::from_iter([point.at.0]);
    loop {
        if !point.state.loaded.is_empty() {
            let number = ends.len();
            ends.insert(point.at, number);
        }
        match point.advance(ir, list) {
            Some(Next::Statement) => {}
            Some(Next::Block) if seen.insert(point.at.0) => {}
            Some(Next::Block | Next::Nowhere) => return (ends, None),
            None => return (ends, Some(point)),
        }
    }
}

/// The first statement from `(block, position)` on, where control runs on past empty blocks.
fn statement_from(ir: &FunctionIr, (block, position): (usize, usize)) -> Option<(usize, usize)> {
    if position < ir.code.blocks.get(block)?.stmts.len() {
        return Some((block, position));
    }
    (block + 1..ir.code.blocks.len())
        .find(|block| !ir.code.blocks[*block].stmts.is_empty())
        .map(|block| (block, 0))
}

enum Next {
    Statement,
    /// The start of a block.
    Block,
    /// Out of the function.
    Nowhere,
}

impl Point {
    /// Runs the statement it stands before; none where the effect of that is not known.
    fn advance(&mut self, ir: &FunctionIr, list: &List) -> Option<Next> {
        let (block, position) = self.at;
        let stmt = &ir.code.blocks[block].stmts[position];
        let flow = step(ir, list, &mut self.state, stmt)?;
        if let StmtKind::Assign { dest, .. } = &stmt.kind {
            self.origins.insert(dest.index, (stmt.at, dest.width));
        }
        let next = match flow {
            Flow::On => statement_from(ir, (block, position + 1)),
            Flow::To(target) => target.and_then(|block| statement_from(ir, (block, 0))),
        };
        let Some(next) = next else {
            return Some(Next::Nowhere);
        };
        self.at = next;
        Some(if next.1 == 0 {
            Next::Block
        } else {
            Next::Statement
        })
    }
}

impl Run {
    /// Goes to `end`, one of its ends.
    fn reach(&mut self, ir: &FunctionIr, list: &List, end: (usize, usize)) -> Option<()> {
        if self.ends.get(&self.here.at) > self.ends.get(&end) {
            self.here = self.before.clone();
        }
        while self.here.at != end {
            self.here.advance(ir, list)?;
        }
        Some(())
    }
}

enum Flow {
    On,
    /// To a block, or out of the function.
    To(Option<usize>),
}

fn step(ir: &FunctionIr, list: &List, state: &mut State, stmt: &Stmt) -> Option<Flow> {
    let mut known = stmt.clone();
    for operand in known.operands_mut() {
        *operand = state.eval(operand, list)?;
    }
    let block = |start: u64| ir.code.blocks.iter().position(|block| block.start == start);
    match known.kind {
        StmtKind::Assign { dest, value, .. } if matches!(dest.width, 32 | 64) => {
            let value = if dest.width == 32 {
                list.cut_to_word(value)
            } else {
                value
            };
            let value = state.kept(value);
            state.regs.insert(dest.index, value);
        }
        StmtKind::Store {
            addr, value, width, ..
        } => {
            let at = (slot(&addr, list.sp)?, width);
            let fields = list.fields();
            if !fields.contains(&at) && fields.iter().any(|field| !apart(*field, at)) {
                return None;
            }
            let value = match value {
                Expr::Const(..) => value.low(width.saturating_mul(8)),
                value => value,
            };
            let value = state.kept(value);
            state.store(at.0, width, value)?;
        }
        StmtKind::Br { target, .. } => return Some(Flow::To(block(target))),
        StmtKind::Brif {
            cond,
            width,
            lhs: Expr::Const(left, _),
            rhs: Expr::Const(right, _),
            target,
        } => {
            if vlk_ir::ir::semantics::holds(cond, left, right, u32::from(width)) {
                return Some(Flow::To(block(target)));
            }
        }
        StmtKind::Switch {
            index: Expr::Const(index, _),
            cases,
            default,
            open: false,
            width,
        } => {
            let target = vlk_ir::ir::semantics::case_taken(index, width, &cases, default)?;
            return Some(Flow::To(block(target)));
        }
        _ => return None,
    }
    Some(Flow::On)
}

/// How far a sequence of arguments has moved the list in each run: the registers taken and
/// the place of the next argument on the stack.
#[derive(Clone, PartialEq)]
struct Progress(Vec<(Taken, Expr)>);

impl Progress {
    fn new(runs: &[Run]) -> Self {
        Self(
            runs.iter()
                .map(|run| (run.counts, Expr::reg(STACK, 64)))
                .collect(),
        )
    }

    /// The same past one more argument of the class of `list` after those of `taken`; none
    /// where a run does not load it.
    fn past(
        &self,
        list: &List,
        runs: &[Run],
        big_endian: bool,
        taken: &[Taking],
    ) -> Option<(Self, u8, Vec<Expr>)> {
        let mut next = self.clone();
        let mut width = None;
        let mut places = Vec::new();
        for (number, ((counts, stack), run)) in next.0.iter_mut().zip(runs).enumerate() {
            let in_registers = match counts[usize::from(list.floating)].as_mut() {
                Some(count) => {
                    let at = list.in_registers(*count).then(|| list.saved(*count));
                    *count = list.after(*count);
                    at
                }
                None if list.layout.has_register_area() => return None,
                None => None,
            };
            let place = match in_registers {
                Some(mut at) => {
                    if list.floating {
                        let top = Expr::reg(float_top(list), 64);
                        super::replace_expr(&mut at, &Expr::reg(TOP, 64), &top);
                    }
                    at
                }
                None => {
                    let (at, after) = list.overflow(stack.clone());
                    *stack = after;
                    at
                }
            };
            let loaded = [1, 2, 4, 8].into_iter().find(|width| {
                list.argument_width(*width)
                    && loads(list, &place, *width, big_endian)
                        .iter()
                        .all(|load| run.here.state.loaded.contains(load))
            })?;
            if taken.iter().any(|taking| taking.places[number] == place)
                || *width.get_or_insert(loaded) != loaded
            {
                return None;
            }
            places.push(place);
        }
        Some((next, width?, places))
    }

    /// Whether each run ends with the list moved so far and no further.
    fn complete(&self, list: &List, runs: &[Run]) -> bool {
        let descriptor = list.layout.list.descriptor();
        let read = |state: &State, field| field_value(state, field, list.sp);
        self.0.iter().zip(runs).all(|((counts, stack), run)| {
            let (before, here) = (&run.before.state, &run.here.state);
            let counted = counts
                .iter()
                .zip(descriptor.offsets)
                .all(|(count, offset)| {
                    offset.is_none_or(|offset| {
                        let field = (list.base + offset, descriptor.counter);
                        let expected = match count {
                            Some(count) => list.counter(*count),
                            None => read(before, field),
                        };
                        read(here, field) == expected
                    })
                });
            let tops = descriptor.tops.into_iter().all(|top| {
                let field = (list.base + top, descriptor.pointer);
                !list.layout.has_register_area() || read(here, field) == read(before, field)
            });
            counted && tops && read(here, (list.stack(), descriptor.pointer)) == *stack
        })
    }
}

/// The loads that read an argument `width` bytes wide from `place`: two where
/// it takes two registers.
fn loads(list: &List, place: &Expr, width: u8, big_endian: bool) -> Vec<(Expr, u8)> {
    if list.pair {
        let low = super::add(place.clone(), Expr::number(4));
        return vec![(place.clone(), 4), (low, 4)];
    }
    vec![(list.argument_address(place, width, big_endian), width)]
}

/// The region for the first sequence of arguments that every run took.
fn ordered(
    ir: &FunctionIr,
    classes: &[List],
    entry: &Entry,
    runs: &[Run],
    live: &cfg::Live<'_>,
) -> Option<Region> {
    let mut taken: Vec<Taking> = Vec::new();
    // Before each argument, and the class to try for it next.
    let mut ways = vec![(Progress::new(runs), 0)];
    while let Some((progress, class)) = ways.last_mut() {
        let first = *class;
        *class += 1;
        if first == 0
            && !taken.is_empty()
            && progress.complete(&classes[0], runs)
            && let Some(region) = agreed(ir, classes, entry, runs, live, &taken)
        {
            return Some(region);
        }
        if first == classes.len() {
            ways.pop();
            taken.pop();
            continue;
        }
        let past = |class: usize| progress.past(&classes[class], runs, ir.big_endian, &taken);
        let Some(found) = past(first) else {
            continue;
        };
        if (0..first).any(|class| past(class).as_ref() == Some(&found)) {
            continue;
        }
        let alike =
            (first + 1..classes.len()).filter(|class| past(*class).as_ref() == Some(&found));
        let classes_alike = std::iter::once(first).chain(alike).collect();
        let (next, width, places) = found;
        let taking = Taking {
            classes: classes_alike,
            width,
            places,
        };
        if let [.., (before, _), _] = ways.as_slice()
            && commutes(ir, classes, runs, before, &taken, &taking, &next)
        {
            continue;
        }
        taken.push(taking);
        ways.push((next, 0));
    }
    None
}

/// Whether `taking` and the last argument of `taken` are found at the same places in the
/// other order, in which the class that comes first goes first: that one was tried.
fn commutes(
    ir: &FunctionIr,
    classes: &[List],
    runs: &[Run],
    before: &Progress,
    taken: &[Taking],
    taking: &Taking,
    after: &Progress,
) -> bool {
    let Some((last, taken)) = taken.split_last() else {
        return false;
    };
    let past = |progress: &Progress, taking: &Taking| {
        let class = &classes[taking.classes[0]];
        let (next, width, places) = progress.past(class, runs, ir.big_endian, taken)?;
        (width == taking.width && places == taking.places).then_some(next)
    };
    taking.classes[0] < last.classes[0]
        && past(before, taking)
            .and_then(|first| past(&first, last))
            .as_ref()
            == Some(after)
}

fn argument(read: usize) -> Expr {
    Expr::reg(ARGUMENTS - read as RegisterIndex, 64)
}

/// `expr` with each argument `run` loads named by its number.
fn name_arguments(
    expr: &mut Expr,
    classes: &[List],
    taken: &[Taking],
    run: usize,
    big_endian: bool,
) {
    for (number, read) in taken.iter().enumerate() {
        let (list, place) = (&classes[read.classes[0]], &read.places[run]);
        let parts = loads(list, place, read.width, big_endian);
        let named = |signed| Expr::Load {
            addr: Box::new(argument(number)),
            width: read.width,
            signed,
        };
        let load = |(addr, width): &(Expr, u8), signed| Expr::Load {
            addr: Box::new(addr.clone()),
            width: *width,
            signed,
        };
        if let [high, low] = parts.as_slice() {
            let whole = Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::Shl, load(high, false), Expr::number(32)),
                load(low, false),
            );
            super::replace_expr(expr, &whole, &named(false));
        } else {
            for signed in [false, true] {
                super::replace_expr(expr, &load(&parts[0], signed), &named(signed));
            }
        }
    }
}

/// The region to where `runs` stand, when every run leaves the same values
/// there.
fn agreed(
    ir: &FunctionIr,
    classes: &[List],
    entry: &Entry,
    runs: &[Run],
    live: &cfg::Live<'_>,
    taken: &[Taking],
) -> Option<Region> {
    let list = &classes[0];
    let first = &runs.first()?.here;
    let end = first.at;
    let held = |register: RegisterIndex| {
        entry
            .fields
            .iter()
            .find(|(held, _)| *held == register)
            .map(|(_, field)| *field)
    };
    let seeded = |register: RegisterIndex| {
        entry
            .registers
            .iter()
            .any(|(seeded, _)| *seeded == register)
    };
    let written: FxHashSet<(i64, u8)> = runs
        .iter()
        .flat_map(|run| &run.here.state.writes)
        .filter(|(offset, _)| !list.holds(*offset))
        .copied()
        .collect();
    let named = |run: usize, value: &Expr| {
        let mut value = value.clone();
        name_arguments(&mut value, classes, taken, run, ir.big_endian);
        value
    };
    // What each run leaves in a register or a slot, when they agree.
    let common = |value: &dyn Fn(&State) -> Option<Expr>| {
        let mut values = runs
            .iter()
            .enumerate()
            .map(|(number, run)| Some(named(number, &value(&run.here.state)?)));
        let mut left = values.next()??;
        for value in values {
            let value = value.filter(|value| *value == left)?;
            left.join_origins(&value);
        }
        Some(left)
    };
    // Where the list keeps an argument is no value to leave.
    let placed = |value: &Expr| {
        [TOP, FLOAT_TOP, STACK, UNKNOWN]
            .iter()
            .any(|register| vlk_ir::ir::visit::reads_register(value, *register))
    };
    let mut left = Vec::new();
    let mut slots: Vec<(i64, u8)> = written.iter().copied().collect();
    slots.sort_unstable();
    for (offset, width) in slots {
        let value = common(&|state| state.memory.get(&(offset, width)).cloned());
        match value.filter(|value| !placed(value)) {
            Some(value) => left.push((Place::Slot(offset, width), value)),
            None if read_past(ir, list, end, (offset, width)) => return None,
            None => {}
        }
    }
    let mut registers: Vec<RegisterIndex> = runs
        .iter()
        .flat_map(|run| run.here.state.regs.keys().copied())
        .filter(|register| live.contains(*register) && !seeded(*register))
        .collect();
    registers.sort_unstable();
    registers.dedup();
    // Whether each run ends with a field of the list in a register.
    let holds = |register: RegisterIndex, field: (i64, u8)| {
        runs.iter()
            .map(|run| &run.here.state)
            .all(|state| state.regs.get(&register) == Some(&field_value(state, field, list.sp)))
    };
    // A field of another list that each run leaves in a register.
    let of_another = |register: RegisterIndex| {
        let loads = entry.alike.iter().flat_map(|((at, width), _)| {
            [false, true].map(|signed| Expr::Load {
                addr: Box::new(address(list.sp, *at)),
                width: *width,
                signed,
            })
        });
        loads.into_iter().find(|load| {
            runs.iter().all(|run| {
                let mut state = run.here.state.clone();
                let value = state.eval(load, list);
                value.is_some() && value.as_ref() == state.regs.get(&register)
            })
        })
    };
    let mut known = Known::default();
    let mut hold = |register: RegisterIndex, field: (i64, u8)| {
        for exact in [false, true] {
            known.insert((register, exact), Held { field, past: 0 });
        }
    };
    for register in registers {
        if let Some(field) = held(register) {
            if !holds(register, field) {
                return None;
            }
            hold(register, field);
            continue;
        }
        // One the code keeps for the next turn.
        if !entry.fields.is_empty()
            && let Some(field) = list
                .fields()
                .into_iter()
                .find(|field| holds(register, *field))
        {
            hold(register, field);
            let value = Held { field, past: 0 }.read(list.sp);
            left.push((Place::Register(register), value));
            continue;
        }
        let whole = Expr::reg(register, 64);
        let value =
            common(&|state| Some(state.regs.get(&register).cloned().unwrap_or(whole.clone())))
                .filter(|value| !placed(value))
                .or_else(|| of_another(register))?;
        if value != whole {
            left.push((Place::Register(register), value));
        }
    }
    // Each turn of a loop starts with the registers as the last one left them.
    if !entry.fields.is_empty() {
        let reached = list_reached(ir, list);
        for stmt in &ir.code.blocks[end.0].stmts[end.1..] {
            step_held(stmt, list, reached, &mut known);
        }
        let cfg = Cfg::of(ir);
        // None past the start of the next turn.
        let mut turn = cfg::analysis(
            |known: &mut Option<Known>, at: cfg::Place, stmt: &Stmt| {
                if at.block == entry.at.0 {
                    *known = None;
                } else if let Some(known) = known {
                    step_held(stmt, list, reached, known);
                }
            },
            |known: &mut Option<Known>, other: &Option<Known>| match (&mut *known, other) {
                (Some(known), Some(other)) => cfg::agree(known, other),
                (None, Some(_)) => {
                    known.clone_from(other);
                    true
                }
                (_, None) => false,
            },
        );
        let on = cfg.successors[end.0].iter();
        let on = on.map(|next| (*next, Some(known.clone())));
        let next = cfg::forward(&mut turn, &ir.code.blocks, &cfg, on).swap_remove(entry.at.0)??;
        let kept = entry.fields.iter().all(|(register, field)| {
            next.get(&(*register, true))
                == Some(&Held {
                    field: *field,
                    past: 0,
                })
        });
        if !kept {
            return None;
        }
    }
    let mut leaves = Vec::new();
    for (place, value) in in_order(left, list.sp)? {
        let register = match place {
            Place::Slot(offset, width) => {
                leaves.push(Stmt::store(address(list.sp, offset), value, width));
                continue;
            }
            Place::Register(register) => register,
        };
        let (at, width) = first.origins.get(&register).copied().unwrap_or((None, 64));
        // The register takes the low bits by itself.
        let value = match value {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if width == 32 && *rhs == Expr::number(0xffff_ffff) => *lhs,
            value => value,
        };
        let dest = RegRef {
            index: register,
            width,
        };
        leaves.push(Stmt::assign(dest, value).with_origin(at));
    }
    let reads = taken
        .iter()
        .enumerate()
        .map(|(number, read)| {
            let signed = leaves
                .iter()
                .flat_map(Stmt::operands)
                .find_map(|expr| signedness(expr, &argument(number)))
                .unwrap_or(false);
            // A pointer list reads integers and doubles alike; the use tells
            // them apart.
            let double = || {
                leaves
                    .iter()
                    .any(|stmt| reads_double(ir, stmt, ARGUMENTS - number as RegisterIndex))
            };
            let class = read.classes.iter().copied().find(|class| {
                list.layout.has_register_area() || double() == classes[*class].floating
            })?;
            Some(Read {
                class,
                width: read.width,
                signed,
            })
        })
        .collect::<Option<_>>()?;
    Some(Region { end, reads, leaves })
}

/// Whether what the runs leave in `slot` may be read past `end`: before a
/// store replaces it, or through an address of it that the code keeps.
pub(super) fn read_past(
    ir: &FunctionIr,
    list: &List,
    end: (usize, usize),
    slot: (i64, u8),
) -> bool {
    let sp = list.sp;
    if ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| keeps_address(stmt, sp, slot))
    {
        return true;
    }
    let cfg = Cfg::of(ir);
    let mut entered = FxHashSet::default();
    let mut pending = vec![end];
    while let Some((block, from)) = pending.pop() {
        let (mut replaced, mut called) = (false, false);
        for stmt in &ir.code.blocks[block].stmts[from..] {
            if stmt
                .operands()
                .into_iter()
                .any(|expr| reads_slots(expr, sp, &[slot]))
            {
                return true;
            }
            if replaces(stmt, sp, slot) {
                replaced = true;
                break;
            }
            called |= matches!(stmt.kind, StmtKind::Call(_));
        }
        for &next in &cfg.successors[block] {
            // A call before the store may still unwind.
            let unwinds = called
                && ir
                    .code
                    .landing_pads
                    .iter()
                    .any(|(pad, _)| *pad == ir.code.blocks[next].start);
            if (!replaced || unwinds) && entered.insert(next) {
                pending.push((next, 0));
            }
        }
    }
    false
}

/// Whether `stmt` uses an address inside `range` for more than one access
/// there.
fn keeps_address(stmt: &Stmt, sp: RegisterIndex, range: (i64, u8)) -> bool {
    fn keeps(expr: &Expr, sp: RegisterIndex, range: (i64, u8)) -> bool {
        match expr {
            Expr::Load { addr, .. } if slot(addr, sp).is_some() => false,
            expr if slot(expr, sp).is_some() => references_ranges(expr, sp, &[range]),
            expr => vlk_ir::ir::visit::children(expr)
                .into_iter()
                .any(|expr| keeps(expr, sp, range)),
        }
    }
    if let StmtKind::Store { addr, value, .. } = &stmt.kind
        && slot(addr, sp).is_some()
    {
        return keeps(value, sp, range);
    }
    stmt.operands()
        .into_iter()
        .any(|expr| keeps(expr, sp, range))
}

/// Whether `stmt` stores to every byte of `range`.
fn replaces(stmt: &Stmt, sp: RegisterIndex, (start, size): (i64, u8)) -> bool {
    matches!(&stmt.kind, StmtKind::Store { addr, width, .. }
    if slot(addr, sp).is_some_and(|at| {
        at <= start && at + i64::from(*width) >= start + i64::from(size)
    }))
}

fn signedness(expr: &Expr, argument: &Expr) -> Option<bool> {
    match expr {
        Expr::Load { addr, signed, .. } if **addr == *argument => Some(*signed),
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .find_map(|expr| signedness(expr, argument)),
    }
}

/// What a region leaves a value in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Place {
    Register(RegisterIndex),
    Slot(i64, u8),
}

/// `values` so that no place is set before another value reads what it held.
fn in_order(mut values: Vec<(Place, Expr)>, sp: RegisterIndex) -> Option<Vec<(Place, Expr)>> {
    let reads = |value: &Expr, place: Place| match place {
        Place::Register(register) => vlk_ir::ir::visit::reads_register(value, register),
        Place::Slot(offset, width) => reads_slots(value, sp, &[(offset, width)]),
    };
    let mut ordered = Vec::new();
    while !values.is_empty() {
        let next = values.iter().position(|(place, _)| {
            values
                .iter()
                .all(|(other, value)| other == place || !reads(value, *place))
        })?;
        ordered.push(values.remove(next));
    }
    Some(ordered)
}

/// `ir` with `va_arg` for each argument of `region`, and what it leaves, in
/// its place. None where something still reads a register that held a field of
/// the list.
fn replace(
    ir: &FunctionIr,
    classes: &[List],
    entry: &Entry,
    region: Region,
    fresh: &mut FxHashSet<RegisterIndex>,
) -> Option<FunctionIr> {
    let list = &classes[0];
    let mut set = region.leaves;
    let mut stmts = Vec::new();
    for (number, read) in region.reads.iter().enumerate() {
        let dest = fresh_register(fresh)?;
        let mut low = read.width < 8;
        for stmt in &mut set {
            for operand in stmt.operands_mut() {
                super::replace_expr(operand, &argument(number), &Expr::reg(ARGUMENT, 64));
            }
            for operand in stmt.operands_mut() {
                take_argument(operand, dest);
            }
            let bits = 8 * u32::from(read.width);
            low &= crate::ssa::needed_by(stmt, dest) & !vlk_ir::ir::semantics::mask(bits) == 0;
        }
        stmts.push(Stmt::machine(
            MachineInstruction::VaArg(Arg {
                layout: list.layout.list,
                float: classes[read.class].floating,
                width: read.width,
                signed: read.signed || low,
            }),
            vec![address(list.sp, list.base)],
            vec![RegRef {
                index: dest,
                width: 64,
            }],
        ));
    }
    stmts.extend(set);
    let (start, from) = entry.at;
    let (end, to) = region.end;
    let mut replaced = ir.clone();
    // The rest becomes a block of its own, as other ways may lead to where
    // the region ends, or on from a statement before it.
    let rest = replaced.code.blocks[end].stmts.split_off(to);
    let target = UnusedStarts::of(ir).take();
    replaced.code.blocks[start].stmts.truncate(from);
    stmts.push(Stmt::branch(target));
    replaced.code.blocks[start].stmts.extend(stmts);
    replaced.code.blocks.insert(
        end + 1,
        Block {
            start: target,
            stmts: rest,
        },
    );
    let graph = Cfg::of(&replaced);
    let mut kept = graph.reached().iter();
    replaced.code.blocks.retain(|_| kept.next() == Some(&true));
    join_only_successor(&mut replaced, target);
    let held = |register: &RegisterIndex| {
        entry.fields.iter().any(|(held, _)| held == register)
            || entry.registers.iter().any(|(held, _)| held == register)
    };
    let last = Cfg::of(&replaced).after([replaced
        .code
        .blocks
        .iter()
        .position(|block| block.start == ir.code.blocks[start].start)?]);
    let read = replaced
        .code
        .blocks
        .iter()
        .zip(last)
        .filter(|(_, after)| *after)
        .flat_map(|(block, _)| &block.stmts)
        .any(|stmt| vlk_ir::ir::visit::statement_reads(stmt).iter().any(held));
    (!read).then_some(replaced)
}

/// Puts the block at `start` at the end of the one before it on every way
/// there, if there is only one and the graph still sees every branch.
pub(super) fn join_only_successor(ir: &mut FunctionIr, start: u64) {
    let cfg = Cfg::of(ir);
    let Some(&block) = cfg.index.get(&start) else {
        return;
    };
    let [before] = cfg.predecessors[block].as_slice() else {
        return;
    };
    let before = *before;
    if cfg.successors[before] != [block] || before == block {
        return;
    }
    // A block that runs on into the next one can only move with a branch,
    // which cannot follow a conditional one in the same block.
    let last = ir.code.blocks[block].stmts.last();
    let onward = if cfg::runs_on(last) && before + 1 != block {
        if last.is_some_and(|last| last.targets().next().is_some()) {
            return;
        }
        let Some(next) = ir.code.blocks.get(block + 1) else {
            return;
        };
        Some(Stmt::branch(next.start))
    } else {
        None
    };
    let mut rest = std::mem::take(&mut ir.code.blocks[block].stmts);
    rest.extend(onward);
    let stmts = &mut ir.code.blocks[before].stmts;
    if matches!(
        stmts.last(),
        Some(Stmt {
            kind: StmtKind::Br { .. },
            ..
        })
    ) {
        stmts.pop();
    }
    stmts.extend(rest);
    ir.code.blocks.remove(block);
}

#[cfg(test)]
mod tests;
