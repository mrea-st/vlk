//! Finds the arguments the code takes from a list. The code from some
//! statement on runs once for every count of registers the list may have
//! taken, with the arguments it loads kept as symbols. Where every run comes
//! by one place with the list as a sequence of `va_arg` leaves it, and with
//! the same values in the registers and the frame, that sequence stands for
//! the code in between, whatever branches it took.

use rustc_hash::{FxHashMap, FxHashSet};

use crate::analysis::counters::natural_loops;
use crate::passes::frame_slots::apart;
use vlk_ir::ir::cfg::{self, Cfg, UnusedStarts};
use vlk_ir::ir::va_list::Arg;
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, MachineInstruction, RegRef, Stmt, StmtKind};

use super::{
    ARGUMENT, FLOAT_TOP, Known, List, STACK, State, TOP, UNKNOWN, address, fresh_register,
    list_reached, loop_seed, reads_double, reads_slots, references_ranges, slot, step_held,
    take_argument,
};

/// The arguments of a region, from here down.
const ARGUMENTS: u16 = u16::MAX - 5;

/// The constants and frame addresses that frame slots hold.
type Slots = FxHashMap<(i64, u8), Expr>;

/// What is known where a run starts.
struct Entry {
    at: (usize, usize),
    slots: Slots,
    /// Registers with their values in terms of the list.
    registers: Vec<(u16, Expr)>,
    symbols: FxHashSet<u16>,
    bits: u32,
    /// Those of the registers that hold a field again as each turn of a loop
    /// ends.
    fields: Vec<(u16, (i64, u8))>,
}

/// Where a run stands before a statement, past a load of an argument.
struct Point {
    at: (usize, usize),
    state: State,
    /// Where each register was set last, and how many bits of it.
    origins: FxHashMap<u16, (Option<u64>, u8)>,
}

/// The registers of each class taken as a run starts, where it depends on them.
type Counts = [Option<i64>; 2];

/// A statement whose effect is not known, and the state before it.
type Stopped = ((usize, usize), State);

struct Run {
    counts: Counts,
    before: State,
    points: Vec<Point>,
}

/// One argument: its class, its width, and whether it is read signed.
struct Read {
    class: usize,
    width: u8,
    signed: bool,
}

struct Region {
    end: (usize, usize),
    reads: Vec<Read>,
    /// What the region leaves in the frame and in registers read past it.
    leaves: Vec<Stmt>,
}

/// Replaces one region with the arguments it takes.
pub(super) fn recover(ir: &mut FunctionIr, classes: &[List], fresh: &mut FxHashSet<u16>) -> bool {
    let list = &classes[0];
    let slots = constant_slots(ir, list);
    let fields: Vec<(i64, u8)> = list.fields();
    for block in 0..ir.blocks.len() {
        let Some(mut known) = slots[block].clone() else {
            continue;
        };
        let mut entries = Vec::new();
        for (position, stmt) in ir.blocks[block].stmts.iter().enumerate() {
            let starts = stmt
                .operands()
                .into_iter()
                .any(|expr| reads_slots(expr, list.sp, &fields));
            if starts {
                entries.push(Entry {
                    at: (block, position),
                    slots: known.clone(),
                    registers: Vec::new(),
                    symbols: FxHashSet::default(),
                    bits: 0,
                    fields: Vec::new(),
                });
            }
            step_slots(&mut known, stmt, list, ir.big_endian);
        }
        entries.extend(loop_entries(ir, list, block, &slots));
        for entry in &entries {
            if let Some(region) = find(ir, classes, entry)
                && let Some(replaced) = replace(ir, classes, entry, region, fresh)
            {
                *ir = replaced;
                return true;
            }
        }
    }
    false
}

/// The entries of a loop headed by `block` whose compiler keeps fields of the
/// list in registers from one turn to the next.
fn loop_entries(ir: &FunctionIr, list: &List, block: usize, slots: &[Option<Slots>]) -> Vec<Entry> {
    let known = slots[block].clone().unwrap_or_default();
    let mut entries = Vec::new();
    if let Some(fields) = held_at(ir, list, block).filter(|fields| !fields.is_empty()) {
        entries.push(Entry {
            at: (block, 0),
            slots: known.clone(),
            registers: Vec::new(),
            symbols: FxHashSet::default(),
            bits: 0,
            fields,
        });
    }
    if let Some(seed) = loop_seed(ir, list, block) {
        entries.push(Entry {
            at: (block, 0),
            slots: known,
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
fn constant_slots(ir: &FunctionIr, list: &List) -> Vec<Option<Slots>> {
    cfg::forward(
        &mut cfg::analysis(
            |known: &mut Slots, _, stmt| step_slots(known, stmt, list, ir.big_endian),
            cfg::agree,
        ),
        &ir.blocks,
        &Cfg::of(ir),
        [(0, Slots::default())],
    )
}

fn step_slots(known: &mut Slots, stmt: &Stmt, list: &List, big_endian: bool) {
    match &stmt.kind {
        StmtKind::Store {
            addr, value, width, ..
        } => {
            let Some(at) = slot(addr, list.sp) else {
                known.clear();
                return;
            };
            known.retain(|slot, _| apart(*slot, (at, *width)));
            let value = match value {
                Expr::Const(value, _) => {
                    let mask = vlk_ir::ir::semantics::mask(u32::from(*width) * 8);
                    Some(Expr::number(value & mask))
                }
                value => slot(value, list.sp).map(|offset| address(list.sp, offset)),
            };
            known.extend(value.map(|value| ((at, *width), value)));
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
            instruction: MachineInstruction::VaStart(_),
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
fn held_at(ir: &FunctionIr, list: &List, start: usize) -> Option<Vec<(u16, (i64, u8))>> {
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
    let entry = cfg::forward(&mut analysis, &ir.blocks, &cfg, [(0, Known::default())]);
    let leaving = cfg::leaving(&mut analysis, &ir.blocks, entry);
    let live = &cfg::live_in(ir)[start];
    let mut held: Option<Vec<(u16, (i64, u8))>> = None;
    for &before in cfg.predecessors[start]
        .iter()
        .filter(|before| !within[**before])
    {
        let known = leaving[before].as_ref()?;
        let holds = |(register, field): &(u16, (i64, u8))| {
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

fn field_value(state: &State, (offset, width): (i64, u8), sp: u16) -> Expr {
    state.read(offset, width).unwrap_or(Expr::Load {
        addr: Box::new(address(sp, offset)),
        width,
        signed: false,
    })
}

/// The list as `counts` registers of each class taken leave it.
fn before(ir: &FunctionIr, list: &List, entry: &Entry, counts: Counts) -> State {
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
    state.regs.extend(entry.registers.iter().cloned());
    for (register, field) in &entry.fields {
        let value = field_value(&state, *field, list.sp);
        state.regs.insert(*register, value);
    }
    state
}

fn float_top(list: &List) -> u16 {
    let [general, floating] = list.layout.list.descriptor().tops;
    if general == floating { TOP } else { FLOAT_TOP }
}

/// The counts of one class that the list may have where a run starts.
fn states(ir: &FunctionIr, classes: &[List], entry: &Entry, class: usize) -> Vec<i64> {
    let list = &classes[class];
    let descriptor = list.layout.list.descriptor();
    let states = list.states();
    let known = descriptor.offsets[class].and_then(|offset| {
        let field = (list.base + offset, descriptor.counter);
        let mut state = State::new(ir);
        state.memory.extend(entry.slots.clone());
        let value = state.read(field.0, field.1)?;
        states
            .iter()
            .copied()
            .find(|count| list.counter(*count) == value)
    });
    known.map_or(states, |count| vec![count])
}

/// The region from `entry` to the nearest place where one can end.
fn find(ir: &FunctionIr, classes: &[List], entry: &Entry) -> Option<Region> {
    let liveness = cfg::Liveness::of(ir);
    let loops = natural_loops(&Cfg::of(ir));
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
        let runs = runs(ir, classes, entry, further)?;
        let ends: Vec<(usize, usize)> = runs[0].points.iter().map(|point| point.at).collect();
        ends.into_iter()
            .filter(|end| !splits_loop(*end))
            .find_map(|end| {
                let ends: Vec<(&Run, &Point)> = runs
                    .iter()
                    .map(|run| Some((run, run.points.iter().find(|point| point.at == end)?)))
                    .collect::<Option<_>>()?;
                let mut live = liveness.at_end(end.0);
                let after = ir.blocks[end.0].stmts.iter().enumerate().skip(end.1);
                for (position, stmt) in after.rev() {
                    live.before(position, stmt);
                }
                let start = Progress::new(&ends);
                ordered(ir, classes, entry, &ends, &live, start, &mut Vec::new())
            })
    })
}

/// The runs from `entry` for every count they depend on.
fn runs(ir: &FunctionIr, classes: &[List], entry: &Entry, further: bool) -> Option<Vec<Run>> {
    let mut found = Vec::new();
    let mut pending: Vec<Counts> = vec![[None, None]];
    while let Some(counts) = pending.pop() {
        let before = before(ir, &classes[0], entry, counts);
        let (points, stopped) = run(ir, &classes[0], entry.at, before.clone());
        let depends = stopped.filter(|_| further || points.is_empty());
        let class = depends.and_then(|(at, state)| {
            (0..2).find(|class| {
                counts[*class].is_none() && depends_on_count(ir, &classes[*class], at, &state)
            })
        });
        match class {
            Some(class) => {
                pending.extend(states(ir, classes, entry, class).into_iter().map(|count| {
                    let mut counts = counts;
                    counts[class] = Some(count);
                    counts
                }))
            }
            None if points.is_empty() => return None,
            None => found.push(Run {
                counts,
                before,
                points,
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
    (block, position): (usize, usize),
    state: &State,
) -> bool {
    let Some(offset) = list.offset() else {
        return false;
    };
    let field = [(offset, list.layout.list.descriptor().counter)];
    let stmt = &ir.blocks[block].stmts[position];
    stmt.operands()
        .into_iter()
        .any(|expr| reads_slots(expr, list.sp, &field))
        || vlk_ir::ir::visit::statement_reads(stmt)
            .iter()
            .filter_map(|register| state.regs.get(register))
            .any(|value| reads_slots(value, list.sp, &field))
}

/// Runs the code from `start` on and gives each place past the first load of
/// an argument, up to the first statement whose effect is not known, with
/// that statement.
fn run(
    ir: &FunctionIr,
    list: &List,
    start: (usize, usize),
    mut state: State,
) -> (Vec<Point>, Option<Stopped>) {
    let mut points = Vec::new();
    let mut origins = FxHashMap::default();
    let mut seen = FxHashSet::default();
    let (mut block, mut from) = start;
    while seen.insert(block) {
        let Some(contents) = ir.blocks.get(block) else {
            break;
        };
        let mut next = Some(block + 1);
        for (position, stmt) in contents.stmts.iter().enumerate().skip(from) {
            let at = (block, position);
            if !state.loaded.is_empty() {
                points.push(Point {
                    at,
                    state: state.clone(),
                    origins: origins.clone(),
                });
            }
            let stopped = state.clone();
            match step(ir, list, &mut state, stmt) {
                Some(Flow::On) => {}
                Some(Flow::To(target)) => {
                    next = target;
                    break;
                }
                None => return (points, Some((at, stopped))),
            }
            if let StmtKind::Assign { dest, .. } = &stmt.kind {
                origins.insert(dest.index, (stmt.origin(), dest.width));
            }
        }
        let Some(target) = next else {
            break;
        };
        (block, from) = (target, 0);
    }
    (points, None)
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
    let block = |start: u64| ir.blocks.iter().position(|block| block.start == start);
    match known.kind {
        StmtKind::Assign { dest, value, .. } if matches!(dest.width, 32 | 64) => {
            let value = if dest.width == 32 {
                list.cut_to_word(value)
            } else {
                value
            };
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
                Expr::Const(value, _) => {
                    Expr::number(value & vlk_ir::ir::semantics::mask(u32::from(width) * 8))
                }
                value => value,
            };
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

/// How far a sequence of arguments has moved the list in each run, and where
/// each run finds the arguments.
#[derive(Clone)]
struct Progress {
    runs: Vec<(Counts, Expr, Vec<Expr>)>,
}

impl Progress {
    fn new(ends: &[(&Run, &Point)]) -> Self {
        Self {
            runs: ends
                .iter()
                .map(|(run, _)| (run.counts, Expr::reg(STACK, 64), Vec::new()))
                .collect(),
        }
    }

    /// The same past one more argument of `list`; none where a run does not
    /// load it.
    fn past(&self, list: &List, ends: &[(&Run, &Point)], big_endian: bool) -> Option<(Self, u8)> {
        let mut next = self.clone();
        let mut width = None;
        for ((counts, stack, places), (_, point)) in next.runs.iter_mut().zip(ends) {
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
                        .all(|load| point.state.loaded.contains(load))
            })?;
            if places.contains(&place) || *width.get_or_insert(loaded) != loaded {
                return None;
            }
            places.push(place);
        }
        Some((next, width?))
    }

    /// Whether each run ends with the list moved so far and no further.
    fn complete(&self, list: &List, ends: &[(&Run, &Point)]) -> bool {
        let descriptor = list.layout.list.descriptor();
        let read = |state: &State, field| field_value(state, field, list.sp);
        self.runs
            .iter()
            .zip(ends)
            .all(|((counts, stack, _), (run, point))| {
                let counted = counts
                    .iter()
                    .zip(descriptor.offsets)
                    .all(|(count, offset)| {
                        offset.is_none_or(|offset| {
                            let field = (list.base + offset, descriptor.counter);
                            let expected = match count {
                                Some(count) => list.counter(*count),
                                None => read(&run.before, field),
                            };
                            read(&point.state, field) == expected
                        })
                    });
                let tops = descriptor.tops.into_iter().all(|top| {
                    let field = (list.base + top, descriptor.pointer);
                    !list.layout.has_register_area()
                        || read(&point.state, field) == read(&run.before, field)
                });
                counted && tops && read(&point.state, (list.stack(), descriptor.pointer)) == *stack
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

/// The region for the first sequence of arguments, extending `reads`, that
/// every run took.
fn ordered(
    ir: &FunctionIr,
    classes: &[List],
    entry: &Entry,
    ends: &[(&Run, &Point)],
    live: &cfg::Live<'_>,
    progress: Progress,
    reads: &mut Vec<Read>,
) -> Option<Region> {
    if !reads.is_empty()
        && progress.complete(&classes[0], ends)
        && let Some(region) = agreed(ir, classes, entry, ends, live, &progress, reads)
    {
        return Some(region);
    }
    (0..classes.len()).find_map(|class| {
        let (next, width) = progress.past(&classes[class], ends, ir.big_endian)?;
        reads.push(Read {
            class,
            width,
            signed: false,
        });
        let found = ordered(ir, classes, entry, ends, live, next, reads);
        reads.pop();
        found
    })
}

fn argument(read: usize) -> Expr {
    Expr::reg(ARGUMENTS - read as u16, 64)
}

/// `expr` with each argument it loads from `places` named by its number.
fn name_arguments(
    expr: &mut Expr,
    classes: &[List],
    reads: &[Read],
    places: &[Expr],
    big_endian: bool,
) {
    for (number, (read, place)) in reads.iter().zip(places).enumerate() {
        let list = &classes[read.class];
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

/// The region to the end of `ends`, when every run leaves the same values
/// there.
fn agreed(
    ir: &FunctionIr,
    classes: &[List],
    entry: &Entry,
    ends: &[(&Run, &Point)],
    live: &cfg::Live<'_>,
    progress: &Progress,
    reads: &[Read],
) -> Option<Region> {
    let list = &classes[0];
    let (_, first) = ends.first()?;
    let end = first.at;
    let held = |register: u16| {
        entry
            .fields
            .iter()
            .find(|(held, _)| *held == register)
            .map(|(_, field)| *field)
    };
    let seeded = |register: u16| {
        entry
            .registers
            .iter()
            .any(|(seeded, _)| *seeded == register)
    };
    let written: FxHashSet<(i64, u8)> = ends
        .iter()
        .flat_map(|(_, point)| &point.state.writes)
        .filter(|(offset, _)| !list.holds(*offset))
        .copied()
        .collect();
    let named = |run: usize, value: &Expr| {
        let mut value = value.clone();
        name_arguments(
            &mut value,
            classes,
            reads,
            &progress.runs[run].2,
            ir.big_endian,
        );
        value
    };
    // What each run leaves in a register or a slot, when they agree.
    let common = |value: &dyn Fn(&State) -> Option<Expr>| {
        let mut values = ends
            .iter()
            .enumerate()
            .map(|(run, (_, point))| Some(named(run, &value(&point.state)?)));
        let first = values.next()??;
        values
            .all(|value| value.as_ref() == Some(&first))
            .then_some(first)
    };
    let mut left = Vec::new();
    let mut slots: Vec<(i64, u8)> = written.iter().copied().collect();
    slots.sort_unstable();
    for (offset, width) in slots {
        let value = common(&|state| state.memory.get(&(offset, width)).cloned());
        match value {
            Some(value) => left.push((Place::Slot(offset, width), value)),
            None if read_past(ir, list, end, (offset, width)) => return None,
            None => {}
        }
    }
    let mut registers: Vec<u16> = ends
        .iter()
        .flat_map(|(_, point)| point.state.regs.keys().copied())
        .filter(|register| live.contains(*register) && !seeded(*register))
        .collect();
    registers.sort_unstable();
    registers.dedup();
    for register in registers {
        if let Some(field) = held(register) {
            if ends.iter().any(|(_, point)| {
                point.state.regs.get(&register) != Some(&field_value(&point.state, field, list.sp))
            }) {
                return None;
            }
            continue;
        }
        let whole = Expr::reg(register, 64);
        let value =
            common(&|state| Some(state.regs.get(&register).cloned().unwrap_or(whole.clone())))?;
        if value != whole {
            left.push((Place::Register(register), value));
        }
    }
    let placeholders = [TOP, FLOAT_TOP, STACK, UNKNOWN];
    if left.iter().any(|(_, value)| {
        placeholders
            .iter()
            .any(|register| vlk_ir::ir::visit::reads_register(value, *register))
    }) {
        return None;
    }
    // Each turn of a loop starts with the registers as the last one left them.
    if !entry.fields.is_empty() {
        let cfg = Cfg::of(ir);
        let within = cfg.after([entry.at.0]);
        let again: Vec<usize> = cfg.predecessors[entry.at.0]
            .iter()
            .copied()
            .filter(|before| within[*before])
            .collect();
        let changed = ir.blocks[end.0].stmts[end.1..].iter().any(|stmt| {
            matches!(&stmt.kind, StmtKind::Store { .. })
                || entry.fields.iter().any(|(register, _)| {
                    vlk_ir::ir::visit::statement_writes_register(stmt, *register)
                })
        });
        if changed || again != [end.0] {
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
    let reads = reads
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
                    .any(|stmt| reads_double(ir, stmt, ARGUMENTS - number as u16))
            };
            (list.layout.has_register_area() || double() == classes[read.class].floating)
                .then_some(Read { signed, ..*read })
        })
        .collect::<Option<_>>()?;
    Some(Region { end, reads, leaves })
}

/// Whether what the runs leave in `slot` may be read past `end`: before a
/// store replaces it, or through an address of it that the code keeps.
fn read_past(ir: &FunctionIr, list: &List, end: (usize, usize), slot: (i64, u8)) -> bool {
    let sp = list.sp;
    if ir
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
        for stmt in &ir.blocks[block].stmts[from..] {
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
                    .landing_pads
                    .iter()
                    .any(|(pad, _)| *pad == ir.blocks[next].start);
            if (!replaced || unwinds) && entered.insert(next) {
                pending.push((next, 0));
            }
        }
    }
    false
}

/// Whether `stmt` uses an address inside `range` for more than one access
/// there.
fn keeps_address(stmt: &Stmt, sp: u16, range: (i64, u8)) -> bool {
    fn keeps(expr: &Expr, sp: u16, range: (i64, u8)) -> bool {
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
fn replaces(stmt: &Stmt, sp: u16, (start, size): (i64, u8)) -> bool {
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
    Register(u16),
    Slot(i64, u8),
}

/// `values` so that no place is set before another value reads what it held.
fn in_order(mut values: Vec<(Place, Expr)>, sp: u16) -> Option<Vec<(Place, Expr)>> {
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
    fresh: &mut FxHashSet<u16>,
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
    let rest = replaced.blocks[end].stmts.split_off(to);
    let target = UnusedStarts::of(ir).take();
    replaced.blocks[start].stmts.truncate(from);
    stmts.push(Stmt::branch(target));
    replaced.blocks[start].stmts.extend(stmts);
    replaced.blocks.insert(
        end + 1,
        Block {
            start: target,
            stmts: rest,
        },
    );
    let graph = Cfg::of(&replaced);
    let mut kept = graph.reached().iter();
    replaced.blocks.retain(|_| kept.next() == Some(&true));
    join_only_successor(&mut replaced, target);
    let held = |register: &u16| {
        entry.fields.iter().any(|(held, _)| held == register)
            || entry.registers.iter().any(|(held, _)| held == register)
    };
    let last = Cfg::of(&replaced).after([replaced
        .blocks
        .iter()
        .position(|block| block.start == ir.blocks[start].start)?]);
    let read = replaced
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
fn join_only_successor(ir: &mut FunctionIr, start: u64) {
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
    let last = ir.blocks[block].stmts.last();
    let onward = if cfg::runs_on(last) && before + 1 != block {
        if last.is_some_and(|last| last.targets().next().is_some()) {
            return;
        }
        let Some(next) = ir.blocks.get(block + 1) else {
            return;
        };
        Some(Stmt::branch(next.start))
    } else {
        None
    };
    let mut rest = std::mem::take(&mut ir.blocks[block].stmts);
    rest.extend(onward);
    let stmts = &mut ir.blocks[before].stmts;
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
    ir.blocks.remove(block);
}

#[cfg(test)]
mod tests;
