//! Byte pointer arguments the code reads as C strings, and those it may write through.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::{BinOp, Block, Cond, Expr, Stmt};
use vlk_types::types::CType;

use super::{CalleePrototypeLookup, Origins, base_origin, base_register};

#[derive(Default)]
pub(super) struct Text {
    /// Arguments read as characters.
    pub(super) strings: FxHashSet<u16>,
    /// Arguments accessed more than one byte at a time.
    pub(super) wide: FxHashSet<u16>,
    /// Arguments stored through, or handed on where they may be.
    pub(super) written: FxHashSet<u16>,
}

/// A byte loaded through an argument, plus a constant.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Byte {
    param: u16,
    delta: u64,
}

/// A byte loaded through an argument, or a register's value, plus a constant.
#[derive(Clone, Copy)]
enum Value {
    Byte(Byte),
    Reg(u16, u64),
}

enum Use {
    Compare {
        cond: Cond,
        lhs: Option<Value>,
        rhs: Option<Value>,
        /// The constant compared with, and whether it is the right operand.
        constant: Option<(u64, bool)>,
        exits: bool,
    },
    Copy {
        value: Option<Value>,
        target: u16,
    },
}

#[derive(Default)]
struct Evidence {
    /// A loop that ends at a zero byte.
    terminated: bool,
    /// A test for a range of printable characters.
    range: bool,
    /// The printable characters compared with.
    characters: FxHashSet<u64>,
}

/// A visit of a statement's block and position with the bytes held before it.
type Visit<'a, V> = dyn FnMut(usize, usize, &FxHashMap<u16, V>) + 'a;
/// A transfer through a statement at a block and position.
type Step<'a, K, V> = dyn Fn(usize, usize, &Stmt, &mut FxHashMap<K, V>) + 'a;
/// A visit of a statement at a block and position with what holds before it.
type StatementVisit<'a, K, V> = dyn FnMut(usize, usize, &Stmt, &FxHashMap<K, V>) + 'a;

const PRINTABLE: std::ops::RangeInclusive<u64> = 0x20..=0x7e;

/// Collects what the statements do with the arguments while the caller walks
/// them with their origins.
///
/// Evidence is only taken from loops: a loop that ends at a zero byte, a
/// test for a range of printable characters, or comparisons with two
/// printable characters. Bytes compared with or copied from a string's are
/// characters too.
pub(super) struct Collector<'a> {
    blocks: &'a [Block],
    callees: CalleePrototypeLookup<'a>,
    sp: u16,
    successors: Vec<Vec<usize>>,
    loops: Vec<Option<usize>>,
    firsts: FxHashMap<*const Stmt, usize>,
    block: usize,
    position: usize,
    text: Text,
    /// The byte value each assignment gives, by block and position.
    assigned: Vec<Vec<(usize, Value)>>,
    uses: Vec<Vec<(usize, Use)>>,
    /// Stores of an argument to a slot that holds only it, with the argument.
    spills: Vec<(usize, usize, u16)>,
}

impl<'a> Collector<'a> {
    pub(super) fn new(blocks: &'a [Block], callees: CalleePrototypeLookup<'a>, sp: u16) -> Self {
        let mut starts: FxHashMap<u64, usize> = FxHashMap::default();
        for (index, block) in blocks.iter().enumerate() {
            starts.entry(block.start).or_insert(index);
        }
        let successors: Vec<Vec<usize>> = blocks
            .iter()
            .enumerate()
            .map(|(index, block)| {
                vlk_ir::ir::cfg::normal_successors(
                    block.stmts.last(),
                    (index + 1 < blocks.len()).then_some(index + 1),
                    |address| starts.get(&address).copied(),
                    vlk_ir::ir::cfg::UnknownBranch::Fallthrough,
                )
            })
            .collect();
        let loops = vlk_ir::ir::cfg::loop_components(&successors);
        let firsts = blocks
            .iter()
            .enumerate()
            .filter_map(|(index, block)| {
                block.stmts.first().map(|stmt| (stmt as *const Stmt, index))
            })
            .collect();
        Collector {
            blocks,
            callees,
            sp,
            successors,
            loops,
            firsts,
            block: 0,
            position: 0,
            text: Text::default(),
            assigned: (0..blocks.len()).map(|_| Vec::new()).collect(),
            uses: (0..blocks.len()).map(|_| Vec::new()).collect(),
            spills: Vec::new(),
        }
    }

    /// Takes in a statement; the walk visits each block's statements in order.
    pub(super) fn visit(&mut self, stmt: &Stmt, origin: &FxHashMap<u16, u16>, origins: &Origins) {
        match self.firsts.get(&(stmt as *const Stmt)) {
            Some(block) => {
                self.block = *block;
                self.position = 0;
            }
            None => self.position += 1,
        }
        let (block, position) = (self.block, self.position);
        let in_loop = self.loops[block].is_some();
        let text = &mut self.text;
        for operand in stmt.operands() {
            wide_loads(operand, origin, &mut text.wide);
        }
        match stmt {
            Stmt::Assign { value, .. } => {
                if let Some(found) = byte(value, origin) {
                    self.assigned[block].push((position, found));
                }
            }
            Stmt::Brif { cond, lhs, rhs, .. } if in_loop => {
                let loops = &self.loops;
                let exits = self.successors[block]
                    .iter()
                    .any(|next| loops[*next] != loops[block]);
                let mut tests = vec![(*cond, lhs, rhs)];
                selections(lhs, &mut tests);
                selections(rhs, &mut tests);
                for (cond, lhs, rhs) in tests {
                    let found = Use::Compare {
                        cond,
                        lhs: byte(lhs, origin),
                        rhs: byte(rhs, origin),
                        constant: match (lhs, rhs) {
                            (_, Expr::Const(value)) => Some((*value, true)),
                            (Expr::Const(value), _) => Some((*value, false)),
                            _ => None,
                        },
                        exits,
                    };
                    self.uses[block].push((position, found));
                }
            }
            Stmt::Store {
                addr, value, width, ..
            } => {
                if let Some(target) = base_origin(addr, origin) {
                    text.written.insert(target);
                    if *width != 1 {
                        text.wide.insert(target);
                    } else if in_loop {
                        let found = Use::Copy {
                            value: byte(value, origin),
                            target,
                        };
                        self.uses[block].push((position, found));
                    }
                }
                if let Some(escaped) = base_origin(value, origin) {
                    // A spill to a frame slot that holds only this argument
                    // is followed through its reloads.
                    if matches!(value, Expr::Reg { .. })
                        && origins.slots.get(addr) == Some(&Some(escaped))
                    {
                        self.spills.push((block, position, escaped));
                    } else {
                        text.written.insert(escaped);
                    }
                }
            }
            Stmt::Call {
                args, convention, ..
            } => {
                let handed: Vec<Option<u16>> = match args {
                    Some(args) => args.iter().map(|arg| base_origin(arg, origin)).collect(),
                    None => convention
                        .arguments()
                        .iter()
                        .map(|register| origin.get(register).copied())
                        .collect(),
                };
                let mut types = (self.callees)(stmt)
                    .into_iter()
                    .flat_map(|prototype| prototype.integer_params());
                for handed in handed {
                    let ty = types.next();
                    if let Some(param) = handed
                        && !ty.is_some_and(const_target)
                    {
                        text.written.insert(param);
                    }
                }
            }
            Stmt::Machine { inputs, .. } => {
                for input in inputs {
                    let mut reads = FxHashSet::default();
                    vlk_ir::ir::visit::expr_reads(input, &mut reads);
                    text.written
                        .extend(reads.iter().filter_map(|register| origin.get(register)));
                }
            }
            Stmt::Unsupported { .. } => {
                text.written.extend(origin.values().copied());
            }
            _ => {}
        }
    }

    pub(super) fn finish(self) -> Text {
        let Collector {
            blocks,
            sp,
            successors,
            mut text,
            assigned,
            uses,
            spills,
            ..
        } = self;
        if !spills.is_empty() {
            let stores = frame_stores(blocks, &successors, sp);
            for (block, position, param) in spills {
                if !stores
                    .as_ref()
                    .is_some_and(|stores| stores.contains(&(block, position)))
                {
                    text.written.insert(param);
                }
            }
        }
        if uses.iter().all(Vec::is_empty) {
            return text;
        }
        let mut evidence: FxHashMap<u16, Evidence> = FxHashMap::default();
        let mut compared: Vec<(u16, u16)> = Vec::new();
        let mut copied: Vec<(u16, u16)> = Vec::new();
        for_each_held(
            blocks,
            &successors,
            &assigned,
            &mut |block, position, held| {
                let at = &uses[block];
                let first = at.partition_point(|(used, _)| *used < position);
                for (_, found) in at[first..].iter().take_while(|(used, _)| *used == position) {
                    match found {
                        Use::Compare {
                            cond,
                            lhs,
                            rhs,
                            constant,
                            exits,
                        } => match (resolve(*lhs, held), resolve(*rhs, held), constant) {
                            (Some(a), Some(b), _) => {
                                if a.delta == 0
                                    && b.delta == 0
                                    && matches!(cond, Cond::Eq | Cond::Ne)
                                {
                                    compared.push((a.param, b.param));
                                }
                            }
                            (Some(found), None, Some((constant, true))) => note(
                                evidence.entry(found.param).or_default(),
                                *cond,
                                found.delta,
                                *constant,
                                *exits,
                            ),
                            (None, Some(found), Some((constant, false))) => note(
                                evidence.entry(found.param).or_default(),
                                swapped(*cond),
                                found.delta,
                                *constant,
                                *exits,
                            ),
                            _ => {}
                        },
                        Use::Copy { value, target } => {
                            if let Some(source) =
                                resolve(*value, held).filter(|found| found.delta == 0)
                            {
                                copied.push((source.param, *target));
                            }
                        }
                    }
                }
            },
        );
        text.strings = evidence
            .into_iter()
            .filter(|(_, found)| found.terminated || found.range || found.characters.len() >= 2)
            .map(|(param, _)| param)
            .collect();
        loop {
            let before = text.strings.len();
            for (a, b) in &compared {
                if text.strings.contains(a) || text.strings.contains(b) {
                    text.strings.insert(*a);
                    text.strings.insert(*b);
                }
            }
            for (source, target) in &copied {
                if text.strings.contains(source) {
                    text.strings.insert(*target);
                }
            }
            if text.strings.len() == before {
                break;
            }
        }
        text
    }
}

/// Visits each statement with the registers that hold loaded bytes on
/// every path to it.
fn for_each_held(
    blocks: &[Block],
    successors: &[Vec<usize>],
    assigned: &[Vec<(usize, Value)>],
    visit: &mut Visit<'_, Byte>,
) {
    let step =
        |block: usize, position: usize, stmt: &Stmt, held: &mut FxHashMap<u16, Byte>| match stmt {
            Stmt::Assign { dest, .. } => {
                let at = &assigned[block];
                let value = at
                    .binary_search_by_key(&position, |(at, _)| *at)
                    .ok()
                    .map(|found| at[found].1);
                match resolve(value, held) {
                    Some(found) => {
                        held.insert(dest.index, found);
                    }
                    None => {
                        held.remove(&dest.index);
                    }
                }
            }
            Stmt::Unsupported { .. } => held.clear(),
            _ => {
                if !held.is_empty() {
                    vlk_ir::ir::visit::for_each_write(stmt, |register| {
                        held.remove(&register);
                    });
                }
            }
        };
    forward(
        blocks,
        successors,
        FxHashMap::default(),
        &step,
        &mut |block, position, _, held| visit(block, position, held),
    );
}

/// Runs `step` forward to a fixed point, keeping what every predecessor
/// agrees on, then visits each statement with what holds before it.
fn forward<K: Copy + Eq + std::hash::Hash, V: Copy + Eq>(
    blocks: &[Block],
    successors: &[Vec<usize>],
    start: FxHashMap<K, V>,
    step: &Step<'_, K, V>,
    visit: &mut StatementVisit<'_, K, V>,
) {
    if blocks.is_empty() {
        return;
    }
    let mut entry: Vec<Option<FxHashMap<K, V>>> = vec![None; blocks.len()];
    entry[0] = Some(start);
    let mut work = vec![0];
    while let Some(index) = work.pop() {
        let mut state = entry[index].clone().expect("visited");
        for (position, stmt) in blocks[index].stmts.iter().enumerate() {
            step(index, position, stmt, &mut state);
        }
        for &next in &successors[index] {
            let merged = match &entry[next] {
                None => state.clone(),
                Some(old) => old
                    .iter()
                    .filter(|(key, value)| state.get(key) == Some(value))
                    .map(|(key, value)| (*key, *value))
                    .collect(),
            };
            if entry[next].as_ref() != Some(&merged) {
                entry[next] = Some(merged);
                work.push(next);
            }
        }
    }
    for (index, block) in blocks.iter().enumerate() {
        let Some(mut state) = entry[index].clone() else {
            continue;
        };
        for (position, stmt) in block.stmts.iter().enumerate() {
            visit(index, position, stmt, &state);
            step(index, position, stmt, &mut state);
        }
    }
}

fn resolve(value: Option<Value>, held: &FxHashMap<u16, Byte>) -> Option<Byte> {
    match value? {
        Value::Byte(found) => Some(found),
        Value::Reg(register, delta) => held.get(&register).map(|found| Byte {
            param: found.param,
            delta: found.delta.wrapping_add(delta),
        }),
    }
}

/// Notes what comparing `byte + delta` with `constant` tests: the end of
/// the string where the zero test leaves the loop, a printable character,
/// or a range of them as `(c - first) <u count`.
fn note(evidence: &mut Evidence, cond: Cond, delta: u64, constant: u64, exits: bool) {
    if delta == 0 {
        if !matches!(cond, Cond::Eq | Cond::Ne) {
            return;
        }
        if constant == 0 {
            evidence.terminated |= exits;
        } else if PRINTABLE.contains(&constant) {
            evidence.characters.insert(constant);
        }
        return;
    }
    let first = delta.wrapping_neg() & 0xff;
    let count = match cond {
        Cond::Cc | Cond::Cs => constant,
        Cond::Ls | Cond::Hi => constant.saturating_add(1),
        _ => return,
    };
    evidence.range |= count > 1
        && PRINTABLE.contains(&first)
        && first.saturating_add(count - 1) <= *PRINTABLE.end();
}

/// The condition that holds with the operands the other way round.
fn swapped(cond: Cond) -> Cond {
    match cond {
        Cond::Cs => Cond::Ls,
        Cond::Ls => Cond::Cs,
        Cond::Cc => Cond::Hi,
        Cond::Hi => Cond::Cc,
        Cond::Ge => Cond::Le,
        Cond::Le => Cond::Ge,
        Cond::Gt => Cond::Lt,
        Cond::Lt => Cond::Gt,
        other => other,
    }
}

/// A byte loaded through an argument or held in a register, under masks
/// that keep its low byte, plus added constants.
fn byte(expr: &Expr, origin: &FxHashMap<u16, u16>) -> Option<Value> {
    match expr {
        Expr::Load { addr, width: 1, .. } => {
            base_origin(addr, origin).map(|param| Value::Byte(Byte { param, delta: 0 }))
        }
        Expr::Reg { index, .. } => Some(Value::Reg(*index, 0)),
        Expr::SignExtend { value, .. } => byte(value, origin),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(mask) if mask & 0xff == 0xff) => byte(lhs, origin),
        Expr::Bin {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
        } => {
            let Expr::Const(constant) = rhs.as_ref() else {
                return None;
            };
            let added = if *op == BinOp::Add {
                *constant
            } else {
                constant.wrapping_neg()
            };
            Some(match byte(lhs, origin)? {
                Value::Byte(found) => Value::Byte(Byte {
                    delta: found.delta.wrapping_add(added),
                    ..found
                }),
                Value::Reg(register, delta) => Value::Reg(register, delta.wrapping_add(added)),
            })
        }
        _ => None,
    }
}

/// The stores into the frame, through the stack pointer or a register set
/// from it; `None` where a frame address is used for anything else.
fn frame_stores(
    blocks: &[Block],
    successors: &[Vec<usize>],
    sp: u16,
) -> Option<FxHashSet<(usize, usize)>> {
    fn escapes(expr: &Expr, frame: &FxHashMap<u16, ()>) -> bool {
        match expr {
            Expr::Reg { index, .. } => frame.contains_key(index),
            Expr::Load { addr, .. } => address_escapes(addr, frame),
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .any(|child| escapes(child, frame)),
        }
    }
    fn address_escapes(addr: &Expr, frame: &FxHashMap<u16, ()>) -> bool {
        match vlk_ir::ir::memory::split_offset(addr).0 {
            Expr::Reg { index, .. } if frame.contains_key(index) => false,
            _ => escapes(addr, frame),
        }
    }
    let derived = |value: &Expr, frame: &FxHashMap<u16, ()>| {
        base_register(value).is_some_and(|base| frame.contains_key(&base))
    };
    let step = |_: usize, _: usize, stmt: &Stmt, frame: &mut FxHashMap<u16, ()>| {
        if let Stmt::Assign { dest, value, .. } = stmt
            && derived(value, frame)
        {
            frame.insert(dest.index, ());
            return;
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            if register != sp {
                frame.remove(&register);
            }
        });
    };
    let mut stores = FxHashSet::default();
    let mut escaped = false;
    forward(
        blocks,
        successors,
        FxHashMap::from_iter([(sp, ())]),
        &step,
        &mut |block, position, stmt, frame| {
            escaped |= match stmt {
                Stmt::Assign { value, .. } if derived(value, frame) => false,
                Stmt::Store { addr, value, .. } => {
                    if !address_escapes(addr, frame) && derived(addr, frame) {
                        stores.insert((block, position));
                    }
                    escapes(value, frame) || address_escapes(addr, frame)
                }
                Stmt::Call {
                    args: None,
                    convention,
                    ..
                } => {
                    convention
                        .arguments()
                        .iter()
                        .any(|register| frame.contains_key(register))
                        || stmt
                            .operands()
                            .into_iter()
                            .any(|value| escapes(value, frame))
                }
                Stmt::Unsupported { .. } => true,
                other => other
                    .operands()
                    .into_iter()
                    .any(|value| escapes(value, frame)),
            };
        },
    );
    (!escaped).then_some(stores)
}

/// The comparisons that select values within a branch condition.
fn selections<'e>(expr: &'e Expr, out: &mut Vec<(Cond, &'e Expr, &'e Expr)>) {
    if let Expr::Select { cond, lhs, rhs, .. } = expr {
        out.push((*cond, lhs, rhs));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        selections(child, out);
    }
}

fn wide_loads(expr: &Expr, origin: &FxHashMap<u16, u16>, wide: &mut FxHashSet<u16>) {
    if let Expr::Load { addr, width, .. } = expr
        && *width != 1
        && let Some(param) = base_origin(addr, origin)
    {
        wide.insert(param);
    }
    for child in vlk_ir::ir::visit::children(expr) {
        wide_loads(child, origin, wide);
    }
}

fn const_target(ty: &CType) -> bool {
    matches!(ty, CType::Pointer(target)
        if matches!(target.as_ref(), CType::Named(name)
            if name.split_whitespace().any(|word| word == "const")))
}

#[cfg(test)]
mod tests;
