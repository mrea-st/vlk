//! Byte pointer arguments the code reads as C strings, and those it may write through.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Block, Call, Cond, Expr, Stmt, StmtKind, cfg};
use vlk_types::types::CType;

use super::{Origins, base_origin, base_register};
use crate::types::pointer_return::CalleePrototypeLookup;

#[derive(Default)]
pub(super) struct Text {
    /// Arguments read as characters.
    pub(super) strings: FxHashSet<RegisterIndex>,
    /// Arguments accessed more than one byte at a time.
    pub(super) wide: FxHashSet<RegisterIndex>,
    /// Arguments stored through, or handed on where they may be.
    pub(super) written: FxHashSet<RegisterIndex>,
}

/// A byte loaded through an argument, plus a constant.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Byte {
    param: RegisterIndex,
    delta: u64,
}

/// A byte loaded through an argument, or a register's value, plus a constant.
#[derive(Clone, Copy)]
enum Value {
    Byte(Byte),
    Reg(RegisterIndex, u64),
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
        target: RegisterIndex,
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
type Visit<'a, V> = dyn FnMut(usize, usize, &FxHashMap<RegisterIndex, V>) + 'a;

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
    sp: RegisterIndex,
    pointer: u8,
    graph: cfg::Cfg,
    text: Text,
    /// The byte value each assignment gives, by block and position.
    assigned: Vec<Vec<(usize, Value)>>,
    uses: Vec<Vec<(usize, Use)>>,
    /// Stores of an argument to a slot that holds only it, with the argument.
    spills: Vec<(usize, usize, RegisterIndex)>,
}

impl<'a> Collector<'a> {
    pub(super) fn new(
        blocks: &'a [Block],
        callees: CalleePrototypeLookup<'a>,
        origins: &Origins,
    ) -> Self {
        Collector {
            blocks,
            callees,
            sp: origins.sp,
            pointer: origins.pointer,
            graph: cfg::Cfg::normal(blocks),
            text: Text::default(),
            assigned: (0..blocks.len()).map(|_| Vec::new()).collect(),
            uses: (0..blocks.len()).map(|_| Vec::new()).collect(),
            spills: Vec::new(),
        }
    }

    /// Takes in the statement at a block and position.
    pub(super) fn visit(
        &mut self,
        block: usize,
        position: usize,
        stmt: &Stmt,
        origin: &FxHashMap<RegisterIndex, RegisterIndex>,
        origins: &Origins,
    ) {
        let in_loop = self.graph.loops()[block].is_some();
        let text = &mut self.text;
        let of = |expr: &Expr| held_origin(expr, origin, origins);
        for operand in stmt.operands() {
            wide_loads(operand, &of, &mut text.wide);
        }
        match &stmt.kind {
            StmtKind::Assign { value, .. } => {
                if let Some(found) = byte(value, &of) {
                    self.assigned[block].push((position, found));
                }
            }
            StmtKind::Brif { cond, lhs, rhs, .. } if in_loop => {
                let loops = self.graph.loops();
                let exits = self.graph.successors[block]
                    .iter()
                    .any(|next| loops[*next] != loops[block]);
                let mut tests = vec![(*cond, lhs, rhs)];
                selections(lhs, &mut tests);
                selections(rhs, &mut tests);
                for (cond, lhs, rhs) in tests {
                    let found = Use::Compare {
                        cond,
                        lhs: byte(lhs, &of),
                        rhs: byte(rhs, &of),
                        constant: match (lhs, rhs) {
                            (_, Expr::Const(value, _)) => Some((*value, true)),
                            (Expr::Const(value, _), _) => Some((*value, false)),
                            _ => None,
                        },
                        exits,
                    };
                    self.uses[block].push((position, found));
                }
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                if let Some(target) = of(addr) {
                    text.written.insert(target);
                    if *width != 1 {
                        text.wide.insert(target);
                    } else if in_loop {
                        let found = Use::Copy {
                            value: byte(value, &of),
                            target,
                        };
                        self.uses[block].push((position, found));
                    }
                }
                if let Some(escaped) = of(value) {
                    // A spill to a frame slot that holds only this argument,
                    // or a pointer into it, is followed through its reloads.
                    if origins.slots.get(addr) == Some(&Some(escaped)) {
                        self.spills.push((block, position, escaped));
                    } else {
                        text.written.insert(escaped);
                    }
                }
            }
            StmtKind::Call(Call {
                args, convention, ..
            }) => {
                let handed: Vec<Option<RegisterIndex>> = match args {
                    Some(args) => args.iter().map(&of).collect(),
                    None => convention
                        .arguments()
                        .iter()
                        .map(|register| origin.get(register).copied())
                        .collect(),
                };
                let mut types = (self.callees)(stmt)
                    .into_iter()
                    .flat_map(|prototype| prototype.passed_params());
                for handed in handed {
                    let ty = types.next();
                    if let Some(param) = handed
                        && !ty.is_some_and(const_target)
                    {
                        text.written.insert(param);
                    }
                }
            }
            StmtKind::Machine { inputs, .. } => {
                for input in inputs {
                    let mut reads = FxHashSet::default();
                    vlk_ir::ir::visit::collect_reads(input, &mut reads);
                    text.written
                        .extend(reads.iter().filter_map(|register| origin.get(register)));
                }
            }
            StmtKind::Unsupported { .. } => {
                text.written.extend(origin.values().copied());
            }
            _ => {}
        }
    }

    pub(super) fn finish(self) -> Text {
        let Collector {
            blocks,
            sp,
            pointer,
            graph,
            mut text,
            assigned,
            uses,
            spills,
            ..
        } = self;
        if !spills.is_empty() {
            let stores = frame_stores(blocks, &graph, sp, pointer);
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
        let mut evidence: FxHashMap<RegisterIndex, Evidence> = FxHashMap::default();
        let mut compared: Vec<(RegisterIndex, RegisterIndex)> = Vec::new();
        let mut copied: Vec<(RegisterIndex, RegisterIndex)> = Vec::new();
        for_each_held(blocks, &graph, &assigned, &mut |block, position, held| {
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
                            if a.delta == 0 && b.delta == 0 && matches!(cond, Cond::Eq | Cond::Ne) {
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
                        (None, Some(found), Some((constant, false))) => {
                            if let Some(cond) = cond.swap() {
                                note(
                                    evidence.entry(found.param).or_default(),
                                    cond,
                                    found.delta,
                                    *constant,
                                    *exits,
                                );
                            }
                        }
                        _ => {}
                    },
                    Use::Copy { value, target } => {
                        if let Some(source) = resolve(*value, held).filter(|found| found.delta == 0)
                        {
                            copied.push((source.param, *target));
                        }
                    }
                }
            }
        });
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
    graph: &cfg::Cfg,
    assigned: &[Vec<(usize, Value)>],
    visit: &mut Visit<'_, Byte>,
) {
    let mut analysis = cfg::analysis(
        |held: &mut FxHashMap<RegisterIndex, Byte>, at: cfg::Place, stmt| match &stmt.kind {
            StmtKind::Assign { dest, .. } => {
                let values = &assigned[at.block];
                let value = values
                    .binary_search_by_key(&at.position, |(at, _)| *at)
                    .ok()
                    .map(|found| values[found].1);
                match resolve(value, held) {
                    Some(found) => {
                        held.insert(dest.index, found);
                    }
                    None => {
                        held.remove(&dest.index);
                    }
                }
            }
            StmtKind::Unsupported { .. } => held.clear(),
            _ => {
                if !held.is_empty() {
                    vlk_ir::ir::visit::for_each_write(stmt, |register| {
                        held.remove(&register);
                    });
                }
            }
        },
        cfg::agree,
    );
    let start = (!blocks.is_empty()).then(|| (0, FxHashMap::default()));
    let entry = cfg::forward(&mut analysis, blocks, graph, start);
    cfg::visit(&mut analysis, blocks, &entry, |held, at, _| {
        visit(at.block, at.position, held)
    });
}

fn resolve(value: Option<Value>, held: &FxHashMap<RegisterIndex, Byte>) -> Option<Byte> {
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

/// A byte loaded through an argument or held in a register, under masks
/// that keep its low byte, plus added constants.
fn byte(expr: &Expr, of: &dyn Fn(&Expr) -> Option<RegisterIndex>) -> Option<Value> {
    match expr {
        Expr::Load { addr, width: 1, .. } => {
            of(addr).map(|param| Value::Byte(Byte { param, delta: 0 }))
        }
        Expr::Reg { index, .. } => Some(Value::Reg(*index, 0)),
        Expr::SignExtend { value, .. } => byte(value, of),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(mask, _) if mask & 0xff == 0xff) => byte(lhs, of),
        Expr::Bin {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
            ..
        } => {
            let Expr::Const(constant, _) = rhs.as_ref() else {
                return None;
            };
            let added = if *op == BinOp::Add {
                *constant
            } else {
                constant.wrapping_neg()
            };
            Some(match byte(lhs, of)? {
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
    graph: &cfg::Cfg,
    sp: RegisterIndex,
    pointer: u8,
) -> Option<FxHashSet<(usize, usize)>> {
    fn escapes(expr: &Expr, frame: &FxHashMap<RegisterIndex, ()>) -> bool {
        match expr {
            Expr::Reg { index, .. } => frame.contains_key(index),
            Expr::Load { addr, .. } => address_escapes(addr, frame),
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .any(|child| escapes(child, frame)),
        }
    }
    fn address_escapes(addr: &Expr, frame: &FxHashMap<RegisterIndex, ()>) -> bool {
        match vlk_ir::ir::memory::split_offset(addr).0 {
            Expr::Reg { index, .. } if frame.contains_key(index) => false,
            _ => escapes(addr, frame),
        }
    }
    let derived = |value: &Expr, frame: &FxHashMap<RegisterIndex, ()>| {
        base_register(value, pointer).is_some_and(|base| frame.contains_key(&base))
    };
    let step = |frame: &mut FxHashMap<RegisterIndex, ()>, _: cfg::Place, stmt: &Stmt| {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind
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
    let start = (!blocks.is_empty()).then(|| (0, FxHashMap::from_iter([(sp, ())])));
    let mut analysis = cfg::analysis(step, cfg::agree);
    let entry = cfg::forward(&mut analysis, blocks, graph, start);
    cfg::visit(&mut analysis, blocks, &entry, |frame, at, stmt| {
        escaped |= match stmt {
            Stmt {
                kind: StmtKind::Assign { value, .. },
                ..
            } if derived(value, frame) => false,
            Stmt {
                kind: StmtKind::Store { addr, value, .. },
                ..
            } => {
                if !address_escapes(addr, frame) && derived(addr, frame) {
                    stores.insert((at.block, at.position));
                }
                escapes(value, frame) || address_escapes(addr, frame)
            }
            Stmt {
                kind:
                    StmtKind::Call(Call {
                        args: None,
                        convention,
                        ..
                    }),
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
            Stmt {
                kind: StmtKind::Unsupported { .. },
                ..
            } => true,
            other => other
                .operands()
                .into_iter()
                .any(|value| escapes(value, frame)),
        };
    });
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

fn wide_loads(
    expr: &Expr,
    of: &dyn Fn(&Expr) -> Option<RegisterIndex>,
    wide: &mut FxHashSet<RegisterIndex>,
) {
    if let Expr::Load { addr, width, .. } = expr
        && *width != 1
        && let Some(param) = of(addr)
    {
        wide.insert(param);
    }
    for child in vlk_ir::ir::visit::children(expr) {
        wide_loads(child, of, wide);
    }
}

/// The argument `expr` points into: through a register that holds it, or
/// through a frame slot that holds only it, plus offsets.
fn held_origin(
    expr: &Expr,
    origin: &FxHashMap<RegisterIndex, RegisterIndex>,
    origins: &Origins,
) -> Option<RegisterIndex> {
    base_origin(expr, origin, origins).or_else(|| origins.slot_origin(expr))
}

fn const_target(ty: &CType) -> bool {
    matches!(ty, CType::Pointer(target) if target.is_const())
}

#[cfg(test)]
mod tests;
