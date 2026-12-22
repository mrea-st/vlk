//! The arguments past the registers that the caller stores for a call whose
//! callee does not tell how many it takes.

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
use vlk_types::types::Convention;

use crate::passes::frame_slots::frame_slot;

/// A value stored since the last call.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Value {
    width: u8,
    /// Whether it can only be there for a call. Unoptimized code also stores
    /// variables it never reads.
    certain: bool,
}

/// The values stored since the last call, by their offset from the stack
/// pointer.
pub(super) type Stored = FxHashMap<i64, Value>;

/// The address `expr` without the masks that make it and its parts 32-bit
/// ones.
fn unmasked(expr: &Expr) -> Expr {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if **rhs == Expr::Const(0xffff_ffff) => unmasked(lhs),
        Expr::Bin {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
        } => Expr::Bin {
            op: *op,
            lhs: Box::new(unmasked(lhs)),
            rhs: Box::new(unmasked(rhs)),
        },
        expr => expr.clone(),
    }
}

/// Takes the arguments from each call of an import nothing declares that was
/// given every argument register, and gives them by the call's address. The
/// stack may hold more, whose stores must stay until they are looked for.
pub(super) fn take_shown(
    ir: &mut FunctionIr,
    image: &vlk_loader::loader::Image,
) -> FxHashMap<u64, Vec<Expr>> {
    let mut taken = FxHashMap::default();
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        let Some(target) = crate::lift::called(image, stmt) else {
            continue;
        };
        let Stmt::Call {
            convention,
            args,
            at: Some(at),
            ..
        } = stmt
        else {
            continue;
        };
        let registers = convention.arguments();
        let full = !registers.is_empty()
            && args.as_ref().is_some_and(|args| {
                registers.iter().all(|register| {
                    args.iter()
                        .any(|arg| matches!(arg, Expr::Reg { index, .. } if index == register))
                })
            });
        if full && crate::analysis::import_arguments::undeclared(image, target) {
            taken.extend(args.take().map(|args| (*at, args)));
        }
    }
    taken
}

/// What the code tells before its frame accesses are simplified, which
/// drops the loads of a variable that only another register needs.
#[derive(Default)]
pub(super) struct Before {
    /// The places the function loads from, by their offset from the stack
    /// pointer on entry.
    loaded: Vec<(i64, i64)>,
    /// The lowest the entry block moves the stack pointer.
    depth: i64,
    /// The addresses of the stores that stand among the arguments of a call.
    pub(super) within: FxHashSet<u64>,
}

impl Before {
    pub(super) fn of(ir: &FunctionIr) -> Self {
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        let mut before = Self::default();
        let mut bases: FxHashMap<u16, i64> = FxHashMap::default();
        // Where the entry block leaves the stack pointer, the others find it;
        // only one that ends the function moves it again.
        let mut settled = Some(0);
        for (position, block) in ir.blocks.iter().enumerate() {
            let mut frame = settled;
            let within = within_calls(&block.stmts, ir.convention, position == 0);
            before.within.extend(
                block
                    .stmts
                    .iter()
                    .zip(within)
                    .filter(|(stmt, within)| *within && matches!(stmt, Stmt::Store { .. }))
                    .filter_map(|(stmt, _)| stmt.origin()),
            );
            for stmt in &block.stmts {
                if !matches!(stmt, Stmt::Call { .. }) {
                    for expr in stmt.operands() {
                        before.collect(expr, frame, sp, &bases);
                    }
                }
                // The frame pointer, which the entry block sets and the end
                // of the function restores.
                if position == 0
                    && let Stmt::Assign { dest, value, .. } = stmt
                    && dest.index != sp
                {
                    match frame.and_then(|frame| frame_slot(&unmasked(value), frame, sp)) {
                        Some(base) => bases.insert(dest.index, base),
                        None => bases.remove(&dest.index),
                    };
                }
                if let Stmt::Assign { dest, value, .. } = stmt
                    && dest.index == sp
                {
                    let value = &unmasked(value);
                    frame = frame
                        .and_then(|frame| frame_slot(value, frame, sp))
                        .or_else(|| {
                            bases
                                .iter()
                                .find_map(|(register, base)| frame_slot(value, *base, *register))
                        });
                    if position == 0 {
                        before.depth = before.depth.min(frame.unwrap_or(0));
                    }
                }
            }
            if position == 0 {
                settled = frame;
                bases.retain(|register, _| !ir.convention.clobbers_register(None, *register));
            }
        }
        before
    }

    fn collect(&mut self, expr: &Expr, frame: Option<i64>, sp: u16, bases: &FxHashMap<u16, i64>) {
        if let Expr::Load { addr, width, .. } = expr {
            let addr = &unmasked(addr);
            let at = frame
                .and_then(|frame| frame_slot(addr, frame, sp))
                .or_else(|| {
                    bases
                        .iter()
                        .find_map(|(register, base)| frame_slot(addr, *base, *register))
                });
            if let Some(at) = at {
                self.loaded.push((at, at + i64::from(*width)));
            }
        }
        for child in vlk_ir::ir::visit::children(expr) {
            self.collect(child, frame, sp, bases);
        }
    }
}

/// What says that a stored value is the function's own rather than an
/// argument: it loads it again, or has an address at or below it that may
/// reach it.
pub(super) struct Own {
    sp: u16,
    loaded: Vec<(i64, i64)>,
    addressed: Option<i64>,
    /// Whether the code keeps its parameters in the frame, as unoptimized
    /// code does with every variable.
    unoptimized: bool,
}

/// Whether `stmts`, the rest of a block, read `register` only as the base of
/// the addresses they store to before they write it again.
fn only_stored_through(stmts: &[Stmt], register: u16) -> bool {
    for stmt in stmts {
        let elsewhere = match stmt {
            Stmt::Store { addr, value, .. } => {
                let mut read = FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(value, &mut read);
                read.contains(&register)
                    || frame_slot(&unmasked(addr), 0, register).is_none()
                        && vlk_ir::ir::visit::statement_reads(stmt).contains(&register)
            }
            Stmt::Call { .. } => true,
            stmt => vlk_ir::ir::visit::statement_reads(stmt).contains(&register),
        };
        if elsewhere {
            return false;
        }
        if vlk_ir::ir::visit::statement_writes(stmt).contains(&register) {
            return true;
        }
    }
    false
}

impl Own {
    pub(super) fn of(ir: &FunctionIr, before: &Before) -> Self {
        let mut own = Self {
            sp: vlk_arch::arch::stack_pointer(ir.isa),
            loaded: Vec::new(),
            addressed: None,
            unoptimized: false,
        };
        let stmts = ir.blocks.iter().flat_map(|block| {
            let stmts = &block.stmts;
            (stmts.iter().enumerate()).map(|(position, stmt)| (stmt, &stmts[position + 1..]))
        });
        for (stmt, after) in stmts {
            match stmt {
                Stmt::Store { addr, value, .. } => {
                    if frame_slot(addr, 0, own.sp).is_none() {
                        own.collect(addr);
                    }
                    own.collect(value);
                }
                Stmt::Assign { dest, .. } if dest.index == own.sp => {}
                // An address only stores go through is no variable's.
                Stmt::Assign { dest, value, .. }
                    if frame_slot(&unmasked(value), 0, own.sp).is_some()
                        && only_stored_through(after, dest.index) => {}
                // Another call's own arguments leave the places they take
                // to the next one.
                Stmt::Call { args, through, .. } => {
                    for expr in args.iter().flatten().chain(through) {
                        if !matches!(expr, Expr::Load { .. }) {
                            own.collect(expr);
                        }
                    }
                }
                stmt => {
                    for expr in stmt.operands() {
                        own.collect(expr);
                    }
                }
            }
        }
        // While the stack pointer still moves, the offsets count from where
        // the entry leaves it for the calls.
        let moves = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, own.sp));
        let from = if moves { before.depth } else { 0 };
        own.loaded.extend(
            before
                .loaded
                .iter()
                .map(|(start, end)| (start - from, end - from)),
        );
        let entry = ir.blocks.first().into_iter().flat_map(|block| &block.stmts);
        own.unoptimized = entry
            .take_while(|stmt| !matches!(stmt, Stmt::Call { .. }))
            .any(|stmt| match stmt {
                Stmt::Store {
                    addr,
                    value: Expr::Reg { index, .. },
                    width,
                    ..
                } => {
                    ir.convention.arguments().contains(index)
                        && frame_slot(addr, 0, own.sp).is_some_and(|at| own.loads(at, *width))
                }
                _ => false,
            });
        own
    }

    fn loads(&self, at: i64, width: u8) -> bool {
        self.loaded
            .iter()
            .any(|(start, end)| *start < at + i64::from(width) && *end > at)
    }

    fn collect(&mut self, expr: &Expr) {
        if let Expr::Load { addr, width, .. } = expr
            && let Some(at) = frame_slot(addr, 0, self.sp)
        {
            self.loaded.push((at, at + i64::from(*width)));
            return;
        }
        if let Some(at) = frame_slot(expr, 0, self.sp) {
            self.addressed = Some(self.addressed.map_or(at, |lowest| lowest.min(at)));
            return;
        }
        for child in vlk_ir::ir::visit::children(expr) {
            self.collect(child);
        }
    }

    fn holds(&self, at: i64, width: u8) -> bool {
        self.addressed.is_some_and(|lowest| lowest <= at) || self.loads(at, width)
    }

    /// Adds what `stmt` stores to `stored`. A register the function saves is
    /// no argument: it holds none on entry, and nothing has written it. A
    /// store after an argument register was `set` belongs to that call too.
    pub(super) fn step(
        &self,
        stored: &mut Stored,
        stmt: &Stmt,
        (convention, entry): (Convention, bool),
        touched: &FxHashSet<u16>,
        set: bool,
        copies: &mut FxHashMap<u16, i64>,
    ) {
        let place = |addr: &Expr, copies: &FxHashMap<u16, i64>| {
            frame_slot(addr, 0, self.sp).or_else(|| {
                copies
                    .iter()
                    .find_map(|(register, base)| frame_slot(addr, *base, *register))
            })
        };
        match stmt {
            Stmt::Store {
                addr, value, width, ..
            } => {
                let Some(at) = place(&unmasked(addr), copies) else {
                    return;
                };
                let end = at + i64::from(*width);
                stored
                    .retain(|start, value| *start >= end || *start + i64::from(value.width) <= at);
                let saved = matches!(value, Expr::Reg { index, .. }
                    if entry
                        && !touched.contains(index)
                        && !convention.arguments().contains(index)
                        && !convention.float_arguments().contains(index));
                if !saved && !self.holds(at, *width) {
                    stored.insert(
                        at,
                        Value {
                            width: *width,
                            certain: set || !self.unoptimized,
                        },
                    );
                }
            }
            // The offsets count from the stack pointer as it stands.
            Stmt::Assign { dest, value, .. } if dest.index == self.sp => {
                copies.clear();
                match frame_slot(value, 0, self.sp) {
                    Some(moved) => {
                        *stored = stored
                            .drain()
                            .map(|(at, value)| (at - moved, value))
                            .collect();
                    }
                    None => stored.clear(),
                }
            }
            Stmt::Assign { dest, value, .. } => match place(&unmasked(value), copies) {
                Some(at) => {
                    copies.insert(dest.index, at);
                }
                None => {
                    copies.remove(&dest.index);
                }
            },
            stmt => {
                for register in vlk_ir::ir::visit::statement_writes(stmt) {
                    copies.remove(&register);
                }
            }
        }
    }
}

/// The positions in `stmts`, the entry block when `entry` is set, where a
/// register holds a value computed since the last call, or since the
/// parameters were stored, that a statement up to the next call reads.
/// Unoptimized code keeps no value in a register from one statement of the
/// source to the next, so what is stored there belongs to the call.
fn within_calls(stmts: &[Stmt], convention: Convention, entry: bool) -> Vec<bool> {
    let mut read_later = vec![FxHashSet::default(); stmts.len()];
    let mut later: FxHashSet<u16> = FxHashSet::default();
    for (position, stmt) in stmts.iter().enumerate().rev() {
        if matches!(stmt, Stmt::Call { .. }) {
            later.clear();
        }
        read_later[position].clone_from(&later);
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            later.remove(&register);
        }
        if !matches!(stmt, Stmt::Call { .. }) {
            later.extend(vlk_ir::ir::visit::statement_reads(stmt));
        }
    }
    let mut computed: FxHashSet<u16> = FxHashSet::default();
    let mut written: FxHashSet<u16> = FxHashSet::default();
    stmts
        .iter()
        .zip(read_later)
        .map(|(stmt, later)| {
            let parameter = matches!(stmt, Stmt::Store { value: Expr::Reg { index, .. }, .. }
                if entry
                    && convention.arguments().contains(index)
                    && !written.contains(index));
            if parameter || matches!(stmt, Stmt::Call { .. }) {
                computed.clear();
            }
            let within = computed.iter().any(|register| later.contains(register));
            for register in vlk_ir::ir::visit::statement_writes(stmt) {
                written.insert(register);
                if matches!(stmt, Stmt::Assign { .. }) {
                    computed.insert(register);
                }
            }
            within
        })
        .collect()
}

/// The words of the stack that `call` passes past its registers: those from
/// the first on that the caller has `stored`. None where the last of them
/// may be a variable of the caller.
pub(super) fn arguments(
    isa: vlk_base::target::Isa,
    big_endian: bool,
    stored: &Stored,
    call: &Stmt,
) -> Option<Vec<Expr>> {
    let Stmt::Call {
        kind,
        convention,
        stack_depth,
        ..
    } = call
    else {
        return None;
    };
    let sp = vlk_arch::arch::stack_pointer(isa);
    let word = vlk_arch::arch::pointer_bytes(isa);
    let first = convention
        .stack_arguments()
        .and_then(|first| kind.stack_offset(isa, *convention, first))
        .and_then(|first| first.checked_sub_unsigned(*stack_depth));
    let Some(first) = first else {
        return Some(Vec::new());
    };
    // A value narrower than its place leaves the rest of it undefined.
    let whole = |at: &i64| {
        stored.get(at).copied().filter(|Value { width, .. }| {
            *width == word
                || !big_endian
                    && *width < word
                    && !stored
                        .keys()
                        .any(|other| *other > *at && *other < *at + i64::from(word))
        })
    };
    let passed: Vec<(i64, Value)> = (0..)
        .map(|position: i64| first + position * i64::from(word))
        .map_while(|at| Some((at, whole(&at)?)))
        .collect();
    if passed.last().is_some_and(|(_, value)| !value.certain) {
        return None;
    }
    let words = passed.into_iter().map(|(at, value)| Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(sp, 64),
            Expr::Const(at as u64),
        )),
        width: value.width,
        signed: false,
    });
    Some(words.collect())
}

#[cfg(test)]
mod tests;
