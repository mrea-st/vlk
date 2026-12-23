//! The arguments past the registers that the caller stores for a call whose
//! callee does not tell how many it takes.

use std::collections::BTreeMap;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::Convention;

use crate::analysis::Program;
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

/// The arguments known of a call that may pass more on the stack.
pub(super) struct Shown {
    /// Whether they name the floating-point registers the call reads.
    pub(super) floats_named: bool,
    pub(super) registers: Vec<Expr>,
    /// How many words of the stack it passes at least.
    pub(super) words: usize,
    /// Whether what it passes on the stack are doubles: the registers for
    /// them are full, and those for integers are not.
    pub(super) doubles_follow: bool,
}

/// Whether `args` name every one of `registers`.
fn full(args: &[Expr], registers: &[u16]) -> bool {
    registers.iter().all(|register| {
        args.iter()
            .any(|arg| matches!(arg, Expr::Reg { index, .. } if index == register))
    })
}

/// Whether the function at `callee` is one of the program that takes
/// further arguments.
fn variadic(program: &Program, callee: u64) -> bool {
    let imported = match program.image().functions.get(&callee) {
        Some(function) => function
            .sources
            .contains(&vlk_loader::loader::NameSource::Plt),
        None => true,
    };
    !imported && crate::analysis::summary::summary(program, callee).further_from != 0
}

/// Takes the arguments from each call that may pass more on the stack, and
/// gives them by the call's address: one of an import nothing declares or of
/// a variadic function of the program, once the registers for a kind of
/// argument are full. The stores of the others must stay until they are
/// looked for.
pub(super) fn take_shown(ir: &mut FunctionIr, program: &Program) -> FxHashMap<u64, Shown> {
    let image = program.image();
    let mut taken = FxHashMap::default();
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        let Some(callee) = crate::lift::called(image, stmt) else {
            continue;
        };
        let Stmt {
            at: Some(at),
            kind:
                StmtKind::Call(Call {
                    convention,
                    args: called @ Some(_),
                    floats_named,
                    ..
                }),
        } = stmt
        else {
            continue;
        };
        let args = called.as_deref().unwrap_or_default();
        let further = variadic(program, callee);
        let (registers, floats) = (convention.arguments(), convention.float_arguments());
        let integers = full(args, registers);
        let doubles = convention.counts_floats_apart() && full(args, floats);
        // Apple passes every further argument on the stack.
        let apple = *convention == Convention::AppleArm64;
        let more = if further {
            integers || doubles || apple
        } else {
            integers
                && !registers.is_empty()
                && crate::analysis::import_arguments::undeclared(image, callee)
        };
        if !more {
            continue;
        }
        let (words, registers): (Vec<Expr>, Vec<Expr>) = called
            .take()
            .into_iter()
            .flatten()
            .partition(|arg| matches!(arg, Expr::Load { .. }));
        let word = vlk_arch::arch::pointer_bytes(image.isa);
        let shown = Shown {
            // Without its arguments, the call may read all of them.
            floats_named: std::mem::take(floats_named),
            registers,
            words: words
                .iter()
                .map(|arg| match arg {
                    Expr::Load { width, .. } => usize::from(width.div_ceil(word)),
                    _ => 1,
                })
                .sum(),
            doubles_follow: further && doubles && !integers && !apple,
        };
        taken.insert(*at, shown);
    }
    taken
}

/// The positions of the doubles each call of a variadic function of the
/// program passes in registers, by the call's address.
pub(super) fn doubles(ir: &FunctionIr, program: &Program) -> BTreeMap<u64, Vec<usize>> {
    let mut found = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let Stmt {
            at: Some(at),
            kind:
                StmtKind::Call(Call {
                    convention,
                    args: Some(args),
                    floats_named: true,
                    ..
                }),
        } = stmt
        else {
            continue;
        };
        if !convention.counts_floats_apart()
            || !crate::lift::called(program.image(), stmt)
                .is_some_and(|callee| variadic(program, callee))
        {
            continue;
        }
        let floats = convention.float_arguments();
        let positions: Vec<usize> = (args.iter().enumerate())
            .filter(|(_, arg)| matches!(arg, Expr::Reg { index, .. } if floats.contains(index)))
            .map(|(position, _)| position)
            .collect();
        if !positions.is_empty() {
            found.insert(*at, positions);
        }
    }
    found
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
                    .filter(|(stmt, within)| {
                        *within && matches!(&stmt.kind, StmtKind::Store { .. })
                    })
                    .filter_map(|(stmt, _)| stmt.origin()),
            );
            for stmt in &block.stmts {
                if !matches!(&stmt.kind, StmtKind::Call(_)) {
                    for expr in stmt.operands() {
                        before.collect(expr, frame, sp, &bases);
                    }
                }
                // The frame pointer, which the entry block sets and the end
                // of the function restores.
                if position == 0
                    && let StmtKind::Assign { dest, value, .. } = &stmt.kind
                    && dest.index != sp
                {
                    match frame.and_then(|frame| frame_slot(&unmasked(value), frame, sp)) {
                        Some(base) => bases.insert(dest.index, base),
                        None => bases.remove(&dest.index),
                    };
                }
                if let StmtKind::Assign { dest, value, .. } = &stmt.kind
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
            Stmt {
                kind: StmtKind::Store { addr, value, .. },
                ..
            } => {
                let mut read = FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(value, &mut read);
                read.contains(&register)
                    || frame_slot(&unmasked(addr), 0, register).is_none()
                        && vlk_ir::ir::visit::statement_reads(stmt).contains(&register)
            }
            // A register the call may overwrite says nothing after it, and
            // the callee gets it only as an argument or as its own address.
            Stmt {
                kind:
                    StmtKind::Call(Call {
                        convention,
                        through,
                        ..
                    }),
                ..
            } => {
                let mut read = FxHashSet::default();
                if let Some(through) = through {
                    vlk_ir::ir::visit::collect_reads(through, &mut read);
                }
                return convention.clobbers_register(None, register)
                    && !convention.arguments().contains(&register)
                    && !read.contains(&register);
            }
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
                Stmt {
                    kind: StmtKind::Store { addr, value, .. },
                    ..
                } => {
                    if frame_slot(addr, 0, own.sp).is_none() {
                        own.collect(addr);
                    }
                    own.collect(value);
                }
                Stmt {
                    kind: StmtKind::Assign { dest, .. },
                    ..
                } if dest.index == own.sp => {}
                // An address only stores go through is no variable's.
                Stmt {
                    kind: StmtKind::Assign { dest, value, .. },
                    ..
                } if frame_slot(&unmasked(value), 0, own.sp).is_some()
                    && only_stored_through(after, dest.index) => {}
                // Another call's own arguments leave the places they take
                // to the next one.
                Stmt {
                    kind: StmtKind::Call(Call { args, through, .. }),
                    ..
                } => {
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
            .take_while(|stmt| !matches!(&stmt.kind, StmtKind::Call(_)))
            .any(|stmt| match &stmt.kind {
                StmtKind::Store {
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
            Stmt {
                kind: StmtKind::Store {
                    addr, value, width, ..
                },
                ..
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
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } if dest.index == self.sp => {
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
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } => match place(&unmasked(value), copies) {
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
        if matches!(&stmt.kind, StmtKind::Call(_)) {
            later.clear();
        }
        read_later[position].clone_from(&later);
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            later.remove(&register);
        }
        if !matches!(&stmt.kind, StmtKind::Call(_)) {
            later.extend(vlk_ir::ir::visit::statement_reads(stmt));
        }
    }
    let mut computed: FxHashSet<u16> = FxHashSet::default();
    let mut written: FxHashSet<u16> = FxHashSet::default();
    stmts
        .iter()
        .zip(read_later)
        .map(|(stmt, later)| {
            let parameter = matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, .. }, .. }
                if entry
                    && convention.arguments().contains(index)
                    && !written.contains(index));
            if parameter || matches!(&stmt.kind, StmtKind::Call(_)) {
                computed.clear();
            }
            let within = computed.iter().any(|register| later.contains(register));
            for register in vlk_ir::ir::visit::statement_writes(stmt) {
                written.insert(register);
                if matches!(&stmt.kind, StmtKind::Assign { .. }) {
                    computed.insert(register);
                }
            }
            within
        })
        .collect()
}

/// The arguments `call` passes on the stack past its registers: those from
/// the first on that the caller has `stored`, the words of `shown` whether
/// it was seen to or not, and whether all of them are known to be arguments:
/// the last may be a variable of the caller. A value of two words is one
/// argument, which most conventions align; all of them are where only
/// doubles follow.
pub(super) fn arguments(
    isa: vlk_base::target::Isa,
    big_endian: bool,
    stored: &Stored,
    call: &Stmt,
    shown: Option<&Shown>,
) -> (Vec<Expr>, bool) {
    let (least, doubles) = shown.map_or((0, false), |shown| (shown.words, shown.doubles_follow));
    let StmtKind::Call(Call {
        kind,
        convention,
        stack_depth,
        ..
    }) = &call.kind
    else {
        return (Vec::new(), true);
    };
    let word = vlk_arch::arch::pointer_bytes(isa);
    let first = convention
        .stack_arguments()
        .and_then(|first| kind.stack_offset(isa, *convention, first))
        .and_then(|first| first.checked_sub_unsigned(*stack_depth));
    let Some(first) = first else {
        return (Vec::new(), true);
    };
    // A value narrower than its place leaves the rest of it undefined.
    let whole = |at: i64| {
        stored.get(&at).copied().filter(|Value { width, .. }| {
            *width == word
                || word == 4 && *width == 8
                || !big_endian
                    && *width < word
                    && !stored
                        .keys()
                        .any(|other| *other > at && *other < at + i64::from(word))
        })
    };
    let aligned = |at: i64| {
        !matches!(isa, vlk_base::target::Isa::I386)
            && at.wrapping_add_unsigned(*stack_depth) % 8 == 0
    };
    let step = i64::from(word);
    let known = first + step * least as i64;
    let mut passed: Vec<(i64, u8)> = Vec::new();
    let mut certain = true;
    let mut at = first;
    loop {
        let next = at + step;
        let halves =
            |at: i64| word == 4 && aligned(at) && whole(at).is_some() && whole(at + step).is_some();
        let padded =
            word == 4 && aligned(next) && whole(next).is_some_and(|value| value.width == 8);
        if doubles && halves(at) && whole(at).is_some_and(|value| value.width == word) {
            passed.push((at, 8));
            certain = whole(next).is_some_and(|value| value.certain);
            at += 8;
        } else if let Some(value) = whole(at) {
            passed.push((at, value.width));
            certain = value.certain;
            at += i64::from(value.width.max(word));
        } else if padded {
            at = next;
        } else if at < known || halves(next) {
            // The place an aligned value in two words leaves is one of the
            // words too.
            passed.push((at, word));
            certain = true;
            at = next;
        } else {
            break;
        }
    }
    let sp = vlk_arch::arch::stack_pointer(isa);
    let values = passed.into_iter().map(|(at, width)| Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(sp, 64),
            Expr::Const(at as u64),
        )),
        width,
        signed: false,
    });
    (values.collect(), certain)
}

#[cfg(test)]
mod tests;
