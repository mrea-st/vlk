//! The arguments past the registers that the caller stores for a call whose
//! callee does not tell how many it takes, decided on the code as it was lifted.

use std::collections::BTreeMap;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::cfg::{Cfg, Place};
use vlk_ir::ir::frame::{Address, Base, Frame, Rules, State, Value};
use vlk_ir::ir::{Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::Convention;

use crate::analysis::{Program, variadic};

/// A value stored since the last call.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Word {
    width: u8,
    /// Whether it can only be there for a call. Unoptimized code also stores
    /// variables it never reads.
    certain: bool,
}

/// The values stored since the last call, by where they are.
type Stored = FxHashMap<Address, Word>;

/// The arguments known of a call that may pass more on the stack.
struct Shown {
    registers: Vec<Expr>,
    /// How many words of the stack it passes at least.
    words: usize,
    /// Whether what it passes on the stack are doubles: the registers for
    /// them are full, and those for integers are not.
    doubles_follow: bool,
}

/// The arguments a call passes on the stack past its registers.
#[derive(Clone)]
pub(super) struct Passed {
    /// Each by its offset from the first and its width.
    places: Vec<(i64, u8)>,
    /// Whether all of them are known to be arguments: the last may be a
    /// variable of the caller.
    pub(super) certain: bool,
}

/// How far the first argument of `call` on the stack is from the stack pointer.
fn first(isa: vlk_base::target::Isa, call: &Call) -> Option<i64> {
    let first = call.convention.stack_arguments()?;
    call.kind
        .stack_offset(isa, call.convention, first)?
        .checked_sub_unsigned(call.stack_depth)
}

impl Passed {
    pub(super) fn loads(&self, isa: vlk_base::target::Isa, call: &Call) -> Vec<Expr> {
        let Some(first) = first(isa, call) else {
            return Vec::new();
        };
        let sp = Expr::reg(vlk_arch::arch::stack_pointer(isa), 64);
        let load = |(at, width): &(i64, u8)| Expr::Load {
            addr: Box::new(Expr::bin(
                vlk_ir::ir::BinOp::Add,
                sp.clone(),
                Expr::Const((first + at) as u64),
            )),
            width: *width,
            signed: false,
        };
        self.places.iter().map(load).collect()
    }
}

/// Whether `args` name every one of `registers`.
fn full(args: &[Expr], registers: &[u16]) -> bool {
    let mut named = FxHashSet::default();
    for arg in args {
        super::collect_used(arg, &mut named);
    }
    registers.iter().all(|register| named.contains(register))
}

/// What is known of the arguments of `call`, where it may pass more on the
/// stack: one of an import nothing declares or of a variadic function of the
/// program, once the registers for a kind of argument are full.
fn shown(program: &Program, stmt: &Stmt) -> Option<Shown> {
    let image = program.image();
    let callee = crate::lift::called(image, stmt)?;
    let StmtKind::Call(Call {
        convention,
        args: Some(args),
        ..
    }) = &stmt.kind
    else {
        return None;
    };
    let further = variadic::of_program(program, callee);
    let (registers, floats) = (convention.arguments(), convention.float_arguments());
    let integers = full(args, registers);
    let doubles = convention.counts_floats_apart() && full(args, floats);
    let stacked = convention
        .variadic()
        .is_some_and(|variadic| variadic.saves.is_none());
    let more = if further {
        integers || doubles || stacked
    } else {
        integers
            && !registers.is_empty()
            && crate::analysis::import_arguments::undeclared(image, callee)
    };
    if !more {
        return None;
    }
    let word = vlk_arch::arch::pointer_bytes(image.isa);
    let (words, registers): (Vec<Expr>, Vec<Expr>) = args
        .iter()
        .cloned()
        .partition(|arg| matches!(arg, Expr::Load { .. }));
    let words = words.iter().map(|arg| match arg {
        Expr::Load { width, .. } => usize::from(width.div_ceil(word)),
        _ => 1,
    });
    Some(Shown {
        registers,
        words: words.sum(),
        doubles_follow: further && doubles && !integers && !stacked,
    })
}

/// The positions of the doubles `call` passes in registers to a variadic
/// function of the program.
fn doubles_in_registers(program: &Program, stmt: &Stmt) -> Vec<usize> {
    let StmtKind::Call(Call {
        convention,
        args: Some(args),
        floats_named: true,
        ..
    }) = &stmt.kind
    else {
        return Vec::new();
    };
    if !convention.counts_floats_apart()
        || !crate::lift::called(program.image(), stmt)
            .is_some_and(|callee| variadic::of_program(program, callee))
    {
        return Vec::new();
    }
    let floats = convention.float_arguments();
    args.iter()
        .enumerate()
        .filter(|(_, arg)| matches!(arg, Expr::Reg { index, .. } if floats.contains(index)))
        .map(|(position, _)| position)
        .collect()
}

/// What says that a stored value is the function's own rather than an
/// argument: it loads it again, or has an address at or below it that may
/// reach it.
#[derive(Default)]
struct Own {
    loaded: Vec<(Address, u8)>,
    addressed: Vec<Address>,
    /// The addresses registers held on some of the ways into a block, where
    /// what they hold in it is not known, and the registers so read.
    lost: Vec<(u16, Address)>,
    read_lost: FxHashSet<u16>,
    /// Whether the code keeps its parameters in the frame, as unoptimized
    /// code does with every variable.
    unoptimized: bool,
}

impl Own {
    fn of(ir: &FunctionIr, frame: &Frame, cfg: &Cfg, program: Option<&Program>) -> Self {
        let mut own = Self::default();
        let assigned: FxHashSet<u16> = ir
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Assign { dest, .. } => Some(dest.index),
                _ => None,
            })
            .collect();
        let mut homes = Vec::new();
        for (index, block) in ir.blocks.iter().enumerate() {
            let Some(mut state) = frame.entry(index).cloned() else {
                continue;
            };
            for (position, stmt) in block.stmts.iter().enumerate() {
                own.collect(&state, stmt, program);
                if index == 0
                    && let StmtKind::Store {
                        addr,
                        value: Expr::Reg { index, .. },
                        width,
                        ..
                    } = &stmt.kind
                    && ir.convention.arguments().contains(index)
                    && as_entered(&state, *index)
                    && let Some(place) = state.value(addr).in_frame()
                {
                    homes.push((place, *width));
                }
                state.step(
                    Place {
                        block: index,
                        position,
                    },
                    stmt,
                );
            }
            for next in cfg.successors[index]
                .iter()
                .filter_map(|next| frame.entry(*next))
            {
                own.lost.extend(assigned.iter().filter_map(|register| {
                    let left = state.register(*register).in_frame()?;
                    (next.register(*register) == Value::MayPoint).then_some((*register, left))
                }));
            }
        }
        let lost = own
            .lost
            .iter()
            .filter(|(register, _)| own.read_lost.contains(register));
        own.addressed.extend(lost.map(|(_, address)| *address));
        own.unoptimized = homes.iter().any(|(place, width)| own.loads(*place, *width));
        own
    }

    /// Whether the function loads some of the `width` bytes at `place`.
    fn loads(&self, place: Address, width: u8) -> bool {
        self.loaded
            .iter()
            .any(|(start, bytes)| start.base == place.base && !start.apart(*bytes, place, width))
    }

    fn holds(&self, place: Address, width: u8) -> bool {
        self.addressed
            .iter()
            .any(|lowest| lowest.base == place.base && lowest.offset <= place.offset)
            || self.loads(place, width)
    }

    fn collect(&mut self, state: &State, stmt: &Stmt, program: Option<&Program>) {
        match &stmt.kind {
            StmtKind::Assign { value, .. } => {
                self.read(state, value, state.value(value).in_frame().is_none());
            }
            StmtKind::Store { addr, value, .. } => {
                self.read(state, addr, state.value(addr).in_frame().is_none());
                self.read(state, value, true);
            }
            StmtKind::Call(Call {
                args,
                through,
                target,
                convention,
                ..
            }) => {
                // The words a call passes on the stack are its own.
                let args = args.iter().flatten();
                for expr in args
                    .filter(|arg| !matches!(arg, Expr::Load { .. }))
                    .chain(through)
                {
                    self.read(state, expr, true);
                }
                // Whatever the register for the address of a result holds, a
                // callee known to return none in memory does not read it.
                let unread = target
                    .zip(program)
                    .filter(|(target, program)| {
                        variadic::defined(program, *target)
                            && !crate::analysis::summary::summary(program, *target).indirect_result
                    })
                    .and_then(|_| convention.indirect_result());
                let read = stmt.unnamed_call_reads().into_iter();
                let read = read.filter(|register| Some(*register) != unread);
                self.addressed
                    .extend(read.filter_map(|register| state.register(register).in_frame()));
            }
            _ => {
                for expr in stmt.operands() {
                    self.read(state, expr, false);
                }
            }
        }
    }

    /// Notes what `expr` loads from the frame, and where it `keeps` an address
    /// in it that then is no longer followed.
    fn read(&mut self, state: &State, expr: &Expr, keeps: bool) {
        if let Expr::Load { addr, width, .. } = expr {
            match state.value(addr).in_frame() {
                Some(place) => self.loaded.push((place, *width)),
                None => self.read(state, addr, true),
            }
            return;
        }
        if let Expr::Reg { index, .. } = expr
            && state.register(*index) == Value::MayPoint
        {
            self.read_lost.insert(*index);
        }
        if keeps && let Some(place) = state.value(expr).in_frame() {
            self.addressed.push(place);
            return;
        }
        for child in vlk_ir::ir::visit::children(expr) {
            self.read(state, child, keeps);
        }
    }
}

/// Whether `register` holds what it did as the function was entered.
fn as_entered(state: &State, register: u16) -> bool {
    state.register(register)
        == Value::At(Address {
            base: Base::Entry(register),
            offset: 0,
        })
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

/// What is known at a point of the function of the call that comes next.
#[derive(Clone, Default)]
struct Setup {
    stored: Stored,
    /// The argument registers written for it.
    set: FxHashSet<u16>,
}

impl Setup {
    /// What every way into a block that leaves one of `ways` agrees on.
    fn joined(mut ways: impl Iterator<Item = Self>) -> Self {
        let Some(mut joined) = ways.next() else {
            return Self::default();
        };
        for way in ways {
            joined
                .stored
                .retain(|place, word| way.stored.get(place) == Some(word));
            joined.set.retain(|register| way.set.contains(register));
        }
        joined
    }

    /// Adds what `stmt` stores or sets. A register the function saves is no
    /// argument, and neither is the pointer to the table of addresses, which
    /// MIPS code saves too. A store after an argument register was set
    /// belongs to that call too.
    fn step(
        &mut self,
        own: &Own,
        state: &State,
        stmt: &Stmt,
        convention: Convention,
        table: Option<u64>,
        within: bool,
    ) {
        if let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
            && let Some(place) = state.value(addr).in_frame()
        {
            self.stored
                .retain(|other, word| other.apart(word.width, place, *width));
            let saved = match value {
                Expr::Reg { index, .. } => {
                    as_entered(state, *index)
                        && !convention.arguments().contains(index)
                        && !convention.float_arguments().contains(index)
                }
                value => table.is_some() && state.value(value).number() == table,
            };
            if !saved && !own.holds(place, *width) {
                self.stored.insert(
                    place,
                    Word {
                        width: *width,
                        certain: within || !self.set.is_empty() || !own.unoptimized,
                    },
                );
            }
        }
        let mut reads = FxHashSet::default();
        for operand in stmt.operands() {
            super::collect_used(operand, &mut reads);
        }
        self.set.retain(|register| !reads.contains(register));
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            if convention.arguments().contains(&register) {
                self.set.insert(register);
            }
        });
    }
}

/// What the code as it was lifted passes on the stack to each call that does
/// not tell, by the call's address. A call that shows its other arguments gets
/// these too, where nothing speaks against them.
pub(super) fn decide(ir: &mut FunctionIr, program: Option<&Program>) -> FxHashMap<u64, Passed> {
    let mut found = FxHashMap::default();
    let mut shown_calls = Vec::new();
    let mut open = false;
    for (block, body) in ir.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            let (StmtKind::Call(call), Some(at)) = (&stmt.kind, stmt.at) else {
                continue;
            };
            open |= call.args.is_none();
            let Some(program) = program else {
                continue;
            };
            let doubles = doubles_in_registers(program, stmt);
            let shown = shown(program, stmt);
            if !doubles.is_empty() {
                ir.double_arguments.insert(at, doubles);
            }
            if let Some(shown) = shown {
                shown_calls.push(((block, position), at, shown));
            }
        }
    }
    if !open && shown_calls.is_empty() {
        return found;
    }
    let known: BTreeMap<(usize, usize), &Shown> = shown_calls
        .iter()
        .map(|(place, _, shown)| (*place, shown))
        .collect();
    let cfg = Cfg::of(ir);
    let frame = Frame::new(&ir.blocks, &cfg, Rules::of(ir));
    let own = Own::of(ir, &frame, &cfg, program);
    let table = program
        .map(Program::image)
        .filter(|image| image.isa.mips())
        .and_then(|image| image.global_pointer);
    let mut left: Vec<Setup> = Vec::with_capacity(ir.blocks.len());
    for (index, block) in ir.blocks.iter().enumerate() {
        let entering = &cfg.predecessors[index];
        let mut setup = if entering.iter().all(|before| *before < index) {
            Setup::joined(entering.iter().map(|before| left[*before].clone()))
        } else {
            Setup::default()
        };
        if let Some(mut state) = frame.entry(index).cloned() {
            let within = within_calls(&block.stmts, ir.convention, index == 0);
            for (position, stmt) in block.stmts.iter().enumerate() {
                if let StmtKind::Call(call) = &stmt.kind {
                    if let Some(at) = stmt.at {
                        let shown = known.get(&(index, position)).copied();
                        let passed = passed(ir, &setup.stored, &state, call, shown);
                        found.insert(at, passed);
                    }
                    setup = Setup::default();
                } else {
                    setup.step(&own, &state, stmt, ir.convention, table, within[position]);
                }
                state.step(
                    Place {
                        block: index,
                        position,
                    },
                    stmt,
                );
            }
        }
        left.push(setup);
    }
    for ((block, position), at, shown) in shown_calls {
        let StmtKind::Call(call) = &mut ir.blocks[block].stmts[position].kind else {
            continue;
        };
        let Some(passed) = found.remove(&at) else {
            continue;
        };
        // A word too many is never read where the caller removes the
        // arguments, and one too few gives a wrong value. Where the callee
        // removes them, it would move the stack too far.
        if !passed.certain && call.convention.callee_removes_arguments() {
            call.args = None;
            call.floats_named = false;
            continue;
        }
        let stacked = passed.loads(ir.isa, call);
        if shown.doubles_follow {
            let first = shown.registers.len();
            ir.double_arguments
                .entry(at)
                .or_default()
                .extend(first..first + stacked.len());
        }
        call.args = Some(shown.registers.into_iter().chain(stacked).collect());
        if !passed.certain {
            ir.undecided_calls.insert(at, Vec::new());
        }
    }
    found
}

/// The arguments `call` passes on the stack past its registers: those from
/// the first on that the caller has `stored`, and the words of `shown` whether
/// it was seen to or not. A value of two words is one argument, which most
/// conventions align, so a word left out before one is none; all of them are
/// where only doubles follow.
fn passed(
    ir: &FunctionIr,
    stored: &Stored,
    state: &State,
    call: &Call,
    shown: Option<&Shown>,
) -> Passed {
    let isa = ir.isa;
    let none = Passed {
        places: Vec::new(),
        certain: true,
    };
    let (least, doubles) = shown.map_or((0, false), |shown| (shown.words, shown.doubles_follow));
    let sp = state
        .register(vlk_arch::arch::stack_pointer(isa))
        .in_frame();
    let (Some(first), Some(sp)) = (first(isa, call), sp) else {
        return none;
    };
    let word = vlk_arch::arch::pointer_bytes(isa);
    let step = i64::from(word);
    let place = |at: i64| Address {
        base: sp.base,
        offset: sp.offset + first + at,
    };
    // A value narrower than its place leaves the rest of it undefined.
    let whole = |at: i64| {
        let start = place(at);
        stored.get(&start).copied().filter(|Word { width, .. }| {
            *width == word
                || word == 4 && *width == 8
                || !ir.big_endian
                    && *width < word
                    && !stored.keys().any(|other| {
                        other.base == start.base
                            && other.offset > start.offset
                            && other.offset < start.offset + step
                    })
        })
    };
    let pairs_aligned = call
        .convention
        .variadic()
        .is_none_or(|variadic| variadic.stack.pairs_aligned);
    let aligned =
        |at: i64| pairs_aligned && (first + at).wrapping_add_unsigned(call.stack_depth) % 8 == 0;
    let halves = |at: i64| {
        let half = |at| whole(at).filter(|value| value.width == word);
        (word == 4 && aligned(at))
            .then(|| Some(half(at)?.certain && half(at + step)?.certain))
            .flatten()
    };
    let known = step * least as i64;
    let mut found = none;
    let mut pair = doubles;
    let mut at = 0;
    loop {
        let next = at + step;
        if let Some(certain) = halves(at).filter(|_| pair) {
            found.places.push((at, 8));
            found.certain = certain;
            at += 8;
        } else if let Some(value) = whole(at) {
            found.places.push((at, value.width));
            found.certain = value.certain;
            at += i64::from(value.width.max(word));
        } else if word == 4
            && aligned(next)
            && (whole(next).is_some_and(|value| value.width == 8) || halves(next).is_some())
        {
            pair = true;
            at = next;
            continue;
        } else if at < known {
            found.places.push((at, word));
            found.certain = true;
            at = next;
        } else {
            return found;
        }
        pair = doubles;
    }
}

#[cfg(test)]
mod tests;
