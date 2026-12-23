//! Completes bare calls as blocks are built: convention, arguments and results come
//! from the target, and a call through a register holding a known address goes to it.

use rustc_hash::FxHashMap;

use vlk_arch::arch::x86::X87_RESULT;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Call, CallOutput, Expr, RegRef, Stmt, StmtKind, Table, Via};
use vlk_loader::loader::Image;
use vlk_types::types::abi::{LayoutKind, TypeLayout};
use vlk_types::types::{
    Abi, AbiLocation, CType, CallKind, Convention, Passing, Precision, RegisterClass, Registers,
    ValueAbi,
};

use super::Summaries;
use super::constants::{Facts, Rules, apply, value, word};

/// A call as an instruction gives it, which [`Calls::settle`] completes
/// once the blocks are known: the callee's convention where the target is
/// known, the platform's until then.
pub(super) fn bare(
    kind: CallKind,
    program: &vlk_program::program::Program,
    target: Option<u64>,
) -> Stmt {
    let image = program.image();
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target,
            ..Call::new(
                kind,
                target.map_or(Convention::of(image.isa, image.format, false), |target| {
                    crate::lift::convention_of(program, target)
                }),
            )
        }),
    }
}

/// A system call, whose arguments the convention names where `args` does not.
pub(super) fn syscall(convention: Convention, isa: Isa, args: Option<Vec<Expr>>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            args,
            // The kernel reads no floating-point register.
            floats_named: true,
            outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, None),
            ..Call::new(CallKind::Syscall, convention)
        }),
    }
}

/// The stack pointer's move past the arguments that the callee at `target`
/// removes itself.
fn cleanup(program: &vlk_program::program::Program, target: u64) -> Option<Stmt> {
    let image = program.image();
    crate::lift::callee_cleanup(program, target)
        .filter(|bytes| *bytes != 0)
        .map(|bytes| stack_moved(image.isa, bytes))
}

/// The stack pointer's move up by `bytes`.
pub(super) fn stack_moved(isa: Isa, bytes: u16) -> Stmt {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let moved = Expr::bin(
        BinOp::Add,
        Expr::reg(sp, 64),
        Expr::constant(u64::from(bytes)),
    );
    let value = if vlk_arch::arch::pointer_bytes(isa) == 4 {
        Expr::bin(BinOp::And, moved, Expr::constant(0xffff_ffff))
    } else {
        moved
    };
    Stmt::assign(
        vlk_ir::ir::RegRef {
            index: sp,
            width: 64,
        },
        value,
    )
}

pub(super) struct Calls {
    rules: Rules,
    start: u64,
    known: Facts,
    loaded: FxHashMap<u16, u64>,
}

fn slot_word(slot: u64, isa: Isa) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::Const(slot)),
        width: vlk_arch::arch::pointer_bytes(isa),
        signed: false,
    }
}

impl Calls {
    pub(super) fn new(rules: Rules, start: u64) -> Self {
        Self {
            rules,
            start,
            known: Facts::default(),
            loaded: FxHashMap::default(),
        }
    }

    pub(super) fn enter(&mut self, address: u64, known: Option<&Facts>) {
        self.known = match known {
            Some(known) => known.clone(),
            None if address == self.start => Facts::of(&self.rules.at_entry),
            None => Facts::default(),
        };
        self.loaded.clear();
    }

    /// Writes what is known into the statement at `index`.
    fn fold(&mut self, image: &Image, stmts: &mut [Stmt], index: usize) {
        // A register that keeps an address through the function, or holds
        // a copy of one in a register the function saves, is read as it.
        let fixed: Vec<(u16, Expr)> = self
            .rules
            .fixed
            .iter()
            .chain(self.rules.saved)
            .filter_map(|register| {
                self.known
                    .registers
                    .get(register)
                    .map(|value| (*register, Expr::Const(*value)))
            })
            .collect();
        let stmt = &mut stmts[index];
        vlk_ir::ir::visit::replace_reads(stmt, &fixed);
        match &mut stmt.kind {
            // A register that keeps an address is read as it, so its own
            // write can stay as the machine computes it where it reads an
            // argument register: that register is used there, and is no
            // argument of a later call.
            StmtKind::Assign {
                dest,
                value: assigned,
                ..
            } if self.rules.fixed.contains(&dest.index) && {
                let mut reads = rustc_hash::FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(assigned, &mut reads);
                crate::lift::language_convention(image, self.start)
                    .arguments()
                    .iter()
                    .any(|register| reads.contains(register))
            } => {}
            StmtKind::Assign {
                value: assigned, ..
            } => {
                if let Some(constant) = value(&self.known, assigned, image, &self.rules) {
                    *assigned = Expr::Const(constant);
                } else if let Expr::Load { addr, width, .. } = word(assigned)
                    && *width == vlk_arch::arch::pointer_bytes(image.isa)
                    && let Some(address) = value(&self.known, addr, image, &self.rules)
                {
                    if *width == 4
                        && let Some(entry) = image.fixed_table_entry(address)
                    {
                        *assigned = Expr::Const(entry);
                    } else if image.imports.contains_key(&address) {
                        let slot = slot_word(address, image.isa);
                        *assigned = if *width == 4 {
                            Expr::bin(BinOp::And, slot, Expr::Const(0xffff_ffff))
                        } else {
                            slot
                        };
                    }
                }
            }
            StmtKind::Call(Call {
                through: Some(through),
                ..
            })
            | StmtKind::BrIndirect {
                target: through, ..
            } => {
                if let Expr::Reg { index, .. } = through
                    && let Some(slot) = self.loaded.get(index)
                {
                    *through = slot_word(*slot, image.isa);
                }
            }
            _ => {}
        }
    }

    fn load(&mut self, image: &Image, stmt: &Stmt) {
        match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } => {
                let slot = match word(value) {
                    Expr::Load { addr, width, .. }
                        if *width == vlk_arch::arch::pointer_bytes(image.isa) =>
                    {
                        match addr.as_ref() {
                            Expr::Const(slot) if image.imports.contains_key(slot) => Some(*slot),
                            _ => None,
                        }
                    }
                    Expr::Reg { index, .. } => self.loaded.get(index).copied(),
                    _ => None,
                };
                match slot {
                    Some(slot) => self.loaded.insert(dest.index, slot),
                    None => self.loaded.remove(&dest.index),
                };
            }
            Stmt {
                kind: StmtKind::Call(_),
                ..
            } => self.loaded.clear(),
            stmt => {
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    self.loaded.remove(&register);
                });
            }
        }
    }

    /// Completes the call at `index`. Returns the index of the statement
    /// after what the call became, or nothing where the call ends the
    /// block: its function does not return.
    fn complete(
        &mut self,
        program: &vlk_program::program::Program,
        summaries: Summaries<'_>,
        stmts: &mut Vec<Stmt>,
        index: usize,
    ) -> Option<usize> {
        let image = program.image();
        let StmtKind::Call(Call {
            kind,
            target,
            through,
            ..
        }) = &stmts[index].kind
        else {
            return Some(index + 1);
        };
        let through_known = target.is_none();
        let target = target.or_else(|| {
            through
                .as_ref()
                .and_then(|expr| value(&self.known, expr, image, &self.rules))
        });
        if let (None, Some(through)) = (target, through) {
            // A call through a pointer takes the convention of this
            // function's language.
            if self.rules.folds {
                let mut made = super::call_through_as(
                    *kind,
                    image,
                    through.clone(),
                    crate::lift::language_convention(image, self.start),
                );
                made.set_origin(stmts[index].origin());
                stmts[index] = made;
            }
            apply(&mut self.known, &stmts[index], image, &self.rules);
            self.loaded.clear();
            let widened = widened_result(&stmts[index]);
            drop_note(stmts, index, &widened);
            let next = index + 1 + widened.len();
            stmts.splice(index + 1..=index, widened);
            return Some(next);
        }
        let kind = *kind;
        let mut call = placed_call(kind, program, summaries, target, self.start);
        if let (
            true,
            Some(_),
            false,
            Stmt {
                kind: StmtKind::Call(Call { via, .. }),
                ..
            },
        ) = (
            through_known,
            target,
            self.rules.calls_through_registers,
            &mut call,
        ) {
            *via = Some(Box::new(Via {
                table: Table::Register,
                slot: 0,
                candidates: Vec::new(),
            }));
        }
        apply(&mut self.known, &call, image, &self.rules);
        self.loaded.clear();
        let mut made = vec![call];
        let ends =
            kind == CallKind::Invoke && target.is_some_and(|target| summaries(target).noreturn);
        let tail_ends =
            kind == CallKind::Tail && target.is_some_and(|target| summaries(target).noreturn);
        if ends {
            made.push(Stmt::trap());
        } else if let (CallKind::Invoke, Some(target)) = (kind, target) {
            made.extend(cleanup(program, target));
            made.extend(super::stack_results(program, summaries, target));
        }
        if !ends {
            let widened = widened_result(&made[0]);
            drop_note(stmts, index, &widened);
            made.extend(widened);
        }
        for stmt in &made[1..] {
            apply(&mut self.known, stmt, image, &self.rules);
        }
        let count = made.len();
        stmts.splice(index..=index, made);
        if ends {
            stmts.truncate(index + count);
            return None;
        }
        if kind == CallKind::Tail
            && let Some(
                after @ Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                },
            ) = stmts.get_mut(index + count)
        {
            let at = after.origin();
            if tail_ends {
                // A jump to a function that does not return
                // ends in it, not in a return to the caller.
                *after = Stmt {
                    at,
                    kind: StmtKind::Trap,
                };
            } else if through_known {
                *after = Stmt {
                    at,
                    kind: StmtKind::Ret {
                        value: returned(image.isa),
                    },
                };
            }
        }
        Some(index + count)
    }

    /// Completes the calls among `stmts[from..]`, the statements of one
    /// instruction. Returns whether one of them ends the block: a
    /// call to a function that does not return.
    pub(super) fn settle(
        &mut self,
        program: &vlk_program::program::Program,
        summaries: Summaries<'_>,
        stmts: &mut Vec<Stmt>,
        from: usize,
    ) -> bool {
        let image = program.image();
        let mut index = from;
        while index < stmts.len() {
            if self.rules.folds {
                self.fold(image, stmts, index);
            }
            match &stmts[index] {
                Stmt {
                    kind: StmtKind::Call(Call { kind, .. }),
                    ..
                } if *kind != CallKind::Syscall => {
                    match self.complete(program, summaries, stmts, index) {
                        Some(next) => index = next,
                        None => return true,
                    }
                    continue;
                }
                Stmt {
                    at,
                    kind: StmtKind::BrIndirect { target },
                } if self.rules.folds => {
                    if let Some(target) = value(&self.known, target, image, &self.rules) {
                        stmts[index] = Stmt {
                            at: *at,
                            kind: StmtKind::Br { target },
                        };
                    }
                }
                stmt => {
                    apply(&mut self.known, stmt, image, &self.rules);
                    if self.rules.folds {
                        self.load(image, stmt);
                    }
                }
            }
            index += 1;
        }
        false
    }
}

/// Gives the jumps to other functions, which are known as calls only once
/// the blocks are built, and every call whose format an earlier block sets,
/// the arguments their formats ask for.
pub(super) fn count_formats(
    program: &vlk_program::program::Program,
    summaries: Summaries<'_>,
    convention: Convention,
    rules: &Rules,
    extra_targets: &rustc_hash::FxHashSet<u64>,
    blocks: &mut [vlk_ir::ir::Block],
) {
    let image = program.image();
    if !blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)))
    {
        return;
    }
    let begins = super::constants::entries(image, blocks, extra_targets, rules);
    let further = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Call(Call { args: None, .. }))
            && crate::lift::called(image, stmt)
                .is_some_and(|callee| counted_by_call(summaries(callee)))
    };
    let mut leaves_unread = false;
    let holds = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .fold(false, |any, stmt| {
            let unread = unread_arguments(image, summaries, stmt).next().is_some();
            leaves_unread |= unread;
            any || unread || further(stmt)
        })
        .then(|| Held::at_entries(convention, blocks));
    let own = match &holds {
        Some(holds) if leaves_unread => {
            own_arguments(program, summaries, convention, blocks, holds)
        }
        _ => Registers::default(),
    };
    for (position, block) in blocks.iter_mut().enumerate() {
        let mut known = begins.get(&block.start).cloned().unwrap_or_default();
        // The slots whose words registers were loaded from, where the
        // address is known: a call through one reaches what the slot holds.
        let mut loaded = rustc_hash::FxHashMap::<u16, Expr>::default();
        let mut held = holds.as_ref().map(|holds| holds[position]);
        for stmt in &mut block.stmts {
            let through = match &mut stmt.kind {
                StmtKind::Call(Call {
                    through: Some(Expr::Reg { index, .. }),
                    ..
                }) => loaded.get(index).cloned(),
                _ => None,
            };
            format_call_lifted(image, stmt, through.as_ref(), |expr| {
                super::constants::value(&known, expr, image, rules)
            });
            if let Some(held) = &mut held {
                drop_unset(image, summaries, stmt, |register, declared| {
                    held.set.contains(register)
                        || (declared && held.written.contains(register))
                        || (own.contains(register) && held.entered.contains(register))
                });
                count_further(image, summaries, stmt, held, |register| {
                    known.registers.get(&register).copied()
                });
                held.pass(stmt);
            }
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                loaded.remove(&register);
            });
            if let StmtKind::Assign {
                dest,
                value:
                    Expr::Load {
                        addr,
                        width,
                        signed,
                    },
                ..
            } = &mut stmt.kind
                && let Some(address) = super::constants::value(&known, addr, image, rules)
            {
                loaded.insert(
                    dest.index,
                    Expr::Load {
                        addr: Box::new(Expr::Const(address)),
                        width: *width,
                        signed: *signed,
                    },
                );
            }
            apply(&mut known, stmt, image, rules);
        }
    }
}

/// What the argument registers hold on every path to a place in the code.
#[derive(Clone, Copy, Default, PartialEq)]
struct Held {
    /// Written since the previous call.
    written: Registers,
    /// Those of them not read after.
    set: Registers,
    /// Still what the function was entered with.
    entered: Registers,
    /// The low byte of the first register, in which a System V call of a
    /// variadic function counts the vector registers it passes.
    count: Option<u8>,
}

/// The low byte of `value`, where it is known: a write of the byte alone
/// keeps the bits above it.
fn low_byte(value: &Expr) -> Option<u8> {
    match value {
        Expr::Const(value) => Some(*value as u8),
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
        } => Some(low_byte(lhs)? | low_byte(rhs)?),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } => match (low_byte(lhs), low_byte(rhs)) {
            (Some(0), _) | (_, Some(0)) => Some(0),
            (lhs, rhs) => Some(lhs? & rhs?),
        },
        _ => None,
    }
}

impl Held {
    fn pass(&mut self, stmt: &Stmt) {
        if matches!(&stmt.kind, StmtKind::Call(Call { kind, .. }) if *kind != CallKind::Syscall) {
            *self = Self::default();
            return;
        }
        let mut read = rustc_hash::FxHashSet::default();
        for operand in stmt.operands() {
            crate::analysis::call_arguments::collect_used(operand, &mut read);
        }
        for register in read {
            self.set.remove(register);
        }
        let counted = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.index == vlk_arch::arch::RETURN => {
                low_byte(value)
            }
            _ => None,
        };
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            self.written.insert(register);
            self.set.insert(register);
            self.entered.remove(register);
            if register == vlk_arch::arch::RETURN {
                self.count = counted;
            }
        });
    }

    /// What each block starts with, where a call to a function that takes further
    /// arguments is not counted yet.
    fn before_further(
        image: &Image,
        summaries: Summaries<'_>,
        convention: Convention,
        blocks: &[vlk_ir::ir::Block],
    ) -> Option<Vec<Self>> {
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| {
                matches!(&stmt.kind, StmtKind::Call(Call { args: None, .. }))
                    && crate::lift::called(image, stmt)
                        .is_some_and(|callee| counted_by_call(summaries(callee)))
            })
            .then(|| Self::at_entries(convention, blocks))
    }

    /// What each block starts with. A block no path reaches holds nothing.
    fn at_entries(convention: Convention, blocks: &[vlk_ir::ir::Block]) -> Vec<Self> {
        use vlk_ir::ir::cfg;
        let entered = Self {
            entered: convention
                .arguments()
                .iter()
                .chain(convention.float_arguments())
                .copied()
                .collect(),
            ..Self::default()
        };
        let mut analysis = cfg::analysis(
            |held: &mut Self, _, stmt| held.pass(stmt),
            |known, other| {
                let joined = Self {
                    written: known.written.intersection(other.written),
                    set: known.set.intersection(other.set),
                    entered: known.entered.intersection(other.entered),
                    count: known.count.filter(|count| other.count == Some(*count)),
                };
                cfg::replace(known, joined)
            },
        );
        cfg::forward(
            &mut analysis,
            blocks,
            &cfg::Cfg::normal(blocks),
            [(0, entered)],
        )
        .into_iter()
        .map(Option::unwrap_or_default)
        .collect()
    }
}

/// Whether each call of the function tells how many arguments it passes.
fn counted_by_call(summary: vlk_program::program::Summary) -> bool {
    summary.further_from != 0 || summary.floats.is_some_and(|floats| floats != 0)
}

/// The registers of the arguments of an import that takes floats at some positions,
/// in the order of the positions. Under o32 the positions are the words the leading
/// floats take.
fn by_position(summary: vlk_program::program::Summary, abi: Abi) -> Vec<u16> {
    let positions = summary.float_positions;
    if abi.convention == Convention::O32 {
        let floats = abi.convention.float_arguments().iter();
        let integers = abi
            .convention
            .arguments()
            .iter()
            .take(usize::from(summary.further_from))
            .skip(positions.trailing_ones() as usize);
        return floats
            .take(summary.floats.unwrap_or(0))
            .chain(integers)
            .copied()
            .collect();
    }
    let last = u16::BITS - positions.leading_zeros();
    let layouts: Vec<TypeLayout> = (0..last.max(u32::from(summary.further_from)))
        .map(|position| TypeLayout {
            size: 8,
            alignment: Some(8),
            kind: if positions.checked_shr(position).unwrap_or(0) & 1 == 0 {
                LayoutKind::Integer
            } else {
                LayoutKind::Float(Precision::Double)
            },
            trivial: true,
        })
        .collect();
    let Ok(placed) = abi.place(&layouts, None, None) else {
        return Vec::new();
    };
    placed
        .arguments
        .iter()
        .filter_map(|value| match &value.passing {
            Passing::Direct(pieces) => pieces.first(),
            Passing::Indirect { .. } => None,
        })
        .filter_map(|piece| match piece.location {
            AbiLocation::Register(register) => Some(register),
            AbiLocation::Stack(_) => None,
        })
        .collect()
}

/// Counts the arguments of the calls that became calls to functions of the program
/// after the blocks were lifted, by the formats their own blocks set.
pub(crate) fn count_further_arguments(
    image: &Image,
    summaries: Summaries<'_>,
    convention: Convention,
    blocks: &mut [vlk_ir::ir::Block],
) {
    let Some(holds) = Held::before_further(image, summaries, convention, blocks) else {
        return;
    };
    for (block, mut held) in blocks.iter_mut().zip(holds) {
        let mut constants = FxHashMap::<u16, u64>::default();
        for stmt in &mut block.stmts {
            count_further(image, summaries, stmt, &held, |register| {
                constants.get(&register).copied()
            });
            held.pass(stmt);
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                constants.remove(&register);
            });
            if let StmtKind::Assign {
                dest,
                value: Expr::Const(value),
                ..
            } = &mut stmt.kind
            {
                constants.insert(dest.index, *value);
            }
        }
    }
}

/// The arguments of `call` that its callee takes and does not read: each
/// with its register, and whether the callee's declaration names it.
fn unread_arguments<'a>(
    image: &'a Image,
    summaries: Summaries<'_>,
    call: &'a Stmt,
) -> impl Iterator<Item = (usize, u16, bool)> + 'a {
    let found = match &call.kind {
        StmtKind::Call(Call {
            target: Some(target),
            convention,
            args: Some(args),
            ..
        }) if !named_variadic(image, *target) => {
            let summary = summaries(*target);
            summary.inputs.map(|inputs| {
                let registers = convention.arguments();
                let named = match summary.further_from {
                    0 => registers.len(),
                    named => registers.len().min(usize::from(named)),
                };
                let declared = summary.declared.unwrap_or_default();
                args.iter()
                    .enumerate()
                    .filter_map(move |(position, arg)| match arg {
                        Expr::Reg { index, .. }
                            if registers[..named].contains(index) && !inputs.contains(*index) =>
                        {
                            Some((position, *index, declared.contains(*index)))
                        }
                        _ => None,
                    })
            })
        }
        _ => None,
    };
    found.into_iter().flatten()
}

/// Passes 0 for each argument that the callee of `call` does not read and
/// `holds` does not find in its register: a compiler need not set it for a
/// callee it knows.
fn drop_unset(
    image: &Image,
    summaries: Summaries<'_>,
    call: &mut Stmt,
    holds: impl Fn(u16, bool) -> bool,
) {
    let unset: Vec<usize> = unread_arguments(image, summaries, call)
        .filter(|(_, register, declared)| !holds(*register, *declared))
        .map(|(position, ..)| position)
        .collect();
    if let StmtKind::Call(Call {
        args: Some(args), ..
    }) = &mut call.kind
    {
        for position in unset {
            args[position] = Expr::constant(0);
        }
    }
}

/// The argument registers of the function's own parameters: up to the last
/// one its declaration names or its code uses as it was entered with.
fn own_arguments(
    program: &vlk_program::program::Program,
    summaries: Summaries<'_>,
    convention: Convention,
    blocks: &[vlk_ir::ir::Block],
    entries: &[Held],
) -> Registers {
    let image = program.image();
    let mut own =
        crate::analysis::summary::declared_registers(program, blocks[0].start).unwrap_or_default();
    for (block, held) in blocks.iter().zip(entries) {
        let mut held = *held;
        for stmt in &block.stmts {
            let unread: Registers = unread_arguments(image, summaries, stmt)
                .map(|(_, register, _)| register)
                .collect();
            let mut read = rustc_hash::FxHashSet::default();
            for operand in stmt.operands() {
                vlk_ir::ir::visit::collect_reads(operand, &mut read);
            }
            for register in read {
                if held.entered.contains(register) && !unread.contains(register) {
                    own.insert(register);
                }
            }
            held.pass(stmt);
        }
    }
    let registers = convention.arguments();
    let count = registers
        .iter()
        .rposition(|register| own.contains(*register))
        .map_or(0, |last| last + 1);
    registers[..count].iter().copied().collect()
}

/// Gives a call to a function of the program that takes further arguments
/// those its caller passes: what the last named one asks for, where it is a
/// constant format that covers every argument register the caller sets, or
/// the registers up to the last one set. A caller that sets none of the
/// further ones may pass on its own.
fn count_further(
    image: &Image,
    summaries: Summaries<'_>,
    call: &mut Stmt,
    held: &Held,
    constant: impl Fn(u16) -> Option<u64>,
) {
    let Some(target) = crate::lift::called(image, call) else {
        return;
    };
    let StmtKind::Call(Call {
        kind,
        convention,
        args: args @ None,
        floats_named,
        ..
    }) = &mut call.kind
    else {
        return;
    };
    let registers = convention.arguments();
    let summary = summaries(target);
    let named = usize::from(summary.further_from);
    if !counted_by_call(summary) || registers.is_empty() {
        return;
    }
    let sets_past = |registers: &[u16], count: usize| {
        registers[count..]
            .iter()
            .any(|register| held.set.contains(*register))
    };
    // What the calls of an import show is the least it takes; one that sets
    // more tells its own count.
    let import = match image.functions.get(&target) {
        Some(function) => function.is_import_stub(),
        None => image.imports.contains_key(&target),
    };
    if import {
        // An ARM call takes its floats from the declaration its import gets.
        if summary.floats.unwrap_or(0) > convention.float_arguments().len() {
            return;
        }
        if summary.float_positions != 0 {
            let passed = by_position(summary, image.abi(*convention));
            if held.set.iter().all(|register| {
                passed.contains(&register)
                    || !registers.contains(&register)
                        && !convention.float_arguments().contains(&register)
            }) {
                *args = Some(
                    passed
                        .iter()
                        .map(|register| {
                            let width = if registers.contains(register) {
                                vlk_arch::arch::pointer_bytes(image.isa) * 8
                            } else {
                                64
                            };
                            Expr::reg(*register, width)
                        })
                        .collect(),
                );
                *floats_named = true;
            }
        } else if !sets_past(registers, named) {
            *args = arguments(*kind, *convention, image.isa, Some(named), 0);
            let floats = summary
                .floats
                .filter(|floats| !sets_past(convention.float_arguments(), *floats));
            *floats_named = append_float_arguments(args, *convention, floats);
        }
        return;
    }
    if named == 0 {
        return;
    }
    let format = registers
        .get(named - 1)
        .and_then(|register| constant(*register))
        .and_then(|address| crate::ssa::c_string(image, address));
    if let Some(format) = format {
        let prototype = vlk_prototypes::prototypes::Prototype {
            params: vec![CType::pointer_to(CType::Void); named],
            parameter_names: Vec::new(),
            ret: CType::I32,
            variadic: true,
            format: Some(named - 1),
            scans: false,
        };
        let placed = format_call_arguments(image, *kind, *convention, &prototype, &format);
        let mut passed = rustc_hash::FxHashSet::default();
        for arg in placed.iter().flatten() {
            vlk_ir::ir::visit::collect_reads(arg, &mut passed);
        }
        if placed.is_some()
            && registers
                .iter()
                .chain(convention.float_arguments())
                .all(|register| !held.set.contains(*register) || passed.contains(register))
        {
            *args = placed;
            *floats_named = names_floats(*convention);
            return;
        }
    }
    // Up to the last one set, or those the caller was entered with.
    let passed = |registers: &[u16], named: usize| {
        registers
            .iter()
            .rposition(|register| held.set.contains(*register))
            .map(|last| last + 1)
            .filter(|set| *set > named)
            .unwrap_or_else(|| {
                let passed_on = registers
                    .iter()
                    .skip(named)
                    .take_while(|register| held.entered.contains(**register));
                named + passed_on.count()
            })
    };
    let count = if summary.skips_further_integers {
        named
    } else {
        passed(registers, named)
    };
    *args = arguments(*kind, *convention, image.isa, Some(count), 0);
    if convention.counts_floats_apart() {
        let floats = if summary.skips_further_floats {
            0
        } else if let (Convention::SysV, Some(count)) = (*convention, held.count) {
            usize::from(count)
        } else {
            passed(convention.float_arguments(), 0)
        };
        *floats_named = append_float_arguments(args, *convention, Some(floats));
    }
}

/// Whether the arguments a format places name the float registers among
/// them.
fn names_floats(convention: Convention) -> bool {
    !convention.splits_wide_arguments() || !convention.unnamed_floats_take_integer_places()
}

/// The prototype of the library function `call` makes, where it reads a
/// format. `through` is the slot the register it calls through was loaded
/// from, where that is known.
fn format_prototype(
    image: &Image,
    call: &Stmt,
    through: Option<&Expr>,
) -> Option<&'static vlk_prototypes::prototypes::Prototype> {
    let name = match &call.kind {
        StmtKind::Call(Call {
            target: Some(target),
            ..
        }) => image
            .functions
            .get(target)
            .and_then(|function| function.name.as_deref()),
        StmtKind::Call(Call {
            through: Some(called),
            ..
        }) => vlk_prototypes::prototypes::import_name(image, through.unwrap_or(called)),
        _ => None,
    };
    name.and_then(|name| vlk_prototypes::prototypes::for_image(name, image))
        .filter(|prototype| prototype.format.is_some())
}

/// The arguments of a call to a library function that reads a format the
/// code holds as a constant. Only the format tells where the unnamed ones
/// are: on the stack, in vector registers or in pairs of registers, which
/// a call that names no arguments does not read.
fn format_call_lifted(
    image: &Image,
    call: &mut Stmt,
    through: Option<&Expr>,
    value: impl Fn(&Expr) -> Option<u64>,
) {
    let Some(prototype) = format_prototype(image, call, through) else {
        return;
    };
    let StmtKind::Call(Call {
        kind,
        convention,
        args: args @ None,
        floats_named,
        ..
    }) = &mut call.kind
    else {
        return;
    };
    let Some(format) = prototype
        .format
        .and_then(|format| convention.arguments().get(format))
        .and_then(|register| value(&Expr::reg(*register, 64)))
        .and_then(|address| crate::ssa::c_string(image, address))
    else {
        return;
    };
    *args = format_call_arguments(image, *kind, *convention, prototype, &format);
    *floats_named = args.is_some() && names_floats(*convention);
}

/// The arguments of a call of the variadic `prototype` with the constant
/// `format`, placed by the conversions it reads.
pub(crate) fn format_call_arguments(
    image: &Image,
    kind: CallKind,
    convention: Convention,
    prototype: &vlk_prototypes::prototypes::Prototype,
    format: &str,
) -> Option<Vec<Expr>> {
    let model = vlk_arch::arch::DataModel::of(image.isa, image.format);
    let unnamed = vlk_prototypes::prototypes::placed_conversions(
        format,
        prototype.scans,
        vlk_prototypes::prototypes::Dialect::of(image),
        convention,
        model,
    )?;
    let named: Vec<_> = prototype.integer_params().cloned().collect();
    variadic_arguments(image.isa, kind, image.abi(convention), &named, &unnamed)
}

pub(crate) fn arguments(
    kind: CallKind,
    convention: Convention,
    isa: vlk_base::target::Isa,
    count: Option<usize>,
    stack: usize,
) -> Option<Vec<Expr>> {
    let Some(count) = count else {
        return None;
    };
    if kind.push_bytes(isa, convention).is_none() {
        return None;
    }
    let word = i64::from(vlk_arch::arch::pointer_bytes(isa));
    let stack = if isa == Isa::I386 {
        stack.max(count.saturating_sub(convention.arguments().len()))
    } else {
        stack
    };
    let mut args: Vec<Expr> = convention.arguments()[..count.min(convention.arguments().len())]
        .iter()
        .map(|register| Expr::reg(*register, vlk_arch::arch::pointer_bytes(isa) * 8))
        .collect();
    if convention.stack_arguments().is_some() {
        for slot in 0..stack {
            args.push(stack_argument(
                kind,
                convention,
                isa,
                i64::try_from(slot).ok()?.checked_mul(word)?,
            )?);
        }
    }
    Some(args)
}

/// The word `offset` bytes into the arguments a call passes on the stack.
fn stack_argument(kind: CallKind, convention: Convention, isa: Isa, offset: i64) -> Option<Expr> {
    let offset = kind.stack_offset(
        isa,
        convention,
        convention.stack_arguments()?.checked_add(offset)?,
    )?;
    Some(Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(isa), 64),
            Expr::Const(offset as u64),
        )),
        width: vlk_arch::arch::pointer_bytes(isa),
        signed: false,
    })
}

/// The arguments of a call of a variadic function that names `named` and is
/// passed the values of `unnamed` after them, in their order. A value of
/// several words is made of them, and a floating-point one is its bits.
pub(crate) fn variadic_arguments(
    isa: Isa,
    kind: CallKind,
    abi: Abi,
    named: &[CType],
    unnamed: &[vlk_prototypes::prototypes::Conversion],
) -> Option<Vec<Expr>> {
    kind.push_bytes(isa, abi.convention)?;
    let model = vlk_arch::arch::DataModel::of(isa, abi.format);
    let word = vlk_arch::arch::pointer_bytes(isa);
    let integer = |bytes: u8| TypeLayout {
        size: u64::from(bytes),
        alignment: Some(u64::from(bytes)),
        kind: LayoutKind::Integer,
        trivial: true,
    };
    let named = named
        .iter()
        .map(|ty| super::pairs32::scalar_layout(ty, word).unwrap_or_else(|| integer(word)));
    let count = named.len();
    let values = unnamed.iter().map(|conversion| {
        let bytes = conversion.width.bytes(model);
        if !conversion.floating() {
            return integer(bytes.max(word));
        }
        TypeLayout {
            size: u64::from(bytes),
            alignment: Some(if bytes == 12 { 4 } else { u64::from(bytes) }),
            kind: if bytes > 8 {
                LayoutKind::LongDouble
            } else {
                LayoutKind::Float(Precision::Double)
            },
            trivial: true,
        }
    });
    let layouts: Vec<TypeLayout> = named.chain(values).collect();
    let placed = abi.place(&layouts, Some(count), None).ok()?;
    let mut args = placed
        .arguments
        .iter()
        .map(|value| passed_value(isa, kind, abi, value))
        .collect::<Option<Vec<_>>>()?;
    if abi.convention == Convention::AppleArm64 {
        for (value, conversion) in args.iter_mut().skip(count).zip(unnamed) {
            if let Expr::Load { width, signed, .. } = value
                && !conversion.ty.is_pointer()
            {
                *width = conversion.width.bytes(model);
                *signed = conversion.ty.integer().is_some_and(|(_, signed)| signed);
            }
        }
    }
    Some(args)
}

/// The scalar a call passes at the place `value`.
fn passed_value(isa: Isa, kind: CallKind, abi: Abi, value: &ValueAbi) -> Option<Expr> {
    let word = vlk_arch::arch::pointer_bytes(isa);
    let load = |offset: i64| {
        Some(Expr::Load {
            addr: Box::new(Expr::bin(
                BinOp::Add,
                Expr::reg(vlk_arch::arch::stack_pointer(isa), 64),
                Expr::Const(kind.stack_offset(isa, abi.convention, offset)? as u64),
            )),
            width: word,
            signed: false,
        })
    };
    let Passing::Direct(pieces) = &value.passing else {
        return None;
    };
    let mut parts = Vec::new();
    for piece in pieces {
        match (piece.copy.unwrap_or(piece.location), piece.class) {
            (AbiLocation::Register(register), Some(RegisterClass::Simd))
                if piece.copy.is_none() =>
            {
                // Which words a pair of doubles stands for is not described.
                if word == 4 && value.size > 8 {
                    return None;
                }
                parts.push(Expr::reg(register, 64));
            }
            (AbiLocation::Register(register), _) => parts.push(Expr::reg(register, word * 8)),
            (AbiLocation::Stack(offset), _) => {
                for from in (0..piece.bytes as i64).step_by(usize::from(word)) {
                    parts.push(load(offset + from)?);
                }
            }
        }
    }
    if value.size > 8 {
        return long_double(isa, parts);
    }
    match <[Expr; 2]>::try_from(parts) {
        Ok([high, low]) if abi.big_endian => Some(super::pairs32::join(low, high)),
        Ok([low, high]) => Some(super::pairs32::join(low, high)),
        Err(mut parts) => parts.pop(),
    }
}

/// The `long double` made of the argument words `words`. The x87 format
/// fills ten bytes: of the word at its eighth byte only the sign and the
/// exponent count, and the bytes past them are padding the callee ignores.
pub(crate) fn long_double(isa: Isa, mut words: Vec<Expr>) -> Option<Expr> {
    if matches!(isa, Isa::I386 | Isa::X86_64) {
        let word = usize::from(vlk_arch::arch::pointer_bytes(isa));
        if let Some(Expr::Load { width, .. }) = words.get_mut(8 / word) {
            *width = 2;
        }
    }
    Some(Expr::apply(
        vlk_ir::ir::Operation::LongDouble(u8::try_from(words.len()).ok()?),
        words,
    ))
}

/// Whether the function at `target` has the name of a variadic library
/// function.
fn named_variadic(image: &Image, target: u64) -> bool {
    image
        .functions
        .get(&target)
        .and_then(|function| function.name.as_deref())
        .and_then(|name| vlk_prototypes::prototypes::for_image(name, image))
        .is_some_and(|prototype| prototype.variadic)
}

/// As [`placed_call`], with 0 for each argument the callee does not read.
pub(crate) fn call(
    kind: CallKind,
    program: &vlk_program::program::Program,
    summaries: Summaries<'_>,
    target: Option<u64>,
    caller: u64,
) -> Stmt {
    let image = program.image();
    let mut call = placed_call(kind, program, summaries, target, caller);
    drop_unset(image, summaries, &mut call, |_, _| false);
    call
}

/// A call to `target` from the function at `caller`, which calls a target
/// it does not know with its own language's convention. A variadic library
/// function's arguments are left to the analysis, which counts them from
/// its format string or from the registers set before the call.
fn placed_call(
    kind: CallKind,
    program: &vlk_program::program::Program,
    summaries: Summaries<'_>,
    target: Option<u64>,
    caller: u64,
) -> Stmt {
    let image = program.image();
    let target = target.map(|target| *image.local_stubs.get(&target).unwrap_or(&target));
    if let Some(module) = &image.wasm {
        let ty = target
            .and_then(|target| module.type_at(target))
            .cloned()
            .unwrap_or_default();
        let clobbers = target.and_then(|target| summaries(target).clobbers);
        return super::wasm::call(kind, target, None, &ty, clobbers);
    }
    let name = target
        .and_then(|target| image.functions.get(&target))
        .and_then(|function| function.name.as_deref());
    let barrier = match image.isa {
        vlk_base::target::Isa::X86_64 => Some(Convention::GoWriteBarrier),
        vlk_base::target::Isa::AArch64 => Some(Convention::GoWriteBarrierArm64),
        _ => None,
    };
    if let Some(barrier) = barrier
        && target.is_some_and(|target| image.go_code(target))
        && name.is_some_and(|name| name.starts_with("runtime.gcWriteBarrier"))
    {
        return Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                target,
                args: Some(Vec::new()),
                outputs: vlk_ir::ir::fallback_call_outputs(barrier, image.isa, None),
                ..Call::new(kind, barrier)
            }),
        };
    }
    let convention = match target {
        Some(target) => crate::lift::convention_of(program, target),
        None => crate::lift::language_convention(image, caller),
    };
    let variadic = target.is_some_and(|target| named_variadic(image, target));
    // The callee's code shows how many arguments it names, not how many a
    // call passes.
    let summary = target
        .filter(|_| !variadic)
        .map(summaries)
        .filter(|summary| summary.further_from == 0);
    let cleanup_slots = if convention == Convention::Stdcall {
        target
            .and_then(|target| crate::lift::callee_cleanup(program, target))
            .filter(|bytes| bytes.is_multiple_of(4))
            .map(|bytes| usize::from(bytes / 4))
    } else {
        None
    };
    let arity = summary.and_then(|summary| summary.arity).or(cleanup_slots);
    let stack = summary
        .map_or(0, |summary| summary.stack)
        .max(cleanup_slots.unwrap_or(0));
    let mut args = arguments(kind, convention, image.isa, arity, stack);
    // Go's assembly ABI packs its arguments: the callee may read only the
    // low bytes of a slot.
    if let (true, Some(args), Some(summary)) = (convention.go_assembly(), &mut args, summary) {
        for (arg, read) in args.iter_mut().zip(summary.stack_widths) {
            if let Expr::Load { width, .. } = arg
                && read != 0
            {
                *width = read;
            }
        }
    }
    let floats_named = append_float_arguments(
        &mut args,
        convention,
        summary.and_then(|summary| summary.floats),
    );
    if let (Some(args), Some(inputs)) = (&mut args, summary.and_then(|summary| summary.inputs)) {
        let passed = inputs.union(
            summary
                .and_then(|summary| summary.declared)
                .unwrap_or_default(),
        );
        let floats = summary
            .and_then(|summary| summary.floats)
            .is_some_and(|floats| floats != 0);
        if matches!(convention, Convention::N64 | Convention::Win64) && floats {
            // Each argument has its place, in the general register of that
            // place or the float one.
            let float_registers = convention.float_arguments();
            let in_float = |position: usize| {
                float_registers
                    .get(position)
                    .is_some_and(|register| passed.contains(*register))
                    && !passed.contains(convention.arguments()[position])
            };
            args.retain(|arg| {
                let Expr::Reg { index, .. } = arg else {
                    return true;
                };
                let place = |registers: &[u16]| registers.iter().position(|r| r == index);
                match (place(convention.arguments()), place(float_registers)) {
                    (Some(position), _) => !in_float(position),
                    (_, Some(position)) => in_float(position),
                    _ => true,
                }
            });
        } else if matches!(convention, Convention::O32 | Convention::Elfv2) && floats {
            // A float argument takes the place of general registers, which
            // then hold no argument: the call passes only what is read.
            args.retain(|arg| {
                !matches!(arg, Expr::Reg { index, .. }
                    if convention.arguments().contains(index) && !passed.contains(*index))
            });
        }
    }
    if (image.isa == vlk_base::target::Isa::I386
        || target
            .and_then(|target| image.functions.get(&target))
            .is_some_and(|function| {
                function
                    .sources
                    .contains(&vlk_loader::loader::NameSource::Call)
            }))
        && let (Some(args), Some(inputs)) = (&mut args, summary.and_then(|summary| summary.inputs))
    {
        for register in inputs.iter() {
            if register < 16
                && register != vlk_arch::arch::stack_pointer(image.isa)
                && !convention.arguments().contains(&register)
            {
                args.push(Expr::reg(
                    register,
                    if image.isa == vlk_base::target::Isa::I386 {
                        32
                    } else {
                        64
                    },
                ));
            }
        }
    }
    if let (Some(register), Some(args)) = (convention.indirect_result(), &mut args)
        && summary.is_some_and(|summary| summary.indirect_result)
    {
        args.push(Expr::reg(register, 64));
    }
    let mut clobbers = summary.and_then(|summary| summary.clobbers);
    let mut outputs = vlk_ir::ir::fallback_call_outputs(convention, image.isa, clobbers);
    if let Some(output) = x87_result(image, summary.as_ref()) {
        if let Some(clobbers) = &mut clobbers {
            clobbers.insert(output.register);
        }
        outputs.push(output);
    }
    let argument_bytes = target
        .filter(|_| convention.go_assembly())
        .and_then(|target| image.go_argument_sizes.get()?.get(&target).copied());
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            target,
            args,
            floats_named,
            outputs,
            clobbers,
            argument_bytes,
            ..Call::new(kind, convention)
        }),
    }
}

/// The function a pointer in data names, for a call or jump through it:
/// `call [slot]`, where the slot holds a known function's address and neither the
/// program nor its loader writes another there.
pub(crate) fn pointer_target(image: &Image, through: &Expr) -> Option<u64> {
    let Some(slot) = vlk_prototypes::prototypes::pointer_slot(image, through) else {
        return None;
    };
    let Some(section) = image.section_at(slot) else {
        return None;
    };
    if section.executable || !section.read_only || image.imports.contains_key(&slot) {
        return None;
    }
    let word = vlk_arch::arch::pointer_bytes(image.isa);
    let Some(bytes) = image.read_vaddr(slot, u64::from(word)) else {
        return None;
    };
    let target = if word == 4 {
        let Ok(bytes) = bytes.try_into() else {
            return None;
        };
        u64::from(u32::from_le_bytes(bytes))
    } else {
        let Ok(bytes) = bytes.try_into() else {
            return None;
        };
        u64::from_le_bytes(bytes)
    };
    image.functions.contains_key(&target).then_some(target)
}

pub(crate) fn import_called(
    image: &Image,
    through: &Expr,
) -> Option<vlk_program::program::Summary> {
    vlk_prototypes::prototypes::import_name(image, through)
        .map(|name| crate::analysis::summary::import(image, name))
}

fn append_float_arguments(
    args: &mut Option<Vec<Expr>>,
    convention: Convention,
    floats: Option<usize>,
) -> bool {
    let (Some(args), Some(floats)) = (args, floats) else {
        return false;
    };
    let registers = convention.float_arguments();
    args.extend(
        registers[..floats.min(registers.len())]
            .iter()
            .map(|register| Expr::reg(*register, 64)),
    );
    true
}

/// A call to the address `through` computes, under the platform's
/// convention. One through an import's slot passes the arguments its
/// prototype takes.
pub(crate) fn call_through(kind: CallKind, image: &Image, through: Expr) -> Stmt {
    call_through_as(
        kind,
        image,
        through,
        Convention::of(image.isa, image.format, false),
    )
}

pub(crate) fn call_through_as(
    kind: CallKind,
    image: &Image,
    through: Expr,
    default: Convention,
) -> Stmt {
    let convention = vlk_prototypes::prototypes::import_name(image, &through)
        .and_then(|name| vlk_prototypes::prototypes::i386_import(image, name))
        .map_or(default, |properties| properties.0);
    let variadic = vlk_prototypes::prototypes::import_name(image, &through)
        .and_then(|name| vlk_prototypes::prototypes::for_image(name, image))
        .is_some_and(|prototype| prototype.variadic);
    let summary = import_called(image, &through).filter(|_| !variadic);
    let arity = summary.as_ref().and_then(|summary| summary.arity);
    let mut args = arguments(kind, convention, image.isa, arity, 0);
    let floats_named = append_float_arguments(
        &mut args,
        convention,
        summary
            .as_ref()
            .and_then(|summary| summary.floats)
            .filter(|count| *count != 0),
    );
    let mut outputs = vlk_ir::ir::fallback_call_outputs(convention, image.isa, None);
    outputs.extend(x87_result(image, summary.as_ref()));
    Stmt {
        at: None,
        kind: StmtKind::Call(Call {
            through: Some(through),
            args,
            floats_named,
            outputs,
            ..Call::new(kind, convention)
        }),
    }
}

/// The `float` or `double` a callee on i386 returns.
fn x87_result(
    image: &Image,
    summary: Option<&vlk_program::program::Summary>,
) -> Option<CallOutput> {
    let bytes = summary.map_or(0, |summary| summary.float_return);
    (image.isa == Isa::I386 && matches!(bytes, 4 | 8)).then_some(CallOutput {
        register: X87_RESULT,
        dest: RegRef {
            index: X87_RESULT,
            width: bytes * 8,
        },
    })
}

/// Drops the note that the call at `index` left an unknown value on the x87
/// stack, where it is `widened`.
fn drop_note(stmts: &mut Vec<Stmt>, index: usize, widened: &[Stmt]) {
    if !widened.is_empty()
        && stmts
            .get(index + 1)
            .is_some_and(super::x86_64::unknown_result)
    {
        stmts.remove(index + 1);
    }
}

/// The statements after `call` that leave the float it returned in st(0).
fn widened_result(call: &Stmt) -> Vec<Stmt> {
    let returned = call
        .call_outputs()
        .iter()
        .find(|output| output.register == X87_RESULT);
    returned.map_or(Vec::new(), |output| {
        super::x86_64::returned_float(match output.dest.width {
            32 => Precision::Single,
            _ => Precision::Double,
        })
    })
}

/// A jump out of the function: the callee's result is this function's,
/// unless the callee never returns.
pub(super) fn tail_call(
    program: &vlk_program::program::Program,
    summaries: Summaries<'_>,
    target: Option<u64>,
    caller: u64,
) -> [Stmt; 2] {
    if target.is_some_and(|target| summaries(target).noreturn) {
        return [
            placed_call(CallKind::Tail, program, summaries, target, caller),
            Stmt::trap(),
        ];
    }
    [
        placed_call(CallKind::Tail, program, summaries, target, caller),
        Stmt::ret(returned(program.image().isa)),
    ]
}

/// The return register as a return reads it: a word on a machine whose
/// registers are 32 bits wide, where a wider result takes a pair.
pub(crate) fn returned(isa: Isa) -> Expr {
    let bits = if vlk_arch::arch::register_pairs(isa) {
        32
    } else {
        64
    };
    Expr::reg(vlk_arch::arch::RETURN, bits)
}

#[cfg(test)]
mod tests;

/// The arguments of a call whose callee says nothing of them, under a convention that
/// passes them all on the stack: the values of one or two words the block stores from
/// where the stack pointer is at the call upwards, each before the call and not read
/// again, up to the first word it leaves alone. A store after the block's previous call
/// is all that counts, as the callee could not see the stores before it. A register the
/// function, of convention `own`, stores as it found it is no argument unless it holds
/// one of its own: the function saves it, or makes room for a word. Neither is what the
/// function reads back after the call: the callee may write over its arguments. `named`
/// is how many words the callee at an address, or one a pointer reaches, takes at least;
/// `None` leaves the call.
pub(crate) fn guess_stack_arguments(
    isa: Isa,
    own: Convention,
    named: impl Fn(Option<u64>) -> Option<usize>,
    blocks: &mut [vlk_ir::ir::Block],
) {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let word = i64::from(vlk_arch::arch::pointer_bytes(isa));
    let mask = u64::MAX >> (64 - 8 * word);
    // The stack pointer plus a constant, as the lifter writes it: within the
    // pointer's width.
    fn offset(expr: &Expr, sp: u16, mask: u64) -> Option<i64> {
        match expr {
            Expr::Reg { index, .. } if *index == sp => Some(0),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if matches!(rhs.as_ref(), Expr::Const(value) if *value == mask) => {
                offset(lhs, sp, mask)
            }
            Expr::Bin { op, lhs, rhs } if matches!(op, BinOp::Add | BinOp::Sub) => {
                let Expr::Const(value) = rhs.as_ref() else {
                    return None;
                };
                let base = offset(lhs, sp, mask)?;
                let value = *value as i64;
                Some(if *op == BinOp::Add {
                    base + value
                } else {
                    base - value
                })
            }
            _ => None,
        }
    }
    let offset = |expr: &Expr| offset(expr, sp, mask);
    let register = |expr: &Expr| match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(value) if *value == mask) => match lhs.as_ref() {
            Expr::Reg { index, .. } => Some(*index),
            _ => None,
        },
        Expr::Reg { index, .. } => Some(*index),
        _ => None,
    };
    let guessed = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Call(Call {
            kind: CallKind::Invoke,
            target,
            convention,
            args: None,
            ..
        }) if convention.arguments().is_empty() && convention.stack_arguments().is_some() => {
            Some((*convention, named(*target)?))
        }
        _ => None,
    };
    if !blocks
        .iter()
        .any(|block| block.stmts.iter().any(|stmt| guessed(stmt).is_some()))
    {
        return;
    }
    let (entries, reads) = frame_reads(blocks, sp, offset);
    for (position, block) in blocks.iter_mut().enumerate() {
        let mut depth = entries[position];
        for at in 0..block.stmts.len() {
            if let StmtKind::Assign { dest, value, .. } = &block.stmts[at].kind
                && dest.index == sp
            {
                depth = moved(depth, value, offset);
            }
            let Some((convention, named)) = guessed(&block.stmts[at]) else {
                continue;
            };
            // Where the stack pointer is, from where it is at the call.
            let mut shift = 0i64;
            let mut stored: Vec<(i64, i64)> = Vec::new();
            let mut read: Vec<(i64, i64)> = Vec::new();
            let saves = |before: &[Stmt], value: &Expr| {
                position == 0
                    && register(value).is_some_and(|register| {
                        !own.arguments().contains(&register)
                            && !before.iter().any(|stmt| {
                                vlk_ir::ir::visit::statement_writes_register(stmt, register)
                            })
                    })
            };
            for (place, stmt) in block.stmts[..at].iter().enumerate().rev() {
                if matches!(&stmt.kind, StmtKind::Call(_)) {
                    break;
                }
                let read_by = |expr: &Expr, read: &mut Vec<(i64, i64)>| {
                    loads(expr, &mut |addr, width| {
                        if let Some(at) = offset(addr) {
                            read.push((at + shift, width));
                        }
                    });
                };
                match &stmt.kind {
                    StmtKind::Assign { value, .. } | StmtKind::Ret { value, .. } => {
                        read_by(value, &mut read)
                    }
                    StmtKind::Store { addr, value, .. } => {
                        read_by(addr, &mut read);
                        read_by(value, &mut read);
                    }
                    StmtKind::Brif { lhs, rhs, .. } => {
                        read_by(lhs, &mut read);
                        read_by(rhs, &mut read);
                    }
                    _ => break,
                }
                match &stmt.kind {
                    StmtKind::Store {
                        addr, value, width, ..
                    } if [word, 2 * word].contains(&i64::from(*width)) => {
                        let width = i64::from(*width);
                        if let Some(at) = offset(addr).map(|at| at + shift)
                            && !read.iter().any(|read| overlap(*read, (at, width)))
                            && !depth.is_some_and(|depth| {
                                reads.iter().any(|read| {
                                    overlap(read.place, (at + depth, width))
                                        && (read.block != position
                                            || read.stored.is_none_or(|stored| stored <= place))
                                })
                            })
                            && !saves(&block.stmts[..place], value)
                        {
                            stored.push((at, width));
                        }
                    }
                    StmtKind::Assign { dest, value, .. } if dest.index == sp => match offset(value)
                    {
                        Some(moved) => shift -= moved,
                        None => break,
                    },
                    _ => {}
                }
            }
            let mut count = 0;
            let mut pairs = Vec::new();
            while let Some((_, width)) = stored.iter().find(|(at, _)| *at == count as i64 * word) {
                if *width != word {
                    pairs.push(count);
                    count += 1;
                }
                count += 1;
            }
            let count = count.max(named);
            if count == 0 {
                continue;
            }
            let mut passed = arguments(CallKind::Invoke, convention, isa, Some(count), count);
            if let Some(passed) = &mut passed {
                for first in pairs.into_iter().rev() {
                    passed.remove(first + 1);
                    if let Expr::Load { width, .. } = &mut passed[first] {
                        *width *= 2;
                    }
                }
            }
            if let StmtKind::Call(Call { args, .. }) = &mut block.stmts[at].kind {
                *args = passed;
            }
        }
    }
}

/// A read of the frame that sees more than what its block stored there before it.
struct FrameRead {
    block: usize,
    /// Its first byte, from where the stack pointer is as the function starts, and its
    /// width.
    place: (i64, i64),
    /// The last statement of the block before the read that stores there.
    stored: Option<usize>,
}

fn overlap((left, left_width): (i64, i64), (right, right_width): (i64, i64)) -> bool {
    left < right + right_width && right < left + left_width
}

/// Where the stack pointer is after `value` is assigned to it.
fn moved(depth: Option<i64>, value: &Expr, offset: impl Fn(&Expr) -> Option<i64>) -> Option<i64> {
    depth?.checked_add(offset(value)?)
}

/// Where the stack pointer is as each block starts, from where it is as the function
/// does, and the reads of the frame through it.
fn frame_reads(
    blocks: &[vlk_ir::ir::Block],
    sp: u16,
    offset: impl Fn(&Expr) -> Option<i64> + Copy,
) -> (Vec<Option<i64>>, Vec<FrameRead>) {
    let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
    let mut entries: Vec<Option<i64>> = vec![None; blocks.len()];
    entries[0] = Some(0);
    let mut reads = Vec::new();
    let mut seen = vec![false; blocks.len()];
    seen[0] = true;
    let mut pending = vec![0];
    while let Some(position) = pending.pop() {
        let mut depth = entries[position];
        let mut written: Vec<(i64, i64, usize)> = Vec::new();
        for (index, stmt) in blocks[position].stmts.iter().enumerate() {
            for operand in stmt.operands() {
                loads(operand, &mut |addr, width| {
                    if let Some(at) = depth.and_then(|depth| depth.checked_add(offset(addr)?)) {
                        let stored = written
                            .iter()
                            .rev()
                            .find(|(from, bytes, _)| overlap((*from, *bytes), (at, width)))
                            .map(|(.., index)| *index);
                        reads.push(FrameRead {
                            block: position,
                            place: (at, width),
                            stored,
                        });
                    }
                });
            }
            match &stmt.kind {
                StmtKind::Store { addr, width, .. } => {
                    if let Some(at) = depth.and_then(|depth| depth.checked_add(offset(addr)?)) {
                        written.push((at, i64::from(*width), index));
                    }
                }
                StmtKind::Assign { dest, value, .. } if dest.index == sp => {
                    depth = moved(depth, value, offset);
                }
                _ => {}
            }
        }
        for &next in &successors[position] {
            if !std::mem::replace(&mut seen[next], true) {
                entries[next] = depth;
                pending.push(next);
            }
        }
    }
    (entries, reads)
}

fn loads(expr: &Expr, found: &mut impl FnMut(&Expr, i64)) {
    if let Expr::Load { addr, width, .. } = expr {
        found(addr, i64::from(*width));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        loads(child, found);
    }
}
