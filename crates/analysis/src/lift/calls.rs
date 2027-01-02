//! Completes bare calls as blocks are built: convention, arguments and results come
//! from the target, and a call through a register holding a known address goes to it.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use vlk_arch::arch::x86::X87_RESULT;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::{BinOp, Call, CallOutput, Expr, RegRef, Stmt, StmtKind, Table, Via};
use vlk_loader::loader::{Image, pe::Guard};
use vlk_program::program::{Arguments, Returned, Source, Summary};
use vlk_types::types::abi::{LayoutKind, TypeLayout};
use vlk_types::types::{
    Abi, AbiLocation, CType, CallKind, Convention, Passing, Precision, RegisterClass, Registers,
    ValueAbi,
};

use super::Summaries;
use super::constants::{Facts, Rules, apply, stores_fixed, value};
use super::x86_64::{leave_extended, leaves_extended};
use crate::lift::WholeProgram;
use vlk_arch::arch::x86::EXTENDED_BYTES;
use vlk_ir::ir::visit::low_word;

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
        kind: StmtKind::Call(Box::new(Call {
            target,
            ..Call::new(
                kind,
                target.map_or(Convention::of(image.isa, image.format, false), |target| {
                    crate::lift::convention_of(program, target)
                }),
            )
        })),
    }
}

/// A call as [`bare`] gives it, or one through the register or word that
/// holds its target.
pub(super) fn bare_through(
    program: &vlk_program::program::Program,
    target: Option<u64>,
    through: Option<Expr>,
) -> Option<Stmt> {
    let image = program.image();
    match (target, through) {
        (Some(target), _) => Some(bare(CallKind::Invoke, program, Some(target))),
        (None, Some(through)) => Some(super::call_through_as(
            CallKind::Invoke,
            image,
            through,
            Convention::of(image.isa, image.format, image.go),
        )),
        (None, None) => None,
    }
}

/// A system call, whose arguments the convention names where `args` does not.
pub(super) fn syscall(convention: Convention, isa: Isa, args: Option<Vec<Expr>>) -> Stmt {
    Stmt {
        at: None,
        kind: StmtKind::Call(Box::new(Call {
            args,
            // The kernel reads no floating-point register.
            floats_named: true,
            outputs: vlk_ir::ir::fallback_call_outputs(convention, isa, None),
            ..Call::new(CallKind::Syscall, convention)
        })),
    }
}

/// Whether a branch with link to `target`, which returns to `next`, only
/// writes the link register: it goes on at `next`, where no function starts.
pub(super) fn links_only(image: &Image, target: u64, next: u64) -> bool {
    target == next && !image.functions.contains_key(&next)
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
pub(crate) fn stack_moved(isa: Isa, bytes: u16) -> Stmt {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let moved = Expr::bin(
        BinOp::Add,
        Expr::reg(sp, 64),
        Expr::number(u64::from(bytes)),
    );
    let value = if vlk_arch::arch::pointer_bytes(isa) == 4 {
        Expr::bin(BinOp::And, moved, Expr::number(0xffff_ffff))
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
    loaded: FxHashMap<RegisterIndex, u64>,
}

/// Whether [`Calls`] would complete a call in `blocks` otherwise if each began with what
/// `begins` knows, under rules that do not fold.
pub(super) fn settled_by(
    begins: &FxHashMap<u64, Facts>,
    image: &Image,
    blocks: &[vlk_ir::ir::Block],
    rules: &Rules,
) -> bool {
    let settled = |known: &Facts, stmt: &Stmt| match &stmt.kind {
        StmtKind::Call(call) if call.kind == CallKind::Syscall => {
            call.convention.stack_arguments().is_some()
        }
        StmtKind::Call(call) => call
            .through
            .as_ref()
            .is_some_and(|through| value(known, through, image, rules).is_some()),
        StmtKind::BrIndirect { target, .. } => value(known, target, image, rules).is_some(),
        _ => false,
    };
    blocks.iter().any(|block| {
        let Some(mut known) = begins.get(&block.start).cloned() else {
            return false;
        };
        block.stmts.iter().any(|stmt| {
            let settled = settled(&known, stmt);
            apply(&mut known, stmt, image, rules);
            settled
        })
    })
}

fn slot_word(slot: u64, isa: Isa) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::address(slot)),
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
        let fixed: Vec<(RegisterIndex, Expr)> = self
            .rules
            .fixed
            .iter()
            .chain(self.rules.saved)
            .filter_map(|register| {
                self.known
                    .registers
                    .get(register)
                    .map(|(value, origin)| (*register, Expr::literal(*value, *origin)))
            })
            .collect();
        let stmt = &mut stmts[index];
        // Not where the function saves the register, whose value on entry it is.
        if stores_fixed(stmt, image, &self.rules).is_none() {
            vlk_ir::ir::visit::replace_reads(stmt, &fixed);
        }
        match &mut stmt.kind {
            // A register that keeps an address is read as it, so its own
            // write can stay as the machine computes it where it reads an
            // argument register, and so can a load: that register is used
            // there, and is no argument of a later call.
            StmtKind::Assign {
                dest,
                value: assigned,
                ..
            } if (self.rules.fixed.contains(&dest.index)
                || !vlk_ir::ir::visit::loads(assigned).is_empty())
                && {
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
                if let Some((constant, origin)) = value(&self.known, assigned, image, &self.rules) {
                    *assigned = Expr::literal(constant, origin);
                } else if let Expr::Load {
                    addr,
                    width,
                    signed,
                } = low_word(assigned)
                    && *width == vlk_arch::arch::pointer_bytes(image.isa)
                    && let Some((address, _)) = value(&self.known, addr, image, &self.rules)
                {
                    if let Some(fixed) = crate::lift::constant_data::fixed_load(
                        image,
                        &Expr::address(address),
                        *width,
                        *signed,
                    ) {
                        *assigned = fixed;
                    } else if image.imports.contains_key(&address) {
                        let slot = slot_word(address, image.isa);
                        *assigned = if *width == 4 {
                            Expr::bin(BinOp::And, slot, Expr::number(0xffff_ffff))
                        } else {
                            slot
                        };
                    }
                }
            }
            StmtKind::Call(_) | StmtKind::BrIndirect { .. } => {
                if let Some(through) = stmt.through_mut()
                    && let Expr::Reg { index, .. } = through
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
                let slot = match low_word(value) {
                    Expr::Load { addr, width, .. }
                        if *width == vlk_arch::arch::pointer_bytes(image.isa) =>
                    {
                        match addr.as_ref() {
                            Expr::Const(slot, _) if image.imports.contains_key(slot) => Some(*slot),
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

    /// Makes a call or jump to a guard routine that goes on at the target in `rax` one to
    /// that target, and removes the call of one that only checks the target of the call
    /// after it, which changes no register. Returns whether it removed the statement.
    fn pass_guard(&self, image: &Image, stmts: &mut Vec<Stmt>, index: usize) -> bool {
        if image.guards.is_empty() {
            return false;
        }
        let origin = stmts[index].at;
        let (routine, pointer) = match &stmts[index].kind {
            StmtKind::Br { target } => (Some(*target), false),
            StmtKind::Call(call) if call.target.is_some() => (call.target, false),
            _ if let Some(through) = stmts[index].through() => {
                let routine = value(&self.known, through, image, &self.rules);
                (routine.map(|(address, _)| address), true)
            }
            _ => return false,
        };
        let target = Expr::reg(vlk_arch::arch::RETURN, 64);
        let made = match (routine.and_then(|at| image.guard(at)), &stmts[index].kind) {
            // An empty function may share the routine's code, so that only a call through
            // the pointer is known to be a check.
            (Some(Guard::Check), StmtKind::Call(_)) if pointer => {
                stmts.remove(index);
                return true;
            }
            (Some(Guard::Dispatch), StmtKind::Call(call)) => {
                let convention = crate::lift::language_convention(image, self.start);
                super::call_through_as(call.kind, image, target, convention)
            }
            (Some(Guard::Dispatch), _) => Stmt {
                at: None,
                kind: StmtKind::BrIndirect { target },
            },
            _ => return false,
        };
        stmts[index] = made.with_origin(origin);
        false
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
        let Some(Call {
            kind,
            target,
            through,
            ..
        }) = stmts[index].call()
        else {
            return Some(index + 1);
        };
        let through_known = target.is_none();
        let target = target.or_else(|| {
            through
                .as_ref()
                .and_then(|expr| value(&self.known, expr, image, &self.rules))
                .map(|(address, _)| image.code_address(address))
        });
        let target = target.map(|target| image.reached(target));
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
                made.at = stmts[index].at;
                if leaves_extended(&stmts[index]) {
                    leave_extended(&mut made);
                }
                stmts[index] = made;
            }
            apply(&mut self.known, &stmts[index], image, &self.rules);
            self.loaded.clear();
            let widened = widened_result(&stmts[index]);
            let next = index + 1 + widened.len();
            stmts.splice(index + 1..=index, widened);
            return Some(next);
        }
        let kind = *kind;
        let mut call = call(kind, program, summaries, target, self.start);
        if leaves_extended(&stmts[index]) {
            leave_extended(&mut call);
        }
        if through_known
            && target.is_some()
            && !self.rules.calls_through_registers
            && let Some(call) = call.call_mut()
        {
            call.via = Some(Box::new(Via {
                table: Table::Register,
                slot: 0,
                candidates: Vec::new(),
                class: None,
            }));
        }
        let exits = target.is_some_and(|target| self.exits(image, target));
        apply(&mut self.known, &call, image, &self.rules);
        self.loaded.clear();
        let mut made = vec![call];
        let ends = kind == CallKind::Invoke
            && (exits || target.is_some_and(|target| summaries(target).noreturn));
        let tail_ends =
            kind == CallKind::Tail && target.is_some_and(|target| summaries(target).noreturn);
        if ends {
            made.push(Stmt::trap());
        } else if let (CallKind::Invoke, Some(target)) = (kind, target) {
            made.extend(cleanup(program, target));
            made.extend(super::stored_stack_results(program, summaries, target));
        }
        if !ends {
            made.extend(widened_result(&made[0]));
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
            let at = after.at;
            if tail_ends {
                // A jump to a function that does not return
                // ends in it, not in a return to the caller.
                *after = Stmt::trap().with_origin(at);
            } else if through_known {
                *after = Stmt {
                    at,
                    kind: StmtKind::Ret {
                        instruction: None,
                        value: returned(image.isa),
                    },
                };
            }
        }
        Some(index + count)
    }

    /// Whether the function at `target` is one of the C library that exits with the status it
    /// is given.
    fn exits(&self, image: &Image, target: u64) -> bool {
        let function = image.functions.get(&target);
        let name = function
            .filter(|function| function.is_import_stub())
            .and_then(|function| function.name.as_deref())
            .filter(|name| vlk_prototypes::prototypes::exits_with_status(name));
        let convention = Convention::of(image.isa, image.format, false);
        name.is_some_and(|name| image.imports_from_c_library(name))
            && (convention.arguments().first())
                .and_then(|status| value(&self.known, &Expr::reg(*status, 32), image, &self.rules))
                .is_some_and(|(status, _)| status != 0)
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
            if self.pass_guard(image, stmts, index) {
                continue;
            }
            // The words it reads on the stack are parameters of a function
            // that does not store them.
            if let Some(Call {
                kind: CallKind::Syscall,
                convention,
                args: args @ None,
                ..
            }) = stmts[index].call_mut()
                && convention.stack_arguments().is_some()
            {
                *args = crate::lift::system_calls::system_call_with(
                    image.isa,
                    *convention,
                    |register| {
                        value(&self.known, &Expr::reg(register, 64), image, &self.rules)
                            .map(|(value, _)| value)
                    },
                );
            }
            match &stmts[index] {
                Stmt {
                    kind: StmtKind::Call(call),
                    ..
                } if call.kind != CallKind::Syscall => {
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
                    if let Some((target, _)) = value(&self.known, target, image, &self.rules) {
                        stmts[index] = Stmt {
                            at: *at,
                            kind: StmtKind::Br {
                                target: image.code_address(target),
                            },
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
    let holds = Held::before_calls(program, summaries, convention, blocks, extra_targets);
    // Only a format, the slot a call goes through and further arguments ask for constants.
    let asks: Vec<bool> = blocks
        .iter()
        .map(|block| {
            let last = last_through(block);
            let mut settled = Settled::new(image, rules);
            block.stmts.iter().enumerate().any(|(position, stmt)| {
                let formatted = stmt.call().is_some_and(|call| {
                    call.args.is_none()
                        && (matches!(call.through, Some(Expr::Reg { index, .. })
                            if settled.may_hold_slot(index))
                            || variadic_prototype(image, stmt, None).is_some()
                            || super::messages::with_format(image, call).is_some())
                });
                if Some(position) < last {
                    settled.pass(stmt);
                }
                formatted || takes_further(image, summaries, stmt)
            })
        })
        .collect();
    let counts = counts_floats_in(convention);
    let handed = Handed::new(program, blocks);
    let mut calls = Vec::new();
    if let Some(holds) = &holds {
        settle_arguments(summaries, holds, &handed, counts, &asks, &mut calls);
    }
    let begins = if asks.contains(&true) {
        super::constants::entries_with_cases(image, blocks, extra_targets, rules)
    } else {
        FxHashMap::default()
    };
    // A number is no format, though a text may lie there in an object file.
    let address = |(value, origin)| Expr::literal(value, origin).place();
    for (index, block) in blocks.iter().enumerate().filter(|(index, _)| asks[*index]) {
        let mut known = begins.get(&block.start).cloned().unwrap_or_default();
        // The slots whose words registers were loaded from, where the
        // address is known: a call through one reaches what the slot holds.
        let mut loaded = FxHashMap::<RegisterIndex, Expr>::default();
        let mut held = holds.as_ref().map(|holds| holds.entries[index]);
        let mut stored = Stored::new(image.isa);
        let mut literals = FxHashMap::<RegisterIndex, u64>::default();
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let Some(call) = stmt.call() {
                let through = match &call.through {
                    Some(Expr::Reg { index, .. }) => loaded.get(index).cloned(),
                    _ => None,
                };
                let mut call = stmt.clone();
                variadic_call_lifted(image, &mut call, through.as_ref(), |expr| {
                    super::constants::value(&known, expr, image, rules).map(|(value, _)| value)
                });
                if let Some(held) = &held {
                    let constant = |expr: &Expr| match expr {
                        Expr::Reg { index, .. } => {
                            let value = known.registers.get(index).copied().and_then(address);
                            value.or_else(|| literals.get(index).copied())
                        }
                        _ => stored.value(expr),
                    };
                    drop_unset(summaries, &mut call, held, &handed);
                    count_further(summaries, &mut call, held, &handed, constant);
                }
                calls.push(((index, position), call));
            }
            if let Some(held) = &mut held {
                held.pass(stmt, counts, program, summaries);
            }
            note_loaded(&mut loaded, stmt, |_, expr| {
                super::constants::value(&known, expr, image, rules).map(|(value, _)| value)
            });
            stored.pass(stmt, |expr| {
                super::constants::value(&known, expr, image, rules).and_then(address)
            });
            let literal = match &stmt.kind {
                StmtKind::Assign { dest, value } => literal(image, value, |addr| {
                    super::constants::value(&known, addr, image, rules).map(|(value, _)| value)
                })
                .map(|address| (dest.index, address)),
                _ => None,
            };
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                literals.remove(&register);
            });
            literals.extend(literal);
            apply(&mut known, stmt, image, rules);
        }
    }
    place(blocks, calls);
}

/// The addresses that the calls in `blocks` pass as the arguments `asked` names of one, each
/// with what `asked` gives for it.
pub(crate) fn passed_constants<T>(
    image: &Image,
    blocks: &[vlk_ir::ir::Block],
    targets: &rustc_hash::FxHashSet<u64>,
    asked: impl Fn(&Stmt) -> Vec<(Expr, T)>,
) -> Vec<(u64, T)> {
    let rules = Rules::default();
    let entries = super::constants::entries(image, blocks, targets, &rules);
    let address = |(value, origin)| Expr::literal(value, origin).place();
    let mut found = Vec::new();
    for block in blocks {
        let mut known = entries.get(&block.start).cloned().unwrap_or_default();
        let mut stored = Stored::new(image.isa);
        for stmt in &block.stmts {
            for (argument, given) in asked(stmt) {
                let value = match &argument {
                    Expr::Reg { index, .. } => {
                        known.registers.get(index).copied().and_then(address)
                    }
                    _ => stored.value(&argument),
                };
                found.extend(value.map(|value| (value, given)));
            }
            stored.pass(stmt, |expr| {
                super::constants::value(&known, expr, image, &rules).and_then(address)
            });
            apply(&mut known, stmt, image, &rules);
        }
    }
    found
}

/// What a block stores on the stack for the next call. Places count from where the stack
/// pointer was as the block began.
pub(super) struct Stored {
    /// The registers that point to the stack.
    pointers: FxHashMap<RegisterIndex, i64>,
    /// Where each value stored ends, and which it is if it is a constant that nothing stored
    /// over.
    values: FxHashMap<i64, (i64, Option<u64>)>,
}

impl Stored {
    pub(super) fn new(isa: Isa) -> Self {
        Self {
            pointers: [(vlk_arch::arch::stack_pointer(isa), 0)]
                .into_iter()
                .collect(),
            values: FxHashMap::default(),
        }
    }

    /// What the block stored at `place`, none where it stored nothing there.
    pub(super) fn at(&self, place: i64) -> Option<Option<u64>> {
        if let Some((_, value)) = self.values.get(&place) {
            return Some(*value);
        }
        let mut values = self.values.iter();
        let within = values.any(|(start, (end, _))| *start < place && place < *end);
        within.then_some(None)
    }

    pub(super) fn place(&self, addr: &Expr) -> Option<i64> {
        match low_word(addr) {
            Expr::Reg { index, .. } => self.pointers.get(index).copied(),
            Expr::Bin { op, lhs, rhs, .. } => {
                let Expr::Const(offset, _) = **rhs else {
                    return None;
                };
                let base = self.place(lhs)?;
                match op {
                    BinOp::Add => Some(base.wrapping_add(offset as i64)),
                    BinOp::Sub => Some(base.wrapping_sub(offset as i64)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn value(&self, expr: &Expr) -> Option<u64> {
        let Expr::Load { addr, .. } = expr else {
            return None;
        };
        self.at(self.place(addr)?)?
    }

    pub(super) fn pass(&mut self, stmt: &Stmt, value: impl Fn(&Expr) -> Option<u64>) {
        let pointer = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => self.place(value).map(|at| (dest.index, at)),
            _ => None,
        };
        match &stmt.kind {
            StmtKind::Store {
                addr,
                value: stored,
                width,
                ..
            } => {
                if let Some(place) = self.place(addr) {
                    let mut end = place.saturating_add(i64::from(*width));
                    for (other, (other_end, held)) in &mut self.values {
                        if *other < end && place < *other_end {
                            *held = None;
                        }
                    }
                    if let Some((before, _)) = self.values.get(&place) {
                        end = end.max(*before);
                    }
                    self.values.insert(place, (end, value(stored)));
                }
            }
            StmtKind::Call(_) => self.values.clear(),
            _ => {}
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            self.pointers.remove(&register);
        });
        self.pointers.extend(pointer);
    }
}

/// The address that code loads from beside itself, before a relocation moves both.
fn literal(image: &Image, loaded: &Expr, constant: impl Fn(&Expr) -> Option<u64>) -> Option<u64> {
    let Expr::Load { addr, width, .. } = low_word(loaded) else {
        return None;
    };
    if *width != vlk_arch::arch::pointer_bytes(image.isa) {
        return None;
    }
    let slot = constant(addr).filter(|slot| image.is_code(*slot))?;
    match image.read_pointer(slot)? {
        vlk_loader::loader::Pointer::Address(address) => Some(address),
        vlk_loader::loader::Pointer::Import { .. } => None,
    }
}

/// Calls to stand in the place of those at their blocks and positions.
type Placed = Vec<((usize, usize), Stmt)>;

fn place(blocks: &mut [vlk_ir::ir::Block], calls: Placed) {
    for ((block, position), call) in calls {
        blocks[block].stmts[position] = call;
    }
}

/// What a block itself settles of the registers it writes, whatever the blocks before it
/// leave known.
struct Settled<'a> {
    rules: &'a Rules,
    /// Whether what a load gives is never known.
    opaque: bool,
    /// Those that hold what no constants tell.
    unknown: Registers,
    /// Those loaded from an address that constants may tell.
    slots: Registers,
}

impl<'a> Settled<'a> {
    fn new(image: &Image, rules: &'a Rules) -> Self {
        Self {
            rules,
            opaque: !rules.folds && image.guards.is_empty(),
            unknown: Registers::default(),
            slots: Registers::default(),
        }
    }

    /// Whether constants from the blocks before may tell what `expr` is.
    fn may_know(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Reg { index, .. } => !self.unknown.contains(*index),
            Expr::Load { .. } => !self.opaque,
            Expr::SignExtend { value, .. } => self.may_know(value),
            Expr::Bin { lhs, rhs, .. } => self.may_know(lhs) && self.may_know(rhs),
            _ => true,
        }
    }

    /// Whether `register` may hold what a slot at a known address does.
    fn may_hold_slot(&self, register: RegisterIndex) -> bool {
        register >= Registers::LIMIT || self.slots.contains(register)
    }

    fn pass(&mut self, stmt: &Stmt) {
        let assigned = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let slot = matches!(value, Expr::Load { addr, .. } if self.may_know(addr));
                let unknown = !self.rules.fixed.contains(&dest.index) && !self.may_know(value);
                Some((dest.index, slot, unknown))
            }
            _ => None,
        };
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            self.unknown.remove(register);
            self.slots.remove(register);
        });
        if let Some((register, slot, unknown)) = assigned {
            if slot {
                self.slots.insert(register);
            }
            if unknown {
                self.unknown.insert(register);
            }
        }
    }
}

/// Where the last call through a pointer is, past which nobody asks what [`Settled`] holds.
fn last_through(block: &vlk_ir::ir::Block) -> Option<usize> {
    let through = |stmt: &Stmt| stmt.call().is_some_and(|call| call.through.is_some());
    block.stmts.iter().rposition(through)
}

/// Whether constants from the blocks before may complete otherwise a call that [`Calls`]
/// left in `blocks` as it is, under rules that do not fold.
pub(super) fn may_be_settled(image: &Image, blocks: &[vlk_ir::ir::Block], rules: &Rules) -> bool {
    let mut through = false;
    let mut system = false;
    for block in blocks {
        let last = last_through(block);
        let mut settled = Settled::new(image, rules);
        for (position, stmt) in block.stmts.iter().enumerate() {
            match stmt.call() {
                Some(call) if call.kind == CallKind::Syscall => {
                    system |= call.convention.stack_arguments().is_some();
                }
                Some(Call {
                    target: None,
                    through: Some(pointer),
                    ..
                }) => {
                    if settled.may_know(pointer) {
                        return true;
                    }
                    through = true;
                }
                _ => {}
            }
            if Some(position) < last {
                settled.pass(stmt);
            }
        }
    }
    through && system
}

/// Notes in `loaded` the slot at a known address that `stmt` loads a register from.
fn note_loaded(
    loaded: &mut FxHashMap<RegisterIndex, Expr>,
    stmt: &Stmt,
    value: impl Fn(&FxHashMap<RegisterIndex, Expr>, &Expr) -> Option<u64>,
) {
    let address = match &stmt.kind {
        StmtKind::Assign {
            value: Expr::Load { addr, .. },
            ..
        } => value(loaded, addr),
        _ => None,
    };
    vlk_ir::ir::visit::for_each_write(stmt, |register| {
        loaded.remove(&register);
    });
    if let StmtKind::Assign {
        dest,
        value: Expr::Load { width, signed, .. },
        ..
    } = &stmt.kind
        && let Some(address) = address
    {
        loaded.insert(
            dest.index,
            Expr::Load {
                addr: Box::new(Expr::address(address)),
                width: *width,
                signed: *signed,
            },
        );
    }
}

/// What a call through a slot that tells where a thread-local variable is changes and,
/// where no name of a function gives them, its arguments.
struct ThreadLocalCall {
    clobbers: Registers,
    args: Option<Vec<Expr>>,
}

/// The call through `slot` where the loader puts the function there that tells where a
/// thread-local variable is: compilers rely on it keeping the other registers.
fn thread_local_call(image: &Image, slot: &Expr) -> Option<ThreadLocalCall> {
    use vlk_arch::arch::{RETURN, pointer_bytes, riscv64};
    let descriptor = matches!(slot, Expr::Load { addr, .. }
        if matches!(**addr, Expr::Const(at, _) if image.thread_descriptors.contains(&at)));
    if !descriptor
        && !vlk_prototypes::prototypes::import_name(image, slot)
            .is_some_and(is_thread_local_function)
    {
        return None;
    }
    let apple = image.format == Format::MachO;
    let (taken, changed) = match image.isa {
        Isa::AArch64 if apple => (RETURN, vec![RETURN, 16, 17, 30]),
        Isa::AArch64 => (RETURN, vec![RETURN, 30]),
        Isa::RiscV32 | Isa::RiscV64 => {
            let link = riscv64::slot(5);
            (RETURN, link.into_iter().chain([RETURN]).collect())
        }
        Isa::X86_64 if apple => (Convention::SysV.arguments()[0], vec![RETURN]),
        Isa::X86_64 | Isa::I386 => (RETURN, vec![RETURN]),
        _ => return None,
    };
    Some(ThreadLocalCall {
        clobbers: changed.into_iter().collect(),
        args: descriptor.then(|| vec![Expr::reg(taken, pointer_bytes(image.isa) * 8)]),
    })
}

/// The address `expr` holds where it was loaded from an entry of the global offset table.
fn entry_loaded(
    image: &Image,
    loaded: &FxHashMap<RegisterIndex, Expr>,
    expr: &Expr,
) -> Option<u64> {
    let Expr::Reg { index, .. } = expr else {
        return None;
    };
    let Expr::Load {
        addr,
        width,
        signed,
    } = loaded.get(index)?
    else {
        return None;
    };
    match crate::lift::constant_data::fixed_load(image, addr, *width, *signed)? {
        Expr::Const(address, _) => Some(address),
        _ => None,
    }
}

fn is_thread_local_function(name: &str) -> bool {
    name.trim_start_matches('_') == "tlv_bootstrap"
}

/// Tells the calls that say where a thread-local variable is what they change. The
/// address of a later variable may be in a register that an earlier such call keeps.
pub(super) fn keep_registers_over_thread_locals(
    image: &Image,
    rules: &Rules,
    extra_targets: &rustc_hash::FxHashSet<u64>,
    blocks: &mut [vlk_ir::ir::Block],
) {
    let through_slot = |stmt: &Stmt| {
        matches!(
            stmt.call(),
            Some(Call {
                through: Some(Expr::Reg { .. } | Expr::Load { .. }),
                clobbers: None,
                ..
            })
        )
    };
    let functions = || {
        image.format == Format::MachO
            && image
                .imports
                .values()
                .any(|name| is_thread_local_function(name))
    };
    if !blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(through_slot)
        || image.thread_descriptors.is_empty() && !functions()
    {
        return;
    }
    loop {
        let begins = super::constants::entries(image, blocks, extra_targets, rules);
        let mut found = false;
        for block in blocks.iter_mut() {
            let mut known = begins.get(&block.start).cloned().unwrap_or_default();
            let mut loaded = FxHashMap::default();
            for stmt in &mut block.stmts {
                let value = |loaded: &FxHashMap<RegisterIndex, Expr>, expr: &Expr| {
                    super::constants::value(&known, expr, image, rules)
                        .map(|(value, _)| value)
                        .or_else(|| entry_loaded(image, loaded, expr))
                };
                if let Some(Call {
                    through: Some(through),
                    clobbers: clobbers @ None,
                    convention,
                    args,
                    floats_named,
                    outputs,
                    ..
                }) = stmt.call_mut()
                {
                    let slot = match through {
                        Expr::Reg { index, .. } => loaded.get(index).cloned(),
                        Expr::Load {
                            addr,
                            width,
                            signed,
                        } => value(&loaded, addr).map(|address| Expr::Load {
                            addr: Box::new(Expr::address(address)),
                            width: *width,
                            signed: *signed,
                        }),
                        _ => None,
                    };
                    if let Some(call) = slot.and_then(|slot| thread_local_call(image, &slot)) {
                        *clobbers = Some(call.clobbers);
                        if call.args.is_some() {
                            *args = call.args;
                            *floats_named = true;
                        }
                        *outputs =
                            vlk_ir::ir::fallback_call_outputs(*convention, image.isa, *clobbers);
                        found = true;
                    }
                }
                note_loaded(&mut loaded, stmt, value);
                apply(&mut known, stmt, image, rules);
            }
        }
        if !found {
            return;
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
    /// Those of them that hold a constant.
    constant: Registers,
    /// Still what the function was entered with.
    entered: Registers,
    /// Those of them known to be the function's own parameters.
    own: Registers,
    /// Those of these declared as single floats, which leave the upper half open.
    singles: Registers,
    /// The low byte of the register [`counts_floats_in`] names.
    count: Option<u8>,
    /// What a call left changed, with no result there.
    lost: Registers,
}

/// Where a call of a variadic function tells how many floating-point registers it
/// passes: System V x86-64 calls count them in al, and 32-bit `PowerPC` calls set
/// condition bit 6 where they pass any.
pub(crate) fn counts_floats_in(convention: Convention) -> Option<RegisterIndex> {
    match convention {
        Convention::SysV => Some(vlk_arch::arch::RETURN),
        Convention::PowerPc => Some(vlk_arch::arch::powerpc::condition(6)),
        _ => None,
    }
}

/// The low byte of `value`, where it is known: a write of the byte alone
/// keeps the bits above it.
pub(crate) fn low_byte(value: &Expr) -> Option<u8> {
    match value {
        Expr::Const(value, _) => Some(*value as u8),
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } => Some(low_byte(lhs)? | low_byte(rhs)?),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => match (low_byte(lhs), low_byte(rhs)) {
            (Some(0), _) | (_, Some(0)) => Some(0),
            (lhs, rhs) => Some(lhs? & rhs?),
        },
        _ => None,
    }
}

/// The register with the first part of the address `addr`, where the load adds the rest: a
/// constant there is nothing a call could take.
pub(crate) fn first_part(addr: &Expr) -> Option<RegisterIndex> {
    match addr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, .. }, Expr::Const(offset, _)) if *offset != 0 => Some(*index),
            _ => None,
        },
        _ => None,
    }
}

/// The registers that may hold a result of `call`.
fn results_of(image: &Image, summaries: Summaries<'_>, call: &Call) -> Registers {
    let returned = call.target.map(|target| {
        vlk_loader::loader::dwarf::function_types(image, target)
            .and_then(|types| {
                types
                    .ret
                    .as_ref()
                    .map(crate::conventions::declared::of_type)
            })
            .unwrap_or_else(|| summaries(target).returned)
    });
    let count = match returned.unwrap_or_default() {
        Returned::Never | Returned::Nothing => 0,
        Returned::Pointer | Returned::Integer(..=4) => 1,
        Returned::Integer(_) | Returned::Unknown => call.outputs.len(),
    };
    let results = call.outputs.iter().take(count);
    results.map(|output| output.register).collect()
}

/// What the blocks start with.
struct Holds {
    entries: Vec<Held>,
    /// Whether each has a call whose arguments that settles.
    settles: Vec<bool>,
}

impl Held {
    /// What it and `other` hold alike.
    fn join(self, other: Self) -> Self {
        Self {
            written: self.written.intersection(other.written),
            set: self.set.intersection(other.set),
            constant: self.constant.intersection(other.constant),
            entered: self.entered.intersection(other.entered),
            own: Registers::default(),
            singles: Registers::default(),
            count: self.count.filter(|count| other.count == Some(*count)),
            lost: self.lost.intersection(other.lost),
        }
    }

    fn pass(
        &mut self,
        stmt: &Stmt,
        counts: Option<RegisterIndex>,
        program: &vlk_program::program::Program,
        summaries: Summaries<'_>,
    ) {
        if let Some(call) = stmt.call().filter(|call| call.kind != CallKind::Syscall) {
            let changed = call.convention.clobbered_by(call.clobbers);
            let results = results_of(program.image(), summaries, call);
            *self = Self {
                lost: self.lost.union(changed).difference(results),
                ..Self::default()
            };
            return;
        }
        let mut read = rustc_hash::FxHashSet::default();
        for operand in stmt.operands() {
            if !vlk_ir::ir::visit::reads_any(operand, |register| self.set.contains(register)) {
                continue;
            }
            vlk_ir::ir::visit::collect_used(operand, &mut read);
            read.extend(
                vlk_ir::ir::visit::loads(operand)
                    .into_iter()
                    .filter_map(|(addr, _)| first_part(addr))
                    .filter(|register| self.constant.contains(*register)),
            );
        }
        for register in read {
            self.set.remove(register);
        }
        let counted = match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if Some(dest.index) == counts => low_byte(value),
            _ => None,
        };
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            self.written.insert(register);
            self.set.insert(register);
            self.constant.remove(register);
            self.entered.remove(register);
            self.own.remove(register);
            self.lost.remove(register);
            if Some(register) == counts {
                self.count = counted;
            }
        });
        if let StmtKind::Assign {
            dest,
            value: Expr::Const(..),
        } = &stmt.kind
        {
            self.constant.insert(dest.index);
        }
    }

    /// What each block starts with, where a call to a function that takes further
    /// arguments is not counted yet or one passes an argument that is not read.
    fn before_calls(
        program: &vlk_program::program::Program,
        summaries: Summaries<'_>,
        convention: Convention,
        blocks: &[vlk_ir::ir::Block],
        extra_targets: &rustc_hash::FxHashSet<u64>,
    ) -> Option<Holds> {
        let image = program.image();
        let settles = |stmt: &Stmt| {
            takes_further(image, summaries, stmt)
                || unread_arguments(image, summaries, stmt).next().is_some()
        };
        let settles: Vec<bool> = blocks
            .iter()
            .map(|block| block.stmts.iter().any(settles))
            .collect();
        settles.contains(&true).then(|| Holds {
            entries: Self::at_entries(program, summaries, convention, blocks, extra_targets),
            settles,
        })
    }

    /// What each block starts with. A block no path reaches holds nothing. The jumps to those
    /// at `extra_targets` that are no landing pads do not show where they lead.
    fn at_entries(
        program: &vlk_program::program::Program,
        summaries: Summaries<'_>,
        convention: Convention,
        blocks: &[vlk_ir::ir::Block],
        extra_targets: &rustc_hash::FxHashSet<u64>,
    ) -> Vec<Self> {
        use vlk_ir::ir::cfg;
        let counts = counts_floats_in(convention);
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
            |held: &mut Self, _, stmt| held.pass(stmt, counts, program, summaries),
            |known, other| cfg::replace(known, known.join(*other)),
        );
        let pads = &program.image().landing_pads;
        let graph = cfg::Cfg::normal(blocks);
        let mut entries = cfg::forward(&mut analysis, blocks, &graph, [(0, entered)]);
        let is_case = |block: &vlk_ir::ir::Block| {
            extra_targets.contains(&block.start) && !pads.contains_key(&block.start)
        };
        let cases: Vec<usize> = (0..blocks.len())
            .filter(|index| is_case(&blocks[*index]))
            .collect();
        let mut jumped = None;
        while !cases.is_empty() {
            let left = (blocks.iter().zip(&entries))
                .filter(|(block, _)| {
                    matches!(block.stmts.last(), Some(stmt) if matches!(stmt.kind, StmtKind::BrIndirect { .. }))
                })
                .filter_map(|(block, held)| {
                    let mut held = (*held)?;
                    for stmt in &block.stmts {
                        held.pass(stmt, counts, program, summaries);
                    }
                    Some(held)
                })
                .reduce(Self::join);
            if left == jumped {
                break;
            }
            jumped = left;
            let starts = cases.iter().filter_map(|case| Some((*case, left?)));
            let starts = starts.chain([(0, entered)]);
            entries = cfg::forward(&mut analysis, blocks, &graph, starts);
        }
        let mut entries: Vec<Self> = (entries.into_iter())
            .map(Option::unwrap_or_default)
            .collect();
        let own = own_arguments(program, summaries, convention, blocks, &entries);
        let singles = crate::lift::convention::declared_singles(program, blocks[0].start);
        for held in &mut entries {
            held.own = own.intersection(held.entered);
            held.singles = singles;
        }
        entries
    }
}

/// Whether the arguments of the call `stmt` are still to be counted.
fn takes_further(image: &Image, summaries: Summaries<'_>, stmt: &Stmt) -> bool {
    matches!(stmt.call(), Some(Call { args: None, .. }))
        && crate::lift::called(image, stmt)
            .and_then(|callee| summaries(callee).arguments)
            .is_some_and(|arguments| arguments.counted_by_call())
}

/// Settles the arguments of the calls that became calls to functions of the program
/// after the blocks were lifted: counts them by the formats their own blocks set, and
/// drops those that are neither read nor set.
pub(crate) fn count_further_arguments(
    program: &vlk_program::program::Program,
    summaries: Summaries<'_>,
    convention: Convention,
    blocks: &mut [vlk_ir::ir::Block],
) {
    let holds = Held::before_calls(program, summaries, convention, blocks, &Default::default());
    if let Some(holds) = holds {
        let handed = Handed::new(program, blocks);
        let counts = counts_floats_in(convention);
        let mut calls = Vec::new();
        settle_arguments(summaries, &holds, &handed, counts, &[], &mut calls);
        place(blocks, calls);
    }
}

/// The same for the blocks of `handed` that `apart` does not name, into `calls`.
fn settle_arguments(
    summaries: Summaries<'_>,
    holds: &Holds,
    handed: &Handed<'_>,
    counts: Option<RegisterIndex>,
    apart: &[bool],
    calls: &mut Placed,
) {
    for (index, block) in handed.blocks.iter().enumerate() {
        if !holds.settles[index] || apart.get(index) == Some(&true) {
            continue;
        }
        let mut held = holds.entries[index];
        let mut constants = FxHashMap::<RegisterIndex, u64>::default();
        let mut stored = Stored::new(handed.program.image().isa);
        for (position, stmt) in block.stmts.iter().enumerate() {
            if stmt.call().is_some() {
                let mut call = stmt.clone();
                drop_unset(summaries, &mut call, &held, handed);
                count_further(summaries, &mut call, &held, handed, |expr| match expr {
                    Expr::Reg { index, .. } => constants.get(index).copied(),
                    _ => stored.value(expr),
                });
                calls.push(((index, position), call));
            }
            held.pass(stmt, counts, handed.program, summaries);
            stored.pass(stmt, |expr| match expr {
                Expr::Const(..) => expr.place(),
                Expr::Reg { index, .. } => constants.get(index).copied(),
                _ => None,
            });
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                constants.remove(&register);
            });
            if let StmtKind::Assign { dest, value } = &stmt.kind
                && let Some(place) = value.place()
            {
                constants.insert(dest.index, place);
            }
        }
    }
}

/// An argument the callee takes and does not read.
pub(crate) struct Unread {
    position: usize,
    pub(crate) register: RegisterIndex,
    /// Whether the callee's declaration names it.
    declared: bool,
    /// Whether it is a float of single precision.
    single: bool,
}

/// The arguments of `call` that its callee takes and does not read.
pub(crate) fn unread_arguments<'a>(
    image: &'a Image,
    summaries: Summaries<'_>,
    call: &'a Stmt,
) -> impl Iterator<Item = Unread> + 'a {
    let found = match &call.kind {
        StmtKind::Call(call)
            if let Call {
                target: Some(target),
                convention,
                args: Some(args),
                ..
            } = &**call
                && !named_variadic(image, *target) =>
        {
            summaries(*target).arguments.and_then(|taken| {
                let read = taken.read?;
                let declared = taken.source == Source::Declared;
                let places = [convention.arguments(), convention.float_arguments()];
                Some(
                    args.iter()
                        .enumerate()
                        .filter_map(move |(position, arg)| match arg {
                            Expr::Reg { index, .. }
                                if places.iter().any(|registers| registers.contains(index))
                                    && !read.contains(*index)
                                    && taken.registers().any(|register| register == *index) =>
                            {
                                Some(Unread {
                                    position,
                                    register: *index,
                                    declared,
                                    single: taken.singles().any(|single| single == *index),
                                })
                            }
                            _ => None,
                        }),
                )
            })
        }
        _ => None,
    };
    found.into_iter().flatten()
}

/// Passes 0 for each argument that the callee of `call` does not read, where its register
/// is not set for the call and holds no parameter that the function hands on: a compiler
/// need not set it for a callee it knows. Where another call sets it, the compiler did not
/// leave it out, and what the function was entered with is handed on. The helpers of Go take
/// their arguments in registers of their own choice, and a register between them holds none.
fn drop_unset(summaries: Summaries<'_>, call: &mut Stmt, held: &Held, handed: &Handed<'_>) {
    let callee = call
        .call()
        .filter(|call| !call.convention.go_registers())
        .and_then(|call| call.target);
    let set_elsewhere =
        |register| callee.is_some_and(|callee| handed.program.set_by_some_caller(callee, register));
    let passed = |argument: &Unread| {
        let register = argument.register;
        held.set.contains(register)
            || (argument.declared && held.written.contains(register))
            || (held.entered.contains(register)
                && (argument.single || !held.singles.contains(register))
                && (handed.parameter(register, held))
                    .unwrap_or_else(|| !argument.declared && set_elsewhere(register)))
    };
    let unset: Vec<usize> = unread_arguments(handed.program.image(), summaries, call)
        .filter(|argument| !passed(argument))
        .map(|argument| argument.position)
        .collect();
    if let Some(Call {
        args: Some(args), ..
    }) = call.call_mut()
    {
        for position in unset {
            args[position] = Expr::number(0);
        }
    }
}

/// The argument registers of the function's own parameters: up to the last
/// one its declaration names or its code uses as it was entered with. Storing
/// the last of them all is no use alone: that saves the arguments of a list, or
/// only aligns the stack.
fn own_arguments(
    program: &vlk_program::program::Program,
    summaries: Summaries<'_>,
    convention: Convention,
    blocks: &[vlk_ir::ir::Block],
    entries: &[Held],
) -> Registers {
    let image = program.image();
    let mut own = program
        .declared_registers(blocks[0].start)
        .unwrap_or_default();
    let mut stored = Registers::default();
    for (block, held) in blocks.iter().zip(entries) {
        let mut held = *held;
        for stmt in &block.stmts {
            if held.entered.is_empty() {
                break;
            }
            let mut read = Registers::default();
            for operand in stmt.operands() {
                vlk_ir::ir::visit::for_each_expr_read(operand, &mut |register| {
                    read.insert(register);
                });
            }
            let mut read = read.intersection(held.entered);
            if let StmtKind::Store {
                value: Expr::Reg { index, .. },
                addr,
                ..
            } = &stmt.kind
                && read.contains(*index)
                && !vlk_ir::ir::visit::reads_register(addr, *index)
            {
                stored.insert(*index);
                read.remove(*index);
            }
            if !read.is_empty() {
                for argument in unread_arguments(image, summaries, stmt) {
                    read.remove(argument.register);
                }
                own = own.union(read);
            }
            held.pass(stmt, None, program, summaries);
        }
    }
    let registers = convention.arguments();
    let stored = stored.difference(own);
    own = own.union(match registers.last() {
        Some(last) if stored.contains(*last) => {
            let parameters = program.register_parameters(blocks[0].start, blocks);
            let known = parameters.iter().filter(|(_, parameter)| **parameter);
            let known: Registers = known.map(|(register, _)| *register).collect();
            stored.intersection(known)
        }
        _ => stored,
    });
    let count = registers
        .iter()
        .rposition(|register| own.contains(*register))
        .map_or(0, |last| last + 1);
    let floats = convention.float_arguments().iter();
    let floats = floats.filter(|register| own.contains(**register));
    registers[..count].iter().chain(floats).copied().collect()
}

/// Which registers a call hands the parameters of its function on in, where it sets none.
struct Handed<'a> {
    program: &'a vlk_program::program::Program,
    blocks: &'a [vlk_ir::ir::Block],
    parameters: std::cell::OnceCell<FxHashMap<RegisterIndex, bool>>,
    set_for_calls: std::cell::RefCell<FxHashMap<Option<u64>, Option<[Registers; 2]>>>,
}

impl<'a> Handed<'a> {
    fn new(program: &'a vlk_program::program::Program, blocks: &'a [vlk_ir::ir::Block]) -> Self {
        Self {
            program,
            blocks,
            parameters: std::cell::OnceCell::new(),
            set_for_calls: std::cell::RefCell::default(),
        }
    }

    /// Whether `register`, still as the function was entered, holds a parameter of it,
    /// where its declaration, its code or the calls of it tell.
    fn parameter(&self, register: RegisterIndex, held: &Held) -> Option<bool> {
        if held.own.contains(register) {
            return Some(true);
        }
        let parameters = self.parameters.get_or_init(|| {
            self.program
                .register_parameters(self.blocks[0].start, self.blocks)
        });
        parameters.get(&register).copied()
    }

    /// The other argument registers that the instruction writes which last writes `register`
    /// before the call at `at`, on the one way there.
    fn beside(&self, register: RegisterIndex, at: Option<u64>) -> Vec<RegisterIndex> {
        use vlk_ir::ir::visit::{statement_writes, statement_writes_register};
        let call = |stmt: &Stmt| stmt.at == at && stmt.call().is_some();
        let found = (self.blocks.iter().enumerate())
            .find_map(|(index, block)| Some((index, block.stmts.iter().position(call)?)));
        let Some((mut index, mut end)) = found else {
            return Vec::new();
        };
        let cfg = vlk_ir::ir::cfg::Cfg::normal(self.blocks);
        for _ in 0..self.blocks.len() {
            let before = &self.blocks[index].stmts[..end];
            let writes = |stmt: &&Stmt| statement_writes_register(stmt, register);
            if let Some(write) = before.iter().rfind(writes) {
                let convention = crate::lift::convention_of(self.program, self.blocks[0].start);
                let argument = |other: &RegisterIndex| {
                    *other != register
                        && (convention.arguments().contains(other)
                            || convention.float_arguments().contains(other))
                };
                let same = before.iter().filter(|stmt| stmt.at == write.at);
                return same.flat_map(statement_writes).filter(argument).collect();
            }
            let [only] = cfg.predecessors[index][..] else {
                break;
            };
            index = only;
            end = self.blocks[only].stmts.len();
        }
        Vec::new()
    }

    /// The argument registers that the code writes for its call of `callee` at `at` alone, and
    /// those it writes for the call but uses besides.
    fn set_for_call(&self, callee: u64, at: Option<u64>) -> Option<[Registers; 2]> {
        let mut known = self.set_for_calls.borrow_mut();
        *known
            .entry(at)
            .or_insert_with(|| (self.program).set_for_call(self.blocks[0].start, callee, at))
    }

    /// How many of `registers` a call hands on: up to the last known parameter, or
    /// `all` that may be one where none is known. Also whether no later one may be a
    /// parameter.
    fn count(&self, registers: &[RegisterIndex], held: &Held, all: bool) -> (usize, bool) {
        let states: Vec<Option<bool>> = registers
            .iter()
            .take_while(|register| held.entered.contains(**register))
            .map(|register| self.parameter(*register, held))
            .take_while(|parameter| *parameter != Some(false))
            .collect();
        let known = states
            .iter()
            .rposition(Option::is_some)
            .map_or(0, |last| last + 1);
        let count = if known == 0 && all {
            states.len()
        } else {
            known
        };
        (count, known == states.len())
    }
}

/// How many places for integers the arguments `taken` take under a convention that has one
/// for a float as well.
pub(crate) fn places_taken(
    taken: &vlk_program::program::Arguments,
    convention: Convention,
) -> usize {
    if convention != Convention::O32 {
        return taken.values.len();
    }
    taken.pieces().fold(0, |words, piece| {
        let size = (piece.bytes as usize).div_ceil(4);
        words.next_multiple_of(size) + size
    })
}

/// Gives a call to a function of the program that takes further arguments
/// those its caller passes: what the last named one asks for, where it is a
/// constant format that covers every argument register the caller sets, or
/// the registers up to the last one set.
///
/// A register is set for the call where it is written after the call before
/// and nothing else reads that value. One before it that is not set is passed
/// too: it holds a parameter of the caller already, or is left out before a
/// value of two registers, as [`FurtherWords`] tells. A caller that sets none of
/// the further ones may pass on its own parameters, as [`Handed`] tells.
fn count_further(
    summaries: Summaries<'_>,
    call: &mut Stmt,
    held: &Held,
    handed: &Handed<'_>,
    constant: impl Fn(&Expr) -> Option<u64>,
) {
    let image = handed.program.image();
    let Some(target) = crate::lift::called(image, call) else {
        return;
    };
    let at = call.at;
    let Some(Call {
        kind,
        convention,
        args: args @ None,
        floats_named,
        undecided,
        formatted,
        ..
    }) = call.call_mut()
    else {
        return;
    };
    let registers = convention.arguments();
    let summary = summaries(target);
    let address = result_address(*convention, &summary);
    let Some(taken) = summary
        .arguments
        .filter(|arguments| arguments.counted_by_call())
    else {
        return;
    };
    if registers.is_empty() {
        return;
    }
    let named = taken.counted(*convention);
    let last_set = |registers: &[RegisterIndex]| {
        registers
            .iter()
            .rposition(|register| held.set.contains(*register))
            .map_or(0, |last| last + 1)
    };
    // What the calls of an import show is the least it takes; one that sets
    // more tells its own count.
    let import = match image.functions.get(&target) {
        Some(function) => function.is_import_stub(),
        None => image.imports.contains_key(&target),
    };
    if import {
        let own = handed.program.passed_of(at);
        let paired = handed.program.passes_pairs(at);
        let taken = own.cloned().unwrap_or(taken);
        let named = taken.counted(*convention);
        let float_registers = convention.float_arguments();
        let floats = taken.count_in(float_registers);
        // An ARM call takes its floats from the declaration its import gets.
        if taken
            .registers()
            .any(|register| !registers.contains(&register) && !float_registers.contains(&register))
        {
            return;
        }
        let by_position =
            convention.counts_floats_with_integers() || *convention == Convention::O32;
        if by_position && floats != 0 {
            let mut passed: Vec<RegisterIndex> = taken.registers().collect();
            if taken.further.is_some_and(|further| further.integers) {
                let from = places_taken(&taken, *convention);
                let last = last_set(registers);
                passed.extend(registers.get(from..last).unwrap_or_default());
            }
            // Win64 and the PowerPC ELF v2 ABI pass a float that no prototype names in the
            // integer register of its position too.
            let twin = |register| {
                let position = registers.iter().position(|known| *known == register);
                matches!(convention, Convention::Win64 | Convention::Elfv2)
                    && position
                        .and_then(|at| passed.get(at))
                        .is_some_and(|register| float_registers.contains(register))
            };
            if held.set.iter().all(|register| {
                passed.contains(&register)
                    || twin(register)
                    || !registers.contains(&register) && !float_registers.contains(&register)
            }) {
                let word = vlk_arch::arch::pointer_bits(image.isa);
                let width = |register| {
                    if registers.contains(&register) {
                        word
                    } else {
                        64
                    }
                };
                *args = Some(
                    passed
                        .into_iter()
                        .map(|register| Expr::reg(register, width(register)))
                        .collect(),
                );
                *floats_named = true;
            }
        } else if last_set(registers) <= named || floats != 0 || paired {
            let known = handed.program.integers_at(at);
            let count = named.max(known.unwrap_or_else(|| last_set(registers)));
            *args = arguments(*kind, *convention, image.isa, Some(count), 0);
            let known = taken.further.is_none_or(|further| !further.floats);
            let floats = known.then_some(floats);
            *floats_named = append_float_arguments(args, *convention, floats);
            if let Some(args) = args {
                args.extend(address);
            }
        }
        handed.program.join_doubles(call);
        return;
    }
    let named_floats = taken.count_in(convention.float_arguments());
    if named + named_floats == 0 {
        return;
    }
    let last_named = named
        .checked_sub(1)
        .and_then(|last| match registers.get(last) {
            Some(register) => Some(Expr::reg(*register, 64)),
            None => {
                let words = (last - registers.len()) as i64;
                let word = i64::from(vlk_arch::arch::pointer_bytes(image.isa));
                stack_argument(*kind, *convention, image.isa, words * word)
            }
        });
    let format = last_named
        .and_then(|last| constant(&last))
        .and_then(|address| format_string(image, address))
        .filter(|format| format.contains('%') || is_text(format));
    if let Some(format) = format {
        let mut params = vec![CType::pointer_to(CType::Void); named];
        params.resize(named + named_floats, CType::Named("double".into()));
        let prototype = vlk_prototypes::prototypes::Prototype {
            params,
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
        // A text that asks for nothing may be no format.
        let asks = placed
            .as_ref()
            .is_some_and(|placed| placed.len() > named + named_floats);
        // A value on the stack follows the last register, passed or skipped to align the value.
        let filled = convention.splits_wide_arguments()
            && passed.contains(&vlk_arch::arch::stack_pointer(image.isa));
        // A register skipped to align a value of two passes nothing, whatever is left in it, and
        // neither does one past them that the code writes for something else as well, or only with
        // one it needs.
        let within = |registers: &[RegisterIndex]| {
            let last = (registers.iter()).rposition(|register| passed.contains(register));
            let further = registers.get(last.map_or(0, |last| last + 1)..);
            let written = std::cell::LazyCell::new(|| {
                let [alone, besides] = handed.set_for_call(target, at)?;
                let set = alone.iter().chain(besides.iter().filter(|_| !asks));
                Some(set.collect::<Registers>())
            });
            (further.into_iter().flatten()).all(|register| {
                !held.set.contains(*register)
                    || written.as_ref().is_some_and(|written| {
                        !written.contains(*register)
                            || (handed.beside(*register, at).iter())
                                .any(|other| passed.contains(other) || !written.contains(*other))
                    })
            })
        };
        if let Some(placed) = placed
            && (filled || within(registers))
            && within(convention.float_arguments())
        {
            *args = Some(placed.into_iter().chain(address).collect());
            *floats_named = names_floats(*convention);
            *formatted = true;
            return;
        }
    }
    let aligned = convention.splits_wide_arguments() && !convention.apcs(image.float_abi);
    let words = FurtherWords::of(registers, named, held, aligned);
    let further = if convention.further_on_stack() {
        &[]
    } else {
        registers.get(named..words.end).unwrap_or_default()
    };
    let set = last_set(further);
    // Nothing tells whether a parameter still in the next register is passed on.
    let in_place = |register: &RegisterIndex| {
        held.entered.contains(*register) && handed.parameter(*register, held) == Some(true)
    };
    // Nor one that the code uses for something else as well.
    let besides = |register: &RegisterIndex| {
        held.written.contains(*register) && !held.set.contains(*register)
    };
    let open = |register: &RegisterIndex| in_place(register) || besides(register);
    *undecided |= words.open || set != 0 && further.get(set).is_some_and(open);
    let mut hand_on = |registers: &[RegisterIndex], all: bool| {
        let (count, certain) = handed.count(registers, held, all);
        *undecided |= !certain;
        count
    };
    let count = match set {
        0 => {
            let last_named = named.checked_sub(1).and_then(|last| registers.get(last));
            let untouched = last_named.is_some_and(|last| held.entered.contains(*last));
            hand_on(further, untouched)
        }
        set => set,
    };
    let stacked = named.saturating_sub(registers.len());
    let high_first = crate::conventions::words::high_first(image);
    *args = arguments(*kind, *convention, image.isa, Some(named + count), stacked)
        .map(|args| words.join(args, high_first));
    if convention.counts_floats_apart() {
        let first = named.min(registers.len());
        let listed = args.as_ref().map_or(0, Vec::len);
        let registers = convention.float_arguments();
        let floats = match (*convention, held.count, last_set(registers)) {
            _ if taken.further.is_some_and(|further| !further.floats) => 0,
            (Convention::SysV, Some(count), _) => usize::from(count),
            (_, Some(0), _) => 0,
            // At least one is passed, set here or not.
            (_, Some(_), set) => set.max(1),
            (_, None, 0) => hand_on(registers, true),
            (_, None, set) => set,
        };
        *floats_named = append_float_arguments(args, *convention, Some(floats.max(named_floats)));
        // Those it names come before any further argument and any on the stack.
        if let Some(args) = args {
            args[first..listed + named_floats].rotate_right(named_floats);
        }
    }
    if let Some(args) = args {
        args.extend(address);
    }
}

/// The registers past the first `named` where a call lists further arguments.
struct FurtherWords {
    /// Where they end: every path to a call sets what it passes, so that nothing comes after a
    /// register another call left changed.
    end: usize,
    /// Those left out before a value of two registers, which starts at an even one: a bit each.
    skipped: u16,
    /// Whether one that is not set for the call alone may be left out so as well, or be passed
    /// as the last.
    open: bool,
}

impl FurtherWords {
    fn of(registers: &[RegisterIndex], named: usize, held: &Held, aligned: bool) -> Self {
        let mut words = Self {
            end: named,
            skipped: 0,
            open: false,
        };
        while let Some(register) = registers.get(words.end) {
            let pair = registers.get(words.end + 1..words.end + 3);
            let before_pair = aligned
                && !words.end.is_multiple_of(2)
                && pair.is_some_and(|pair| pair.iter().all(|word| held.set.contains(*word)));
            if !held.lost.contains(*register) {
                words.open |= before_pair && !held.set.contains(*register);
                words.end += 1;
            } else if before_pair {
                words.skipped |= 1 << words.end;
                words.end += 3;
            } else {
                let is = |set: Registers| move |word: &RegisterIndex| set.contains(*word);
                let cut = registers[words.end..].iter().any(is(held.set));
                let last = registers[named..words.end].last();
                words.open |= cut && last.is_some_and(is(held.written.difference(held.set)));
                break;
            }
        }
        words
    }

    /// Joins the registers of `args` that hold one value, and drops those left out before it.
    fn join(&self, args: Vec<Expr>, high_first: bool) -> Vec<Expr> {
        let mut words = args.into_iter().enumerate();
        let mut joined = Vec::new();
        while let Some((word, value)) = words.next() {
            if self.skipped >> word & 1 == 0 {
                joined.push(value);
            } else if let (Some((_, first)), Some((_, second))) = (words.next(), words.next()) {
                let [low, high] = if high_first {
                    [second, first]
                } else {
                    [first, second]
                };
                joined.push(crate::conventions::words::join(low, high));
            }
        }
        joined
    }
}

/// Whether the arguments a format places name the float registers among
/// them.
fn names_floats(convention: Convention) -> bool {
    !convention.splits_wide_arguments() || !convention.unnamed_floats_take_integer_places()
}

/// The prototype of the library function `call` makes, where it reads a format or finds
/// every further argument on the stack. `through` is the slot the register it calls through
/// was loaded from, where that is known.
pub(super) fn variadic_prototype(
    image: &Image,
    call: &Stmt,
    through: Option<&Expr>,
) -> Option<&'static vlk_prototypes::prototypes::Prototype> {
    let call = call.call()?;
    let through = through.or(call.through.as_ref());
    vlk_prototypes::prototypes::called_name(image, call.target, through)
        .and_then(|name| vlk_prototypes::prototypes::for_image(name, image))
        .filter(|prototype| {
            let on_stack =
                || call.convention.further_on_stack() && !call.convention.arguments().is_empty();
            prototype.format.is_some() || prototype.variadic && on_stack()
        })
}

/// The arguments of a call to a library function that reads a format the
/// code holds as a constant. Only the format tells where the unnamed ones
/// are: on the stack, in vector registers or in pairs of registers, which
/// a call that names no arguments does not read. Of a function without a format
/// the named ones are known where the others are all on the stack.
fn variadic_call_lifted(
    image: &Image,
    call: &mut Stmt,
    through: Option<&Expr>,
    value: impl Fn(&Expr) -> Option<u64>,
) {
    let message = call
        .call()
        .and_then(|call| super::messages::with_format(image, call));
    let prototype = (message.as_ref()).or_else(|| variadic_prototype(image, call, through));
    let Some(prototype) = prototype else {
        return;
    };
    let Some(Call {
        kind,
        convention,
        args: args @ None,
        floats_named,
        formatted,
        ..
    }) = call.call_mut()
    else {
        return;
    };
    if prototype.format.is_none() {
        if *kind != CallKind::Tail {
            *args = arguments(*kind, *convention, image.isa, Some(prototype.fixed()), 0);
            *floats_named = args.is_some();
        }
        return;
    }
    let Some(format) = prototype
        .format
        .and_then(|format| convention.arguments().get(format))
        .and_then(|register| value(&Expr::reg(*register, 64)))
        .and_then(|address| format_string(image, address))
    else {
        return;
    };
    *args = format_call_arguments(image, *kind, *convention, prototype, &format);
    *formatted = args.is_some();
    *floats_named = args.is_some() && names_floats(*convention);
}

/// Whether `string` is text and not what an argument that is no address leads to.
fn is_text(string: &str) -> bool {
    // The first of these starts the level of a message of the Linux kernel.
    let odd = |one: char| one < ' ' && !matches!(one, '\x01' | '\x07'..='\r' | '\x1b');
    !string.is_empty() && !string.contains(odd)
}

/// The format string at `address`.
pub(crate) fn format_string(image: &Image, address: u64) -> Option<String> {
    if let Some((_, text)) = image.constant_string(address) {
        return Some(text);
    }
    // Its conversions are ASCII, whatever encoding the text between them has.
    Some(String::from_utf8_lossy(image.c_string(address, 0x1000)?).into_owned())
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
    variadic_arguments(
        image.isa,
        kind,
        image.abi(convention),
        &prototype.params,
        &unnamed,
    )
}

/// The address a call of the function of `summary` passes for a result in memory, after
/// the arguments, where no argument register holds it.
pub(crate) fn result_address(convention: Convention, summary: &Summary) -> Option<Expr> {
    let register = convention.indirect_result()?;
    summary.indirect_result.then(|| Expr::reg(register, 64))
}

/// Takes what [`result_address`] gave from the registers in `args`.
pub(crate) fn take_result_address(convention: Convention, args: &mut Vec<Expr>) -> Option<Expr> {
    let register = convention.indirect_result()?;
    args.pop_if(|arg| matches!(arg, Expr::Reg { index, .. } if *index == register))
}

pub(crate) fn arguments(
    kind: CallKind,
    convention: Convention,
    isa: vlk_base::target::Isa,
    count: Option<usize>,
    stack: usize,
) -> Option<Vec<Expr>> {
    let count = count?;
    kind.push_bytes(isa, convention)?;
    let word = i64::from(vlk_arch::arch::pointer_bytes(isa));
    let stack = if isa == Isa::I386 {
        stack.max(count.saturating_sub(convention.arguments().len()))
    } else {
        stack
    };
    let mut args: Vec<Expr> = convention.arguments()[..count.min(convention.arguments().len())]
        .iter()
        .map(|register| Expr::reg(*register, vlk_arch::arch::pointer_bits(isa)))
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

/// The arguments a call of a function that takes `taken` passes, in the order of its
/// values, and at least `words` words on the stack.
fn passed(
    kind: CallKind,
    image: &Image,
    convention: Convention,
    taken: &Arguments,
    words: usize,
) -> Option<Vec<Expr>> {
    let isa = image.isa;
    kind.push_bytes(isa, convention)?;
    let word = vlk_arch::arch::pointer_bytes(isa);
    // The callee may read only the low bytes of a slot. Go's assembly ABI packs its
    // arguments; elsewhere a caller passes at least an `int`.
    let least = if convention.go_assembly() { 1 } else { 4 };
    let begin = convention.stack_arguments();
    let mut args = Vec::new();
    // Where the registers past those for integers begin.
    let mut others = None;
    for value in &taken.values {
        if taken.source == Source::Declared && !value.aggregate && value.size > 8 {
            args.push(passed_value(isa, kind, image.abi(convention), value)?);
            continue;
        }
        let Passing::Direct(pieces) = &value.passing else {
            return None;
        };
        for piece in pieces {
            match (piece.location, begin) {
                (AbiLocation::Register(register), _) => {
                    let integer = convention.arguments().contains(&register);
                    let float = piece.class == Some(RegisterClass::Simd);
                    if !integer {
                        others.get_or_insert(args.len());
                    }
                    args.push(Expr::reg(register, if float { 64 } else { word * 8 }));
                }
                (AbiLocation::Stack(offset), Some(begin)) => {
                    let mut argument = stack_argument(kind, convention, isa, offset - begin)?;
                    if let Expr::Load { width, .. } = &mut argument {
                        *width = (piece.bytes as u8).max(least);
                    }
                    args.push(argument);
                }
                (AbiLocation::Stack(_), None) => {}
            }
        }
    }
    if begin.is_some() {
        let known = taken.stack(convention).count();
        let further = (known..words)
            .map(|slot| stack_argument(kind, convention, isa, slot as i64 * i64::from(word)))
            .collect::<Option<Vec<_>>>()?;
        let at = others.unwrap_or(args.len());
        args.splice(at..at, further);
    }
    Some(args)
}

/// The word `offset` bytes into the arguments a call passes on the stack.
pub(crate) fn stack_argument(
    kind: CallKind,
    convention: Convention,
    isa: Isa,
    offset: i64,
) -> Option<Expr> {
    let offset = kind.stack_offset(
        isa,
        convention,
        convention.stack_arguments()?.checked_add(offset)?,
    )?;
    Some(Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(isa), 64),
            Expr::number(offset as u64),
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
    let named = named.iter().map(|ty| {
        crate::conventions::words::scalar_layout(ty, word).unwrap_or_else(|| integer(word))
    });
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
                abi.long_double()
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
pub(crate) fn passed_value(isa: Isa, kind: CallKind, abi: Abi, value: &ValueAbi) -> Option<Expr> {
    let word = vlk_arch::arch::pointer_bytes(isa);
    let load = |offset: i64| {
        Some(Expr::Load {
            addr: Box::new(Expr::bin(
                BinOp::Add,
                Expr::reg(vlk_arch::arch::stack_pointer(isa), 64),
                Expr::number(kind.stack_offset(isa, abi.convention, offset)? as u64),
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
        match (
            piece.copy.map_or(piece.location, |(place, _)| place),
            piece.class,
        ) {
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
    // The x87 format fills ten bytes: the rest is padding the callee ignores.
    let x87 = value.size > 8 && matches!(isa, Isa::I386 | Isa::X86_64);
    if x87 {
        parts.truncate(10_usize.div_ceil(usize::from(word)));
    }
    let mut halves: Vec<Expr> = if word == 4 {
        let join = |words: &[Expr]| match words {
            [high, low] if abi.big_endian => {
                crate::conventions::words::join(low.clone(), high.clone())
            }
            [low, high] => crate::conventions::words::join(low.clone(), high.clone()),
            words => words[0].clone(),
        };
        parts.chunks(2).map(join).collect()
    } else {
        parts
    };
    if value.size <= 8 {
        return halves.pop();
    }
    if x87 && let Some(Expr::Load { width, .. }) = halves.get_mut(1) {
        *width = 2;
    }
    Some(Expr::apply(vlk_ir::ir::Operation::LongDouble, halves))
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

/// A call to `target` from the function at `caller`, which calls a target
/// it does not know with its own language's convention. A variadic library
/// function's arguments are left to the analysis, which counts them from
/// its format string or from the registers set before the call.
pub(crate) fn call(
    kind: CallKind,
    program: &vlk_program::program::Program,
    summaries: Summaries<'_>,
    target: Option<u64>,
    caller: u64,
) -> Stmt {
    let image = program.image();
    if let Some(module) = &image.wasm {
        let ty = target
            .and_then(|target| module.type_at(target))
            .cloned()
            .unwrap_or_default();
        let clobbers = target.and_then(|target| summaries(target).clobbers);
        return super::wasm::call(kind, target, None, &ty, clobbers);
    }
    let convention = match target {
        Some(target) => crate::lift::convention_of(program, target),
        None => crate::lift::language_convention(image, caller),
    };
    if let Some(registers) = (target.filter(|_| convention.go_write_barrier()))
        .and_then(|target| crate::lift::write_barrier_arguments(image, target))
    {
        // One that takes the pointer to write returns no buffer.
        let clobbers = (registers.len() == 2).then(|| {
            let mut clobbers = convention.clobbered();
            for result in convention.results() {
                clobbers.remove(*result);
            }
            clobbers
        });
        return Stmt {
            at: None,
            kind: StmtKind::Call(Box::new(Call {
                target,
                args: Some(
                    registers
                        .iter()
                        .map(|register| Expr::reg(*register, 64))
                        .collect(),
                ),
                outputs: vlk_ir::ir::fallback_call_outputs(convention, image.isa, clobbers),
                clobbers,
                ..Call::new(kind, convention)
            })),
        };
    }
    let variadic = target.is_some_and(|target| named_variadic(image, target));
    let known = target.filter(|_| !variadic).map(summaries);
    // The callee's code shows how many arguments it names, not how many a
    // call passes.
    let taken = known
        .as_ref()
        .and_then(|summary| summary.arguments.as_deref())
        .filter(|arguments| !arguments.counted_by_call());
    let cleanup_slots = if convention == Convention::Stdcall {
        target
            .and_then(|target| crate::lift::callee_cleanup(program, target))
            .filter(|bytes| bytes.is_multiple_of(4))
            .map(|bytes| usize::from(bytes / 4))
    } else {
        None
    };
    let mut args = match (taken, cleanup_slots) {
        (Some(taken), slots) => passed(kind, image, convention, taken, slots.unwrap_or(0)),
        (None, slots) => arguments(kind, convention, image.isa, slots, 0),
    };
    let floats_named = args.is_some() && taken.is_some();
    if let (Some(summary), Some(args)) = (&known, &mut args) {
        args.extend(result_address(convention, summary));
    }
    let mut clobbers = known.as_ref().and_then(|summary| summary.clobbers);
    // Results on the stack come through registers the callee itself may not write.
    if let (true, Some(clobbers), Some(summary)) = (convention.go_assembly(), &mut clobbers, &known)
    {
        let results = summary.stack_results.iter().zip(convention.results());
        for (_, register) in results.take_while(|((_, width), _)| *width != 0) {
            clobbers.insert(*register);
        }
    }
    let mut outputs = vlk_ir::ir::fallback_call_outputs(convention, image.isa, clobbers);
    // What a function leaves in a register it should have kept, as one that switches
    // Go's goroutine does, its callers go on with.
    let kept = |register: &RegisterIndex| !convention.clobbered().contains(*register);
    let changed = clobbers.iter().flat_map(|clobbers| clobbers.iter());
    outputs.extend(changed.filter(kept).map(|register| CallOutput {
        register,
        dest: RegRef {
            index: register,
            width: vlk_arch::arch::register_bits(image.isa, register),
        },
    }));
    let argument_bytes = target
        .filter(|_| convention.go_assembly())
        .and_then(|target| {
            let stated = image.go_argument_sizes.get(&target).copied();
            stated.or_else(|| known.as_ref()?.stack_bytes)
        });
    let mut call = Stmt::from(Call {
        target,
        args,
        floats_named,
        undecided: known.as_ref().is_some_and(|summary| {
            let taken = summary.arguments.as_ref();
            summary.first_unsettled && taken.is_none_or(|taken| taken.values.is_empty())
        }),
        outputs,
        clobbers,
        argument_bytes,
        ..Call::new(kind, convention)
    });
    leave_float(&mut call, image.isa, known.as_ref());
    call
}

/// The function a pointer in data names, for a call or jump through it:
/// `call [slot]`, where the slot holds a known function's address and neither the
/// program nor its loader writes another there.
pub(crate) fn pointer_target(image: &Image, through: &Expr) -> Option<u64> {
    let slot = vlk_prototypes::prototypes::pointer_slot(image.isa, through)?;
    let section = image.section_at(slot)?;
    if section.executable
        || !section.read_only
        || image.imports.contains_key(&slot)
        || image.guard_at(slot).is_some()
    {
        return None;
    }
    let word = vlk_arch::arch::pointer_bytes(image.isa);
    let target = image.value(image.read_vaddr(slot, u64::from(word))?);
    image.functions.contains_key(&target).then_some(target)
}

pub(crate) fn import_called(
    image: &Image,
    through: &Expr,
) -> Option<vlk_program::program::Summary> {
    vlk_prototypes::prototypes::import_name(image, through)
        .map(|name| crate::conventions::named::import(image, name))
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
    let taken = summary
        .as_ref()
        .and_then(|summary| summary.arguments.as_deref());
    let args = taken.and_then(|taken| passed(kind, image, convention, taken, 0));
    let floats_named = args.is_some()
        && taken.is_some_and(|taken| taken.count_in(convention.float_arguments()) != 0);
    let (clobbers, descriptor) = thread_local_call(image, &through)
        .map_or((None, None), |call| (Some(call.clobbers), call.args));
    let floats_named = floats_named || descriptor.is_some();
    let mut call = Stmt::from(Call {
        through: Some(through),
        args: descriptor.or(args),
        floats_named,
        outputs: vlk_ir::ir::fallback_call_outputs(convention, image.isa, clobbers),
        clobbers,
        ..Call::new(kind, convention)
    });
    leave_float(&mut call, image.isa, summary.as_ref());
    call
}

/// Makes what the callee returns on the x87 stack a result of `call`.
fn leave_float(call: &mut Stmt, isa: Isa, summary: Option<&vlk_program::program::Summary>) {
    match summary.map_or(0, |summary| summary.float_return) {
        EXTENDED_BYTES => leave_extended(call),
        bytes @ (4 | 8) if isa == Isa::I386 => {
            let StmtKind::Call(call) = &mut call.kind else {
                return;
            };
            if let Some(clobbers) = &mut call.clobbers {
                clobbers.insert(X87_RESULT);
            }
            call.outputs.push(CallOutput {
                register: X87_RESULT,
                dest: RegRef {
                    index: X87_RESULT,
                    width: bytes * 8,
                },
            });
        }
        _ => {}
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
    target: u64,
    caller: u64,
    at: Option<u64>,
) -> Vec<Stmt> {
    let target = program.image().reached(target);
    if let Some(stub) = program.image().argument_stubs.get(&target) {
        return super::argument_stubs::tail(program, stub, at);
    }
    let call = call(CallKind::Tail, program, summaries, Some(target), caller);
    let mut stmts = vec![call.with_origin(at)];
    if summaries(target).noreturn {
        stmts.push(Stmt::trap());
    } else {
        stmts.extend(widened_result(&stmts[0]));
        stmts.push(Stmt::ret(returned(program.image().isa)));
    }
    stmts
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
