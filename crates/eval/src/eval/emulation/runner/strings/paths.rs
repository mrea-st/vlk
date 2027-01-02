//! How a search for strings goes on where the program's state is unknown.

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_analysis::analysis::summary::named_noreturn;
use vlk_ir::ir::{Call, MachineAccess, RegRef, Stmt, StmtKind, cfg};
use vlk_program::program::Code;
use vlk_types::types::{CType, CallKind};

use super::super::{Runner, Stop};
use super::{Fact, MAX_BUFFER_BYTES, MemoryByte, SET};
use crate::eval::registers::RegisterFile;

/// How many levels of calls are looked into for whether a function returns.
const CALLS_FOLLOWED: u8 = 4;

/// How often each side of the branches on unknown values was taken, over all runs.
#[derive(Default)]
pub(super) struct Choices {
    taken: FxHashMap<u64, Vec<u32>>,
    new: bool,
}

impl Choices {
    /// Whether another run may reach code that no run has reached; asked once after each.
    pub(super) fn again(&mut self) -> bool {
        std::mem::take(&mut self.new) && self.taken.values().any(|sides| sides.contains(&0))
    }
}

/// The state before a call, for one that cannot be followed.
pub(in super::super) struct Before {
    registers: RegisterFile<u64>,
    facts: RegisterFile<Fact>,
    origins: RegisterFile<u8>,
    first_write: usize,
    address: u64,
    next: Option<u64>,
}

impl Runner<'_> {
    /// Whether the function whose strings are searched runs, not one that it calls.
    pub(in super::super) fn is_searched(&self) -> bool {
        self.recovery.as_ref().is_some_and(|r| r.depth == 0)
    }

    /// The side to take of a branch with `sides` on an unknown value.
    pub(in super::super) fn choose(&mut self, sides: usize) -> Option<usize> {
        let recovery = self.recovery.as_mut().filter(|r| r.depth == 0)?;
        let taken = recovery.choices.taken.entry(self.address);
        let taken = taken.or_insert_with(|| vec![0; sides]);
        let side = (0..taken.len()).min_by_key(|&side| taken[side])?;
        recovery.choices.new |= taken[side] == 0;
        taken[side] += 1;
        Some(side)
    }

    pub(in super::super) fn before_call(&self) -> Option<Before> {
        let recovery = self.recovery.as_ref().filter(|r| r.depth == 0)?;
        Some(Before {
            registers: self.machine.registers.clone(),
            facts: self.facts.clone(),
            origins: recovery.registers.clone(),
            first_write: recovery.writes.len(),
            address: self.address,
            next: self.next,
        })
    }

    /// Goes on after a call that cannot be followed: what it returns and what it may have
    /// written is unknown.
    pub(in super::super) fn pass_over(&mut self, before: Before, call: &Call) -> Result<(), Stop> {
        self.machine.registers = before.registers;
        self.facts = before.facts;
        (self.address, self.next) = (before.address, before.next);
        let _ = self.memory_error();
        let recovery = self.recovery.as_mut().expect("automatic execution state");
        recovery.registers = before.origins;
        recovery.depth = 0;
        let target = self.call_target(call.target, call.through.as_ref()).ok();
        if target.is_some_and(|target| self.never_returns(target, CALLS_FOLLOWED)) {
            return Err(Stop::Exit);
        }
        let recovery = self.recovery.as_mut().expect("automatic execution state");
        let writes = recovery.writes.split_off(before.first_write);
        for write in writes.iter().rev() {
            match write.byte {
                Some(byte) => _ = recovery.memory.insert(write.at, byte),
                None => recovery.memory.remove(write.at),
            }
            match write.held {
                Some(held) => _ = self.machine.memory.insert(write.at, held),
                None => self.machine.memory.remove(write.at),
            }
        }
        let stack = self
            .machine
            .register(vlk_arch::arch::stack_pointer(self.program.image().isa));
        for write in writes {
            if write.at >= stack || !self.on_stack(write.at) {
                self.forget(write.at, 1);
            }
        }
        if call.kind != CallKind::Syscall {
            self.forget_arguments(call, target);
        }
        self.external_result(call.convention, None);
        for output in &call.outputs {
            self.assign_fact(output.dest, Fact::TOP);
            self.forget_origin(output.dest);
        }
        Ok(())
    }

    /// Whether the function at `target` never returns, as its name tells or its code, with
    /// what that calls followed through so many `levels` of calls.
    fn never_returns(&mut self, target: u64, levels: u8) -> bool {
        let image = self.program.image();
        let target = image.code_address(image.reached(target));
        if named_noreturn(self.program, target).noreturn {
            return true;
        }
        if levels == 0 || image.imports.contains_key(&target) || !image.is_code(target) {
            return false;
        }
        let known = &self.program.facts().never_return;
        known.get((target, levels)).unwrap_or_else(|| {
            let code = self.lift(target, false);
            let found = code.is_ok_and(|lifted| !self.returns(&lifted.code, levels - 1));
            known.insert((target, levels), found);
            found
        })
    }

    /// Whether some path through `code` ends in a return or where it is not known to go on.
    fn returns(&mut self, code: &Code, levels: u8) -> bool {
        let mut seen = FxHashSet::default();
        let mut open = vec![(0, 0)];
        // The functions called, each with where the code goes on once it returns. They are
        // looked into only where no path without them returns.
        let mut calls = Vec::new();
        loop {
            let (index, start) = match (open.pop(), calls.pop()) {
                (Some(place), call) => {
                    calls.extend(call);
                    place
                }
                (None, Some((target, _))) if self.never_returns(target, levels) => continue,
                (None, Some((_, Some(place)))) => place,
                (None, Some((_, None))) => return true,
                (None, None) => return false,
            };
            if start == 0 && !seen.insert(index) {
                continue;
            }
            let Some(block) = code.blocks.get(index) else {
                return true;
            };
            let mut runs_on = true;
            for (at, stmt) in block.stmts.iter().enumerate().skip(start) {
                for &target in stmt.targets() {
                    match code.block_at(target) {
                        Some(index) => open.push((index, 0)),
                        None => calls.push((target, None)),
                    }
                }
                match &stmt.kind {
                    StmtKind::Ret { .. }
                    | StmtKind::BrIndirect { .. }
                    | StmtKind::ExceptionReturn => return true,
                    StmtKind::Call(call) => {
                        let tail = call.kind == CallKind::Tail;
                        match call.target {
                            Some(target) => {
                                calls.push((target, (!tail).then_some((index, at + 1))))
                            }
                            None if tail => return true,
                            None => continue,
                        }
                        runs_on = false;
                    }
                    _ => runs_on = cfg::runs_on(Some(stmt)),
                }
                if !runs_on {
                    break;
                }
            }
            if runs_on {
                open.push((index + 1, 0));
            }
        }
    }

    /// Goes on after a machine instruction on unknown values, or one that has no model.
    pub(in super::super) fn lose_results(
        &mut self,
        stmt: &Stmt,
        outputs: &[RegRef],
    ) -> Result<(), Stop> {
        let _ = self.memory_error();
        match stmt.machine_access() {
            MachineAccess::None => {}
            MachineAccess::Known(accessed) => {
                let address = stmt.machine_memory().map(|(address, _)| self.eval(address));
                if let Some(Ok(address)) = address
                    && accessed.writes
                {
                    self.forget(address, accessed.bytes.into());
                }
            }
            _ => return Err(Stop::Error("unknown memory access".to_owned())),
        }
        for &output in outputs {
            self.assign_fact(output, Fact::TOP);
            self.forget_origin(output);
        }
        Ok(())
    }

    fn forget_origin(&mut self, register: RegRef) {
        if let Some(recovery) = &mut self.recovery {
            recovery.registers.remove(register.index);
        }
    }

    /// Makes the memory unknown that the function called can reach through its arguments.
    fn forget_arguments(&mut self, call: &Call, target: Option<u64>) {
        let image = self.program.image();
        let prototype = target
            .and_then(|target| image.imports.get(&target))
            .and_then(|name| vlk_prototypes::prototypes::for_image(name, image));
        let registers = call.convention.arguments().len();
        let count = match prototype {
            Some(prototype) if !prototype.scans => prototype.params.len(),
            _ if registers == 0 => 4,
            _ => registers,
        };
        let arguments = self.known_arguments(count.min(8), call.convention, call.kind);
        for (index, pointer) in arguments.iter().enumerate() {
            let declared = prototype.and_then(|prototype| prototype.params.get(index));
            if declared.is_some_and(|ty| !matches!(ty, CType::Pointer(to) if !to.is_const())) {
                continue;
            }
            let recovery = self.recovery.as_ref().expect("automatic execution state");
            let register = call.convention.arguments().get(index);
            if register.is_some_and(|&register| {
                let origin = recovery.registers.get(register).unwrap_or(0);
                declared.is_none() && origin & SET == 0
            }) {
                continue;
            }
            let Some(pointer) = pointer.filter(|pointer| self.is_buffer_pointer(*pointer)) else {
                continue;
            };
            let size = arguments.get(index + 1).copied().flatten();
            let size = size.filter(|size| (1..=MAX_BUFFER_BYTES).contains(size));
            self.forget(pointer, size.unwrap_or(MAX_BUFFER_BYTES));
        }
    }

    fn forget(&mut self, start: u64, size: u64) {
        let isa = self.program.image().isa;
        let end = start.saturating_add(size);
        let loaded = self.program.image().section_at(start);
        if loaded.is_some_and(|section| section.read_only) {
            return;
        }
        let end = if self.on_stack(start) {
            end.min(crate::eval::entry_stack(isa))
        } else if let Some(section) = loaded {
            end.min(section.vaddr + section.size)
        } else {
            end.min(self.heap.next)
        };
        let recovery = self.recovery.as_mut().expect("automatic execution state");
        self.machine.memory.remove_range(start..end);
        recovery.memory.remove_range(start..end);
        // Elsewhere nothing is known of a byte that was not written.
        if loaded.is_some() {
            let unknown = vec![MemoryByte::default(); end.saturating_sub(start) as usize];
            recovery.memory.insert_all(start, &unknown);
        }
    }
}
