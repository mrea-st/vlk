use super::{Evaluation, Failure, State, Stop, Term};
use crate::eval::library::{self, Hook};
use crate::symbolic::invalid;
use std::rc::Rc;
use vlk_ir::ir::Expr;
use vlk_smt::smt;
use vlk_types::types::Convention;

impl State {
    pub(super) fn argument(
        &self,
        binary: &dyn crate::emulation::Executable,
        convention: Convention,
        index: usize,
    ) -> Evaluation<Term> {
        let index = index
            + usize::from(matches!(
                convention,
                Convention::SyscallX86
                    | Convention::SyscallI386
                    | Convention::SyscallArm
                    | Convention::SyscallRiscv
                    | Convention::SyscallMips
                    | Convention::SyscallMips64
                    | Convention::SyscallPowerPc
                    | Convention::SyscallPowerPc64
            ));
        if let Some(&register) = convention.arguments().get(index) {
            return Ok(self.read_register(register)?);
        }
        let Some(base) = convention.stack_arguments() else {
            return Err(invalid("unsupported hook argument convention").into());
        };
        let Some(offset) = self
            .model_call_kind
            .stack_offset(self.isa, convention, base)
        else {
            return Err(invalid("invalid hook stack argument offset").into());
        };
        let stack = self.resolve(self.read_register(vlk_arch::arch::stack_pointer(self.isa))?)?;
        let width = vlk_arch::arch::pointer_bytes(self.isa);
        let address = super::super::emulation::stack_argument_address(
            stack.checked_add_signed(offset),
            (index - convention.arguments().len()) as u64,
            width,
        );
        let Some(address) = address else {
            return Err(invalid("hook argument address overflows").into());
        };
        self.eval(
            binary,
            &Expr::Load {
                addr: Box::new(Expr::Const(address)),
                width,
                signed: false,
            },
        )
    }

    pub(super) fn tick(&mut self) -> Evaluation<()> {
        if self.steps >= self.options.step_limit {
            return Err(Failure::Stop(Stop::StepBudget));
        }
        self.steps += 1;
        Ok(())
    }

    pub(super) fn byte(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        base: u64,
        offset: usize,
    ) -> Evaluation<Term> {
        self.tick()?;
        let Some(address) = base.checked_add(offset as u64) else {
            return Err(invalid("libc memory address overflows").into());
        };
        let mut bytes = self.read_memory(binary, address, 1)?;
        Ok(bytes.remove(0))
    }

    /// Whether `condition` holds on this path. Where both answers are
    /// possible, the path that takes `first` is searched first.
    pub(super) fn decide(&self, condition: &str, first: bool) -> Evaluation<bool> {
        let term = self.bind(boolean_value(condition))?;
        let mut possible = Vec::new();
        for answer in [first, !first] {
            let value = u64::from(answer);
            if self.possible(&format!("(= {} {})", term.text, smt::constant(value)))? {
                possible.push(value);
            }
        }
        if let [value] = possible[..] {
            return Ok(value != 0);
        }
        Err(Failure::Address(term, possible, false))
    }

    pub(super) fn model_bound(&self) -> usize {
        // Every loop also charges the per-path statement budget.
        self.options
            .stdin
            .saturating_add(
                self.input_files
                    .values()
                    .fold(0usize, |count, bytes| count.saturating_add(bytes.len())),
            )
            .saturating_add(self.input_memory.len())
            .saturating_add(self.options.argv.iter().sum::<usize>())
            .clamp(4096, 65536)
    }

    pub(super) fn libc(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        name: &str,
        convention: Convention,
    ) -> Evaluation<Term> {
        let unsupported = || invalid(format!("unsupported symbolic import: {name}")).into();
        let hook = library::find(name).ok_or_else(unsupported)?;
        match hook {
            Hook::StackCheckFail => Err(invalid("stack check failed").into()),
            Hook::ErrnoLocation => Ok(Term::constant(self.errno_address(binary)?)),
            Hook::Exit => {
                if library::has_exit_handlers(binary.image()) {
                    return Err(invalid("exit handlers are unsupported").into());
                }
                self.files.flush(0).map_err(invalid)?;
                self.stop = Some(Stop::Exit);
                Ok(Term::constant(0))
            }
            Hook::Random => self.random_next(),
            Hook::Seed => self.seed(binary, convention),
            _ => self
                .library(binary, hook, convention)?
                .ok_or_else(unsupported),
        }
    }

    pub(super) fn errno_address(
        &self,
        binary: &dyn crate::emulation::Executable,
    ) -> Evaluation<u64> {
        let memory = self.mapped_memory(binary.image());
        memory
            .tls_base
            .checked_add(0x100)
            .ok_or_else(|| invalid("errno address overflows").into())
    }
}

impl State {
    pub(super) fn initialize_streams(
        &mut self,
        binary: &dyn crate::emulation::Executable,
    ) -> vlk_base::error::Result<()> {
        let width = vlk_arch::arch::pointer_bytes(self.isa);
        let memory = self.mapped_memory(binary.image());
        self.heap_next = memory.heap_base;
        for &address in self.memory.keys() {
            if (memory.heap_base..memory.heap_base.saturating_add(crate::emulation::HEAP_SIZE))
                .contains(&address)
            {
                self.heap_next = self.heap_next.max(address.saturating_add(1));
            }
        }
        for (index, name) in ["stdin", "stdout", "stderr"].into_iter().enumerate() {
            let imports: Vec<u64> = binary
                .image()
                .imports
                .iter()
                .filter(|(_, symbol)| {
                    symbol.trim_start_matches('_').split('@').next() == Some(name)
                })
                .map(|(&slot, _)| slot)
                .collect();
            let objects: Vec<u64> = binary
                .image()
                .data_symbols
                .iter()
                .filter(|(_, symbol)| {
                    symbol.trim_start_matches('_').split('@').next() == Some(name)
                })
                .map(|(&slot, _)| slot)
                .collect();
            if imports.is_empty() && objects.is_empty() {
                continue;
            }
            let token = self.take_heap(binary.image(), 32, 1)?;
            self.standard_streams[index] = token;
            let object = token + 8;
            self.store(binary.image(), object, &Term::constant(token), width)?;
            for slot in imports {
                if !memory.check(slot, u64::from(width), false) {
                    return Err(invalid("invalid stream import slot"));
                }
                for (offset, byte) in object
                    .to_le_bytes()
                    .into_iter()
                    .take(width as usize)
                    .enumerate()
                {
                    Rc::make_mut(&mut self.memory)
                        .insert(slot + offset as u64, Term::constant(u64::from(byte)));
                }
            }
            for slot in objects {
                self.store(binary.image(), slot, &Term::constant(token), width)?;
            }
        }
        Ok(())
    }
}

fn boolean_value(condition: &str) -> String {
    format!(
        "(ite {condition} {} {})",
        smt::constant(1),
        smt::constant(0)
    )
}
