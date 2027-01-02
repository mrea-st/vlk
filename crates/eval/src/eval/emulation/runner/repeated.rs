use std::time::Instant;

use vlk_analysis::ssa::ranges::Fact;
use vlk_base::error::Result;
use vlk_program::program::Program;

use super::{Ready, Stop, initialize_arguments, ready};
use crate::emulation::Options;
use crate::eval::registers::RegisterFile;

/// A function that is run many times from one state, such as for each name of a list.
pub struct Repeated<'a> {
    start: u64,
    ready: Ready<'a>,
    registers: RegisterFile<u64>,
}

impl<'a> Repeated<'a> {
    /// # Errors
    /// Where `run_bounded` has one.
    pub fn new(
        program: &'a Program,
        start: u64,
        options: &'a Options,
        deadline: Option<Instant>,
    ) -> Result<Self> {
        let ready = ready(program, start, options, deadline, None, None)?;
        let registers = ready.runner.machine.registers.clone();
        Ok(Self {
            start,
            ready,
            registers,
        })
    }

    /// An address in the heap with eight free megabytes, far from what the process has there.
    #[must_use]
    pub fn room(&self) -> u64 {
        self.ready.runner.heap.base + crate::emulation::HEAP_SIZE / 2
    }

    /// Writes what each run from now on finds in memory.
    pub fn write(&mut self, address: u64, bytes: &[u8]) {
        self.ready.before.insert_all(address, bytes);
    }

    /// The value a run with `arguments` returns, none where it does not return in `limit` steps,
    /// and the steps it took.
    pub fn run(&mut self, arguments: &[u64], limit: usize) -> (Option<u64>, usize) {
        let Ready {
            runner,
            before,
            stack,
            ..
        } = &mut self.ready;
        let width = vlk_arch::arch::pointer_bytes(runner.machine.isa);
        runner.machine.registers.clone_from(&self.registers);
        runner.machine.memory.clone_from(before);
        runner.machine.undefined.clear();
        runner.facts = RegisterFile::default();
        runner.steps = 0;
        runner.step_limit = limit;
        let arguments = initialize_arguments(
            &mut runner.machine,
            runner.program,
            self.start,
            arguments,
            *stack,
            width,
        );
        if arguments.is_err() {
            return (None, 0);
        }
        let stopped = runner.execute(self.start, 0);
        let value = match stopped {
            Stop::Return => runner.register_fact(vlk_arch::arch::RETURN, 64).ok(),
            _ => None,
        };
        (value.and_then(Fact::singleton), runner.steps)
    }

    /// The function of a library of the Windows process that is at `address`.
    #[must_use]
    pub fn export(&self, address: u64) -> Option<&str> {
        self.ready.runner.windows_export(address)
    }
}
