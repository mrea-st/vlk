use super::{Runner, Stop};
use crate::emulation::AntiAnalysisOptions;
use crate::eval::access::{self, Registers};
use crate::eval::arm::Arm;
use crate::eval::cxx::{self, Call};
use crate::eval::domain::{Domain, Values};
use crate::eval::library::process::Process;
use crate::eval::library::{self, Hook};
use crate::eval::stdio::Files;
use std::collections::BTreeMap;
use std::rc::Rc;
use vlk_analysis::ssa::ranges::Fact;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{BinOp, Cond, Expr, MachineInstruction, Operation, RegRef, semantics};
use vlk_loader::loader::Image;
use vlk_types::types::{CallKind, Convention};

/// The runner during a call of a library function.
pub(super) struct Adapter<'runner, 'image> {
    runner: &'runner mut Runner<'image>,
    convention: Convention,
    kind: CallKind,
}

impl<'image> Runner<'image> {
    pub(super) fn domain(&mut self, convention: Convention, kind: CallKind) -> Adapter<'_, 'image> {
        Adapter {
            runner: self,
            convention,
            kind,
        }
    }

    pub(super) fn initialize_cxx(&mut self) -> Result<(), Stop> {
        let image = self.program.image();
        let mut domain = self.domain(Convention::SysV, CallKind::Invoke);
        self.cxx = Rc::new(cxx::initialize(&mut domain, image)?);
        Ok(())
    }

    pub(super) fn cxx(
        &mut self,
        call: Call,
        convention: Convention,
        kind: CallKind,
    ) -> Result<u64, Stop> {
        let library = Rc::clone(&self.cxx);
        cxx::execute(&mut self.domain(convention, kind), &library, call)
    }

    pub(super) fn library(
        &mut self,
        hook: Hook,
        convention: Convention,
        kind: CallKind,
    ) -> Result<Option<u64>, Stop> {
        library::call(&mut self.domain(convention, kind), hook)
    }

    pub(super) fn access(
        &mut self,
        instruction: &MachineInstruction,
        inputs: &[Expr],
        outputs: &[RegRef],
    ) -> Result<bool, Stop> {
        // The convention matters to parameters only.
        let mut domain = self.domain(Convention::SysV, CallKind::Invoke);
        access::execute(&mut domain, instruction, inputs, outputs)
    }
}

impl Values for Adapter<'_, '_> {
    type Value = u64;
    type Error = Stop;

    fn invalid(message: &'static str) -> Stop {
        Stop::Error(message.to_owned())
    }
    fn constant(&self, value: u64) -> u64 {
        value
    }
    fn known(&self, value: &u64) -> Option<u64> {
        Some(*value)
    }
    fn resolve(&mut self, value: &u64) -> Result<u64, Stop> {
        Ok(*value)
    }
    fn binary(&mut self, op: BinOp, left: &u64, right: &u64) -> Result<u64, Stop> {
        semantics::scalar(op, *left, *right, 64).ok_or_else(|| self.error("division by zero"))
    }
    fn low(&mut self, value: &u64, bits: u32) -> Result<u64, Stop> {
        Ok(value & semantics::mask(bits))
    }
    fn sign_extend(&mut self, value: &u64, bits: u32) -> Result<u64, Stop> {
        Ok(semantics::sign_extend(*value, bits) as u64)
    }
    fn choose(
        &mut self,
        (cond, left, right): (Cond, &u64, &u64),
        then: &u64,
        otherwise: &u64,
    ) -> Result<u64, Stop> {
        Ok(if semantics::holds(cond, *left, *right, 64) {
            *then
        } else {
            *otherwise
        })
    }
    fn decide(
        &mut self,
        (cond, left, right): (Cond, &u64, &u64),
        _first: bool,
    ) -> Result<bool, Stop> {
        Ok(semantics::holds(cond, *left, *right, 64))
    }
    fn load(&mut self, address: u64, width: u8) -> Result<u64, Stop> {
        if self.runner.recovery.is_some() {
            return self
                .runner
                .recovery_load(address, width, false)?
                .singleton()
                .ok_or_else(|| self.error("undefined input bytes"));
        }
        self.runner.read_integer(address, width)
    }
    fn store(&mut self, address: u64, value: &u64, width: u8) -> Result<(), Stop> {
        if self.runner.recovery.is_some() {
            let value = Fact::constant(value & semantics::mask(u32::from(width) * 8));
            return self.runner.recovery_store(address, width, value, 0);
        }
        self.runner.write_integer(address, width, *value)
    }
}

impl Registers for Adapter<'_, '_> {
    fn operand(&mut self, operand: &Expr, _bits: u32) -> Result<u64, Stop> {
        self.runner.eval(operand)
    }
    fn assign(&mut self, register: RegRef, value: u64) -> Result<(), Stop> {
        self.runner.assign_fact(register, Fact::constant(value));
        Ok(())
    }
    fn arm(&mut self) -> Option<&mut Arm<u64>> {
        Some(&mut self.runner.process.arm)
    }
}

impl Domain for Adapter<'_, '_> {
    type Byte = u8;

    fn error(&self, message: &str) -> Stop {
        Stop::Error(message.into())
    }
    fn image(&self) -> &Image {
        self.runner.program.image()
    }
    fn bound(&self) -> usize {
        crate::emulation::HEAP_SIZE as usize
    }
    fn largest(&self) -> u64 {
        crate::emulation::HEAP_SIZE
    }
    fn tick(&mut self) -> Result<(), Stop> {
        self.runner.tick()
    }

    fn operation(&mut self, op: Operation, args: &[u64]) -> Result<u64, Stop> {
        Ok(semantics::apply(op, args))
    }

    fn stored(value: u64) -> u8 {
        value as u8
    }
    fn loaded(byte: u8) -> u64 {
        byte.into()
    }

    fn parameter(&mut self, index: usize, bits: u32) -> Result<u64, Stop> {
        // The number of a system call comes before its arguments.
        let index = index + usize::from(self.kind == CallKind::Syscall);
        let value = self.runner.argument(index, self.convention, self.kind)?;
        self.low(&value, bits)
    }
    fn register(&mut self, register: RegisterIndex) -> Result<u64, Stop> {
        self.runner.eval(&Expr::reg(register, 64))
    }

    fn read(&mut self, address: u64, length: usize) -> Result<Vec<u64>, Stop> {
        if length != 1 {
            self.runner
                .check_memory_range(address, length as u64, /* write */ false)?;
        }
        (0..length as u64)
            .map(|offset| self.runner.read_byte(address + offset).map(u64::from))
            .collect()
    }
    fn write(&mut self, address: u64, bytes: &[u64]) -> Result<(), Stop> {
        self.runner
            .check_memory_range(address, bytes.len() as u64, /* write */ true)?;
        for (offset, &byte) in bytes.iter().enumerate() {
            self.runner
                .write_byte(address + offset as u64, byte as u8)?;
        }
        Ok(())
    }
    fn copy(&mut self, from: u64, to: u64, length: u64) -> Result<(), Stop> {
        if self.runner.recovery.is_some() {
            return self.runner.recovery_copy(from, to, length);
        }
        let bytes = self.read(from, length as usize)?;
        self.write(to, &bytes)
    }
    fn relocate(&mut self, address: u64, value: u64) -> Result<(), Stop> {
        let width = vlk_arch::arch::pointer_bytes(self.image().isa);
        self.runner
            .check_memory_range(address, u64::from(width), /* write */ false)?;
        let bytes = self.runner.machine.bytes_of(value, width);
        self.runner.machine.memory.insert_all(address, &bytes);
        Ok(())
    }
    fn allocate(&mut self, size: u64) -> Result<u64, Stop> {
        match self.runner.allocate(size) {
            0 => Err(self.error("the 16 MiB heap is exhausted")),
            address => Ok(address),
        }
    }

    fn request(&mut self, size: u64, _known: u64) -> Result<u64, Stop> {
        Ok(self.runner.allocate(size))
    }
    fn move_block(&mut self, from: u64, to: u64, length: u64) -> Result<(), Stop> {
        self.copy(from, to, length)
    }
    fn allocations(&mut self) -> &mut BTreeMap<u64, u64> {
        &mut self.runner.heap.allocations
    }
    fn errno_address(&self) -> Result<u64, Stop> {
        Ok(self.runner.errno_address)
    }

    fn input(&mut self, consume: bool) -> Result<Option<u64>, Stop> {
        self.runner.tick()?;
        let byte = self
            .runner
            .console
            .input
            .get(self.runner.console.position)
            .copied();
        if consume && byte.is_some() {
            self.runner.console.position += 1;
        }
        Ok(byte.map(u64::from))
    }
    fn remaining_input(&self) -> Vec<u64> {
        self.runner.console.input[self.runner.console.position..]
            .iter()
            .map(|&byte| u64::from(byte))
            .collect()
    }
    fn reads_standard_input(&self, descriptor: u32) -> bool {
        self.runner.options.stdin_descriptors.contains(&descriptor)
    }
    fn output(&mut self, descriptor: usize, bytes: Vec<u64>) -> Result<(), Stop> {
        self.runner.emit(descriptor, &stored(bytes))
    }
    fn print(&mut self, stream: usize, bytes: Vec<u64>) -> Result<(), Stop> {
        self.runner.windows_crt_write(stream, &stored(bytes))
    }
    fn flush(&mut self, token: u64) -> Result<(), Stop> {
        if self.runner.windows.is_some() {
            self.runner.windows_flush_crt(token)?;
        }
        Ok(())
    }
    fn set_buffering(&mut self, stream: usize, mode: u32) -> bool {
        self.runner.windows.is_none()
            || self
                .runner
                .windows_set_crt_buffering(self.runner.streams[stream], mode)
                == Some(true)
    }
    fn standard_streams(&self) -> [u64; 3] {
        self.runner.streams
    }
    fn files(&mut self) -> &mut Files<u8> {
        &mut self.runner.files
    }

    fn process(&mut self) -> &mut Process<u64> {
        &mut self.runner.process
    }
    fn conditions(&self) -> &AntiAnalysisOptions {
        &self.runner.options.anti_analysis
    }
    fn observe(&mut self, what: &str) {
        self.runner.anti_analysis.push(what.to_owned());
    }
    fn skips_unknown_calls(&self) -> bool {
        self.runner.options.skip_calls
    }
    fn time(&self) -> Result<u64, Stop> {
        match &self.runner.options.time {
            Some(time) => time.value().map_err(|error| self.error(&error.to_string())),
            None => Ok(0),
        }
    }
    fn protect(&mut self, address: u64, length: u64, access: u64) -> Result<u32, Stop> {
        Ok(self.runner.protect(address, length, access))
    }
}

fn stored(bytes: Vec<u64>) -> Vec<u8> {
    bytes.into_iter().map(Adapter::stored).collect()
}
