//! Values the function did not produce come from a seeded hash, so two runs with the
//! same seed see the same inputs. Signed operations act at their operands' width, as a
//! 32-bit instruction does.

use rustc_hash::FxHashMap;
use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

mod access;
mod arguments;
mod arm;
mod atomics;
mod cxx;
mod domain;
pub mod emulation;
mod flat;
mod lanes;
mod library;
mod machine;
mod nan;
mod processor;
mod random;
mod registers;
mod results;
mod stdio;
pub mod symbolic;
pub mod trials;
mod written;

use machine::{Machine, Seeded};
use vlk_ir::ir::semantics::{case_taken, holds};
use vlk_ir::ir::{self, Block, Expr, FunctionIr, RegRef, Stmt, StmtKind};
use vlk_types::types::Registers;

pub const STACK_TOP: u64 = 0x7fff_ff00_0000;
/// How much of the stack a function may take by sizes it computes, less than the stacks of
/// real threads have.
const ALLOCATABLE: u64 = 1 << 20;

#[must_use]
pub fn stack_top(isa: vlk_base::target::Isa) -> u64 {
    if vlk_arch::arch::pointer_bytes(isa) == 4 {
        0x7f00_0000
    } else {
        STACK_TOP
    }
}

/// The stack pointer a function starts with. The stack is aligned before the
/// call, which on x86 then pushes the return address.
#[must_use]
pub fn entry_stack(isa: vlk_base::target::Isa) -> u64 {
    let convention =
        vlk_types::types::Convention::of(isa, vlk_base::target::Format::Elf, /* go */ false);
    stack_top(isa).wrapping_add_signed(-convention.pushed_by_call())
}

/// The stack pointer `ir` starts with: a process is not entered with the alignment a call
/// leaves.
fn start_stack(ir: &FunctionIr) -> u64 {
    let called = entry_stack(ir.isa);
    ir.frame.entry_alignment.map_or(called, |alignment| {
        called - called.wrapping_sub(alignment.residue) % alignment.modulus
    })
}

#[derive(Default)]
pub struct Convention<'a> {
    pub arguments: &'a [RegisterIndex],
    pub clobbered: Registers,
}

pub struct Setup<'a> {
    pub seed: u64,
    pub convention: Convention<'a>,
    /// Initial register values; any other register reads a hashed value.
    pub registers: &'a [(RegisterIndex, u64)],
    /// Initial 64-bit words, in the function's byte order; other memory reads hashed bytes.
    pub memory: &'a [(u64, u64)],
    pub step_limit: usize,
}

impl Default for Setup<'_> {
    fn default() -> Self {
        Self {
            seed: 0,
            convention: Convention::default(),
            registers: &[],
            memory: &[],
            step_limit: 1000,
        }
    }
}

/// Bytes a run reads where it wrote nothing, in place of hashed ones, as
/// the loaded data of an image: a write to a read-only range traps.
#[derive(Debug, Default)]
pub struct Data {
    ranges: Vec<DataRange>,
}

#[derive(Debug, Clone)]
pub struct DataRange {
    pub start: u64,
    pub bytes: Vec<u8>,
    pub read_only: bool,
}

impl Data {
    /// # Panics
    ///
    /// When two ranges overlap.
    #[must_use]
    pub fn new(mut ranges: Vec<DataRange>) -> Self {
        ranges.retain(|range| !range.bytes.is_empty());
        ranges.sort_by_key(|range| range.start);
        for pair in ranges.windows(2) {
            assert!(
                pair[0].start + pair[0].bytes.len() as u64 <= pair[1].start,
                "data ranges overlap at 0x{:x}",
                pair[1].start
            );
        }
        Self { ranges }
    }

    #[must_use]
    pub fn ranges(&self) -> &[DataRange] {
        &self.ranges
    }

    /// The range holding `address`.
    #[must_use]
    pub fn range(&self, address: u64) -> Option<&DataRange> {
        let after = self.ranges.partition_point(|range| range.start <= address);
        let range = self.ranges.get(after.checked_sub(1)?)?;
        (address - range.start < range.bytes.len() as u64).then_some(range)
    }

    #[must_use]
    pub fn byte(&self, address: u64) -> Option<u8> {
        self.range(address)
            .map(|range| range.bytes[(address - range.start) as usize])
    }

    fn read_only(&self, address: u64) -> bool {
        self.range(address).is_some_and(|range| range.read_only)
    }
}

/// The machine as a call leaves it.
pub trait CallState {
    fn register(&self, index: RegisterIndex) -> u64;
    fn byte(&self, address: u64) -> u8;
    /// Whether the run, or its setup, wrote the byte.
    fn written(&self, address: u64) -> bool;
}

/// The size of the pages `Observer::touched` counts memory in.
pub const TOUCHED_PAGE: u64 = 0x1000;

/// Sees a run as it goes.
pub trait Observer {
    /// Each call as the run makes it, with the address of the instruction
    /// that makes it, before the call changes registers.
    fn call(&mut self, call: &Call, at: Option<u64>, state: &dyn CallState) {
        let _ = (call, at, state);
    }

    /// What `register` holds after a call, `value` unless the observer
    /// gives another.
    fn result(&mut self, target: Option<u64>, register: RegisterIndex, value: u64) -> u64 {
        let _ = (target, register);
        value
    }

    /// What each register holds that a call changes and gives no result in: a value the
    /// caller cannot rely on, zero as the undefined value is.
    fn unreliable(&self) -> u64 {
        0
    }

    /// The start of each block as the run enters it.
    fn block(&mut self, start: u64) {
        let _ = start;
    }

    /// The first stack byte the run read that neither it nor its setup
    /// wrote, whose value the machine leaves undefined, once the run ends.
    fn undefined_read(&mut self, address: u64) {
        let _ = address;
    }

    /// The pages of memory, by number, that a run over data read or wrote,
    /// once it ends.
    fn touched(&mut self, pages: BTreeSet<u64>) {
        let _ = pages;
    }
}

impl<F: FnMut(&Call, Option<u64>, &dyn CallState)> Observer for F {
    fn call(&mut self, call: &Call, at: Option<u64>, state: &dyn CallState) {
        self(call, at, state);
    }
}

/// Observes nothing.
pub struct Unobserved;

impl Observer for Unobserved {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Call {
    pub target: Option<u64>,
    pub arguments: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Return {
        value: u64,
        calls: Vec<Call>,
        /// Final bytes at every address outside the stack the function wrote.
        memory: BTreeMap<u64, u8>,
    },
    Trap {
        calls: Vec<Call>,
        memory: BTreeMap<u64, u8>,
    },
    /// The run left what the interpreter can model.
    Unknown(&'static str),
}

enum Flow {
    Block(usize),
    Return(u64),
}

/// The run of one function.
struct Interpreter<'a> {
    machine: Machine<Seeded<'a>>,
    source: &'a MachineSource<'a>,
    convention: &'a Convention<'a>,
    calls: Vec<Call>,
    blocks: &'a [Block],
    block_indices_by_address: FxHashMap<u64, usize>,
    result_extensions: &'a vlk_ir::ir::ResultExtensions,
    /// Below what the function took of the stack by the sizes it computed, in memory apart
    /// from its frame.
    allocated: u64,
}

/// Supplies raw instruction outputs in their declared order. For `WriteFlags`,
/// return the effective flags after privilege and reserved-bit restrictions.
pub type MachineSource<'a> =
    dyn Fn(vlk_ir::ir::MachineInstruction, &[u64]) -> Result<Vec<u64>, &'static str> + 'a;

fn no_source(_: vlk_ir::ir::MachineInstruction, _: &[u64]) -> Result<Vec<u64>, &'static str> {
    Err("machine state unavailable")
}

#[must_use]
pub fn run(ir: &FunctionIr, setup: &Setup<'_>) -> Outcome {
    run_with_machine(ir, setup, &no_source)
}

pub fn run_with_machine(ir: &FunctionIr, setup: &Setup<'_>, source: &MachineSource<'_>) -> Outcome {
    Interpreter::new(ir, setup, source).outcome(ir, setup.step_limit, &mut Unobserved)
}

/// Runs `ir` over `data`, where memory nothing wrote holds its bytes, and
/// shows its calls and blocks to `observe`.
pub fn run_with_data(
    ir: &FunctionIr,
    setup: &Setup<'_>,
    data: &Data,
    observe: &mut dyn Observer,
) -> Outcome {
    let mut interpreter = Interpreter::new(ir, setup, &no_source);
    // What the setup stores is no write of the function.
    interpreter.machine.space.data = Some(data);
    interpreter.outcome(ir, setup.step_limit, observe)
}

impl Interpreter<'_> {
    fn outcome(
        mut self,
        ir: &FunctionIr,
        step_limit: usize,
        observe: &mut dyn Observer,
    ) -> Outcome {
        let executed = self.execute(step_limit, observe);
        let Machine { space, memory, .. } = self.machine;
        if let Some(address) = space.undefined_read.get() {
            observe.undefined_read(address);
        }
        observe.touched(space.touched.take());
        match executed {
            Ok(Some(value)) => Outcome::Return {
                value,
                calls: self.calls,
                memory: memory_outside_stack(&memory, ir.isa),
            },
            Ok(None) => Outcome::Trap {
                calls: self.calls,
                memory: memory_outside_stack(&memory, ir.isa),
            },
            Err(reason) => Outcome::Unknown(reason),
        }
    }
}

/// The registers after running `ir` to a return or a trap, for comparing
/// lifted code with the processor running it.
pub fn registers_after(
    ir: &FunctionIr,
    setup: &Setup<'_>,
) -> Result<FxHashMap<RegisterIndex, u64>, &'static str> {
    let state = state_after(ir, setup)?;
    Ok(state.0)
}

pub type State = (FxHashMap<RegisterIndex, u64>, FxHashMap<u64, u8>);

/// The registers and every byte of memory the run wrote, or that the setup
/// gave, after running `ir`.
pub fn state_after(ir: &FunctionIr, setup: &Setup<'_>) -> Result<State, &'static str> {
    state_after_with_machine(ir, setup, &no_source)
}

pub fn state_after_with_machine(
    ir: &FunctionIr,
    setup: &Setup<'_>,
    source: &MachineSource<'_>,
) -> Result<State, &'static str> {
    let mut interpreter = Interpreter::new(ir, setup, source);
    interpreter.execute(setup.step_limit, &mut Unobserved)?;
    let machine = interpreter.machine;
    Ok((
        machine.registers.iter().collect(),
        machine.memory.iter().collect(),
    ))
}

impl<'a> Interpreter<'a> {
    fn new(ir: &'a FunctionIr, setup: &'a Setup<'a>, source: &'a MachineSource<'a>) -> Self {
        let mut machine = Machine::new(Seeded::new(setup.seed, ir.isa), ir.isa, ir.big_endian);
        machine.registers = setup.registers.iter().copied().collect();
        // The caller extended the narrow integers the declaration takes.
        for (&register, extension) in &ir.declaration.entry_extensions {
            let value = extension.apply(machine.register(register));
            machine.registers.insert(register, value);
        }
        for param in &ir.declaration.params {
            if let Some(register) = crate::eval::trials::register_pair(ir, param)
                && !machine.registers.contains(param.index)
            {
                let value = crate::eval::trials::pair_input(
                    ir.declaration.convention,
                    register,
                    setup.registers,
                    setup.seed,
                    ir.big_endian,
                );
                machine.registers.insert(param.index, value);
            } else if let Some((register, shift)) =
                crate::eval::trials::shared_float_register(ir, param)
                && !machine.registers.contains(param.index)
            {
                let value = machine.register(register) >> shift & 0xffff_ffff;
                machine.registers.insert(param.index, value);
            }
        }
        machine
            .registers
            .insert(vlk_arch::arch::stack_pointer(ir.isa), start_stack(ir));
        for (addr, value) in setup.memory {
            machine.store(*addr, *value, 8);
        }
        Self {
            machine,
            source,
            convention: &setup.convention,
            calls: Vec::new(),
            blocks: &ir.code.blocks,
            block_indices_by_address: vlk_ir::ir::cfg::index(&ir.code.blocks),
            result_extensions: &ir.calls.result_extensions,
            allocated: allocatable(ir.isa).end,
        }
    }
}

fn memory_outside_stack(
    memory: &written::Written,
    isa: vlk_base::target::Isa,
) -> BTreeMap<u64, u8> {
    memory
        .iter()
        .filter(|(addr, _)| !in_stack(*addr, isa))
        .collect()
}

/// Whether an address is in the stack of a function that is run.
#[must_use]
pub fn in_stack(addr: u64, isa: vlk_base::target::Isa) -> bool {
    (allocatable(isa).start..entry_stack(isa) + vlk_arch::arch::STACK_SPAN).contains(&addr)
}

/// Where the memory is that a function takes of the stack by sizes it computes, below any frame.
fn allocatable(isa: vlk_base::target::Isa) -> std::ops::Range<u64> {
    let end = entry_stack(isa) - vlk_arch::arch::STACK_SPAN;
    end - ALLOCATABLE..end
}

#[must_use]
pub fn hash(seed: u64, key: u64) -> u64 {
    use vlk_base::random::{GAMMA, mix};
    mix(seed ^ key.wrapping_mul(GAMMA))
}

/// Set in a seed that fills memory with the addresses of other words, which code can follow,
/// instead of any bytes.
pub const LINKED: u64 = 1 << 63;

/// Where those words are.
const LINKS: u64 = 0x3000_0000_0000;

/// The byte at `address` of memory nothing wrote.
#[must_use]
pub fn initial(seed: u64, address: u64) -> u8 {
    if seed & LINKED == 0 {
        return hash(seed, address) as u8;
    }
    let word = LINKS + (hash(seed, address & !7) & 0xfff8);
    word.to_le_bytes()[(address & 7) as usize]
}

impl Interpreter<'_> {
    /// A branch to a block, or out of the function: a tail call that returns its callee's result.
    fn jump(&mut self, target: u64, at: Option<u64>, observe: &mut dyn Observer) -> Flow {
        match self.block_indices_by_address.get(&target) {
            Some(index) => Flow::Block(*index),
            None => {
                self.call(Some(target), at, observe);
                Flow::Return(self.machine.register(vlk_arch::arch::RETURN))
            }
        }
    }

    /// A call the code leaves by, passing what the convention passes; it
    /// changes what the convention lets it.
    fn call(&mut self, target: Option<u64>, at: Option<u64>, observe: &mut dyn Observer) {
        let target = target.map(|target| vlk_arch::arch::code_address(self.machine.isa, target));
        let arguments = self
            .convention
            .arguments
            .iter()
            .map(|index| self.machine.register(*index))
            .collect();
        let call = Call { target, arguments };
        observe.call(&call, at, &self.machine);
        self.calls.push(call);
        let ordinal = self.calls.len() as u64;
        for index in self.convention.clobbered {
            let value = hash(
                self.machine.space.seed ^ ordinal,
                0x2_0000 + u64::from(index),
            );
            self.machine
                .registers
                .insert(index, observe.result(target, index, value));
        }
    }

    /// Executes from the entry block; `Ok(None)` is a trap.
    fn execute(
        &mut self,
        step_limit: usize,
        observe: &mut dyn Observer,
    ) -> Result<Option<u64>, &'static str> {
        let mut block = 0;
        let mut visits: FxHashMap<u64, u64> = FxHashMap::default();
        // How often each flag-only branch, by its target, has been decided:
        // the decision depends on that, not on where the branch sits.
        let mut branch_decisions_by_target: FxHashMap<u64, u64> = FxHashMap::default();
        let mut steps = 0;
        let mut last_was_call = false;
        while let Some(current) = self.blocks.get(block) {
            *visits.entry(current.start).or_insert(0) += 1;
            observe.block(current.start);
            let mut next = block + 1;
            for stmt in &current.stmts {
                last_was_call = matches!(&stmt.kind, StmtKind::Call(_));
                steps += 1;
                if steps > step_limit {
                    return Err("step limit");
                }
                match &stmt.kind {
                    StmtKind::Assign { dest, value, .. } => {
                        let value = self.machine.eval(value)?;
                        self.machine.assign(*dest, value);
                    }
                    StmtKind::Store {
                        addr, value, width, ..
                    } => {
                        let (addr, value) = (self.machine.eval(addr)?, self.machine.eval(value)?);
                        self.machine.store(addr, value, *width);
                    }
                    StmtKind::Brif {
                        cond,
                        width,
                        lhs,
                        rhs,
                        target,
                        ..
                    } => {
                        let bits = u32::from(*width);
                        if holds(
                            *cond,
                            self.machine.eval(lhs)?,
                            self.machine.eval(rhs)?,
                            bits,
                        ) {
                            next = match self.jump(*target, stmt.at, observe) {
                                Flow::Block(index) => index,
                                Flow::Return(value) => return Ok(Some(value)),
                            };
                            break;
                        }
                    }
                    StmtKind::BrifFlags { target, .. } => {
                        let count = branch_decisions_by_target.entry(*target).or_insert(0);
                        *count += 1;
                        if hash(self.machine.space.seed, *target ^ (*count << 48)) & 1 == 1 {
                            next = match self.jump(*target, stmt.at, observe) {
                                Flow::Block(index) => index,
                                Flow::Return(value) => return Ok(Some(value)),
                            };
                            break;
                        }
                    }
                    StmtKind::Br { target, .. } => {
                        next = match self.jump(*target, stmt.at, observe) {
                            Flow::Block(index) => index,
                            Flow::Return(value) => return Ok(Some(value)),
                        };
                        break;
                    }
                    StmtKind::BrIndirect { target, .. } => {
                        let target = self.machine.eval(target)?;
                        let target = vlk_arch::arch::code_address(self.machine.isa, target);
                        match self.jump(target, stmt.at, observe) {
                            Flow::Block(index) => {
                                next = index;
                                break;
                            }
                            Flow::Return(value) => return Ok(Some(value)),
                        }
                    }
                    StmtKind::Switch {
                        width,
                        index,
                        cases,
                        default,
                        ..
                    } => {
                        let index = self.machine.eval(index)?;
                        let Some(target) = case_taken(index, *width, cases, *default) else {
                            return Err("switch without a matching case");
                        };
                        next = match self.jump(target, stmt.at, observe) {
                            Flow::Block(index) => index,
                            Flow::Return(value) => return Ok(Some(value)),
                        };
                        break;
                    }
                    StmtKind::Call(call) => {
                        let ir::Call {
                            target,
                            through,
                            args,
                            outputs,
                            convention,
                            clobbers,
                            ..
                        } = &**call;
                        let target = match through {
                            Some(through) => Some(self.machine.eval(through)?),
                            None => *target,
                        }
                        .map(|target| vlk_arch::arch::code_address(self.machine.isa, target));
                        let arguments = match args {
                            Some(args) => args
                                .iter()
                                .map(|arg| self.machine.eval(arg))
                                .collect::<Result<Vec<u64>, _>>()?,
                            // The registers its own convention passes, as a
                            // system call's number and arguments, and last the
                            // closure of a Go function value or the address of a
                            // result in memory.
                            None => convention
                                .arguments()
                                .iter()
                                .chain(&convention.closure().or(convention.indirect_result()))
                                .map(|index| self.machine.register(*index))
                                .collect(),
                        };
                        let call = Call { target, arguments };
                        observe.call(&call, stmt.at, &self.machine);
                        self.calls.push(call);
                        let ordinal = self.calls.len() as u64;
                        let changed = convention.clobbered_by(*clobbers);
                        let effects: Vec<(RegisterIndex, u64)> = changed
                            .iter()
                            .map(|index| {
                                let value = if outputs.iter().any(|output| output.register == index)
                                {
                                    let value = hash(
                                        self.machine.space.seed ^ ordinal,
                                        0x2_0000 + u64::from(index),
                                    );
                                    observe.result(target, index, value)
                                } else {
                                    observe.unreliable()
                                };
                                (index, value)
                            })
                            .collect();
                        // A callee declared to return a narrow integer
                        // extends it.
                        let extension = self
                            .result_extensions
                            .of(stmt)
                            .zip(stmt.primary_call_output())
                            .map(|(extension, primary)| (primary.register, extension));
                        let values: Vec<_> = outputs
                            .iter()
                            .map(|output| {
                                let value = effects
                                    .iter()
                                    .find(|(index, _)| *index == output.register)
                                    .map_or_else(
                                        || self.machine.register(output.register),
                                        |(_, value)| *value,
                                    );
                                let value = match extension {
                                    Some((register, extension)) if register == output.register => {
                                        extension.apply(value)
                                    }
                                    _ => value,
                                };
                                (output.dest, value)
                            })
                            .collect();
                        for (index, value) in effects {
                            if !outputs.iter().any(|output| output.register == index) {
                                self.machine.registers.insert(index, value);
                            }
                        }
                        for (dest, value) in values {
                            self.machine.assign(dest, value);
                        }
                    }
                    StmtKind::Ret { value, .. } => {
                        return Ok(Some(self.machine.eval(value)?));
                    }
                    StmtKind::Trap(_) => return Ok(None),
                    StmtKind::ExceptionReturn => return Err("an exception return"),
                    StmtKind::Machine {
                        instruction,
                        inputs,
                        outputs,
                        ..
                    } => {
                        let ran =
                            match vlk_ir::ir::va_list::expansion(stmt, self.machine.big_endian) {
                                Some(expanded) => {
                                    expanded.iter().try_for_each(|stmt| self.plain(stmt))
                                }
                                None => self.machine_statement(instruction, inputs, outputs),
                            };
                        ran?;
                    }
                    StmtKind::Unsupported { .. } => return Err("unsupported instruction"),
                }
                // A write to read-only data faults, as on the processor.
                if self.machine.space.faulted.get() {
                    return Ok(None);
                }
            }
            block = next;
        }
        // Code after a call that does not return is not part of the function.
        if last_was_call {
            Ok(None)
        } else {
            Err("ran past the last block")
        }
    }

    fn plain(&mut self, stmt: &Stmt) -> Result<(), &'static str> {
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let value = self.machine.eval(value)?;
                self.machine.assign(*dest, value);
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let addr = self.machine.eval(addr)?;
                let value = self.machine.eval(value)?;
                self.machine.store(addr, value, *width);
            }
            _ => return Err("not an assignment or a store"),
        }
        Ok(())
    }

    /// Runs a machine instruction: an access of memory, or one whose outputs
    /// the machine source supplied by the caller computes.
    fn machine_statement(
        &mut self,
        instruction: &vlk_ir::ir::MachineInstruction,
        inputs: &[Expr],
        outputs: &[RegRef],
    ) -> Result<(), &'static str> {
        if *instruction == vlk_ir::ir::MachineInstruction::ArmCacheZero {
            return Err("cache maintenance requires external memory state");
        }
        if matches!(
            instruction,
            vlk_ir::ir::MachineInstruction::ArmExclusive { .. }
        ) {
            return Err("exclusive access requires an external memory monitor");
        }
        if access::execute(&mut self.machine, instruction, inputs, outputs)? {
            return Ok(());
        }
        let mut arguments = Vec::new();
        for input in inputs {
            arguments.push(self.machine.eval(input)?);
        }
        if *instruction == vlk_ir::ir::MachineInstruction::Allocate {
            self.allocated = self
                .allocated
                .checked_sub(arguments[0])
                .map(|start| start & !0xf)
                .filter(|start| *start >= allocatable(self.machine.isa).start)
                .ok_or("takes more memory than the stack has")?;
            self.machine.assign(outputs[0], self.allocated);
            return Ok(());
        }
        let mut values = (self.source)(*instruction, &arguments)?;
        if values.len() != outputs.len() {
            return Err("invalid machine-state output count");
        }
        if *instruction == vlk_ir::ir::MachineInstruction::ReadFlags {
            values[0] = (values[0] & !(arguments[0] | 0x30000)) | arguments[1];
        }
        for (dest, value) in outputs.iter().zip(values) {
            self.machine.assign(*dest, value);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_types::types::{Convention as CallingConvention, Extension};

    const WORD: Extension = Extension {
        bits: 32,
        width: 64,
        signed: true,
    };

    fn returned(ir: &FunctionIr, registers: &[(RegisterIndex, u64)]) -> u64 {
        let setup = Setup {
            seed: 3,
            convention: Convention {
                arguments: &[0, 1],
                clobbered: Registers::of(&[0, 1]),
            },
            registers,
            step_limit: 100,
            ..Default::default()
        };
        match run(ir, &setup) {
            Outcome::Return { value, .. } => value,
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_function_starts_with_the_stack_as_a_call_leaves_it() {
        use vlk_base::target::{Format, Isa};
        for isa in [
            Isa::X86_64,
            Isa::I386,
            Isa::AArch64,
            Isa::Arm32,
            Isa::RiscV32,
            Isa::RiscV64,
            Isa::Mips32,
            Isa::Mips64,
            Isa::PowerPc,
            Isa::PowerPc64,
        ] {
            let sp = vlk_arch::arch::stack_pointer(isa);
            let ir = FunctionIr::single_block(isa, vec![Stmt::ret(Expr::reg(sp, 64))]);
            let start = returned(&ir, &[]);
            let promised = CallingConvention::of(isa, Format::Elf, false)
                .entry_alignment()
                .expect("an alignment");
            assert_eq!(start % promised.modulus, promised.residue, "{isa:?}");
            // The i386 ABI documents of Linux and macOS promise more than
            // that of Windows.
            if isa == Isa::I386 {
                assert_eq!(start % 16, 12);
            }
        }
    }

    #[test]
    fn a_function_starts_with_the_alignment_of_its_entry() {
        let isa = vlk_base::target::Isa::X86_64;
        let sp = vlk_arch::arch::stack_pointer(isa);
        for residue in [0, 8] {
            let mut ir = FunctionIr::single_block(isa, vec![Stmt::ret(Expr::reg(sp, 64))]);
            ir.frame.entry_alignment = Some(vlk_types::types::EntryAlignment {
                residue,
                modulus: 16,
            });
            assert_eq!(returned(&ir, &[]) % 16, residue);
        }
    }

    #[test]
    fn a_masked_access_touches_only_the_lanes_its_mask_selects() {
        use vlk_ir::ir::MachineInstruction::{LoadLanes, StoreLanes};
        let out = |index| RegRef::new(index, 64);
        let ir = FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![
                Stmt::machine(
                    LoadLanes { lanes: 3, bits: 32 },
                    vec![Expr::number(0x5000), Expr::number(0b1101)],
                    vec![out(0), out(1)],
                ),
                Stmt::machine(
                    StoreLanes { lanes: 8, bits: 8 },
                    vec![
                        Expr::number(0x5008),
                        Expr::number(0b1000_0010),
                        Expr::number(0x1122_3344_5566_7788),
                    ],
                    Vec::new(),
                ),
                Stmt::ret(Expr::reg(0, 64)),
            ],
        );
        let setup = Setup {
            memory: &[
                (0x5000, 0xaaaa_aaaa_bbbb_bbbb),
                (0x5008, 0xcccc_cccc_dddd_dddd),
            ],
            ..Setup::default()
        };
        let (registers, memory) = state_after(&ir, &setup).expect("runs");
        assert_eq!(registers[&0], 0xbbbb_bbbb);
        assert_eq!(registers[&1], 0xdddd_dddd);
        let stored: [u8; 8] = std::array::from_fn(|byte| memory[&(0x5008 + byte as u64)]);
        assert_eq!(u64::from_le_bytes(stored), 0x11cc_cccc_dddd_77dd);
    }

    /// Table 4-7 of the first volume of the manual, in the column of the x87
    /// unit, for each pair of kinds in both orders.
    #[test]
    fn the_x87_unit_chooses_its_nan_by_the_table() {
        use vlk_ir::ir::Operation::{
            FloatAdd, FloatDiv, FloatMul, FloatQuiet, FloatSqrt, FloatSub, RoundExtended,
        };
        use vlk_types::types::Precision::Double;

        const NUMBER: (u64, u64) = (1 << 63, 0x3fff);
        const QUIET: (u64, u64) = (0xc000_0000_0000_0800, 0x7fff);
        const LARGER_QUIET: (u64, u64) = (0xc000_0000_0000_1000, 0xffff);
        const SIGNALING: (u64, u64) = (0xa000_0000_0000_1800, 0x7fff);
        const LARGER_SIGNALING: (u64, u64) = (0xa000_0000_0000_2000, 0xffff);
        // No value has this encoding.
        const UNSUPPORTED: (u64, u64) = (1, 0x3fff);
        const INFINITY: (u64, u64) = (1 << 63, 0x7fff);
        const DEFAULT: u64 = 0xfff8_0000_0000_0000;

        let run = |op, operands: Vec<Expr>| {
            let value = Expr::Apply {
                op,
                args: operands.into(),
            };
            returned(
                &FunctionIr::single_block(vlk_base::target::Isa::I386, vec![Stmt::ret(value)]),
                &[],
            )
        };
        let rounded = |(significand, top)| {
            Expr::apply(
                RoundExtended(Double),
                vec![Expr::number(significand), Expr::number(top)],
            )
        };
        let quieted = |bits| Expr::apply(FloatQuiet(Double), vec![Expr::number(bits)]);
        for op in [
            FloatAdd(Double),
            FloatSub(Double),
            FloatMul(Double),
            FloatDiv(Double),
        ] {
            for (a, b, expected) in [
                (SIGNALING, QUIET, 0x7ff8_0000_0000_0001),
                (LARGER_SIGNALING, SIGNALING, 0xfffc_0000_0000_0004),
                (QUIET, LARGER_QUIET, 0xfff8_0000_0000_0002),
                (SIGNALING, NUMBER, 0x7ffc_0000_0000_0003),
                (QUIET, NUMBER, 0x7ff8_0000_0000_0001),
                // Equal significands: the positive one.
                (QUIET, (QUIET.0, 0xffff), 0x7ff8_0000_0000_0001),
                (QUIET, UNSUPPORTED, DEFAULT),
            ] {
                for operands in [[a, b], [b, a]] {
                    let result = run(op, operands.map(rounded).to_vec());
                    assert_eq!(result, expected, "{op:?} {operands:x?}: {result:x}");
                }
            }
            let (small, large) = (0x7ff0_0000_0000_0001, 0xfff8_0000_0000_0002);
            for operands in [[small, large], [large, small]] {
                assert_eq!(run(op, operands.map(quieted).to_vec()), large, "{op:?}");
            }
        }
        let invalid = [INFINITY, INFINITY].map(rounded).to_vec();
        assert_eq!(run(FloatSub(Double), invalid), DEFAULT);
        for (operand, expected) in [
            (SIGNALING, 0x7ffc_0000_0000_0003),
            (QUIET, 0x7ff8_0000_0000_0001),
            ((NUMBER.0, 0xbfff), DEFAULT),
        ] {
            assert_eq!(run(FloatSqrt(Double), vec![rounded(operand)]), expected);
        }
    }

    /// A compare and exchange writes memory only where it finds what it
    /// expects there.
    #[test]
    fn a_failed_compare_exchange_writes_nothing() {
        use vlk_ir::ir::{AtomicOp, MachineInstruction, Ordering};
        let exchange = |expected: u64| {
            FunctionIr::single_block(
                vlk_base::target::Isa::X86_64,
                vec![
                    Stmt::machine(
                        MachineInstruction::Atomic {
                            op: AtomicOp::CompareExchange,
                            width: 4,
                            ordering: Ordering::SeqCst,
                        },
                        vec![
                            Expr::number(0x5000),
                            Expr::number(9),
                            Expr::number(expected),
                        ],
                        vec![RegRef::new(0, 64)],
                    ),
                    Stmt::ret(Expr::reg(0, 64)),
                ],
            )
        };
        let setup = Setup {
            seed: 3,
            step_limit: 100,
            ..Default::default()
        };
        let run = |expected| match run(&exchange(expected), &setup) {
            Outcome::Return { value, memory, .. } => (value, memory),
            other => panic!("{other:?}"),
        };
        let (old, _) = run(0);
        let (value, memory) = run(old ^ 1);
        assert_eq!(value, old);
        assert!(memory.is_empty(), "{memory:?}");
        let (_, memory) = run(old);
        assert_eq!(
            memory,
            [(0x5000, 9), (0x5001, 0), (0x5002, 0), (0x5003, 0)].into()
        );
    }

    /// The caller extends an argument the declaration makes a narrow
    /// integer, so the run enters with it extended.
    #[test]
    fn a_declared_narrow_argument_enters_extended() {
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::RiscV64,
            vec![Stmt::ret(Expr::reg(1, 64))],
        );
        let raw = 0x1234_5678_8000_0000;
        assert_eq!(returned(&ir, &[(1, raw)]), raw);
        ir.declaration.entry_extensions = [(1, WORD)].into();
        assert_eq!(returned(&ir, &[(1, raw)]), 0xffff_ffff_8000_0000);
    }

    /// A callee declared to return a narrow integer extends it; another
    /// callee's result may be anything.
    #[test]
    fn a_declared_narrow_result_arrives_extended() {
        let call = |target| {
            Stmt::from(ir::Call {
                outputs: vec![vlk_ir::ir::CallOutput {
                    register: 0,
                    dest: RegRef::new(0, 64),
                }],
                ..ir::Call::to(target, CallingConvention::Lp64).with_args(Vec::new())
            })
        };
        let ret = Stmt::ret(Expr::reg(0, 64));
        let extended = |value: u64| value == WORD.apply(value);
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::RiscV64,
            vec![call(0x2000), ret.clone()],
        );
        ir.calls.result_extensions.callees = [(0x2000, WORD)].into();
        assert!(extended(returned(&ir, &[])));
        ir.code.blocks[0].stmts = vec![call(0x3000), ret];
        assert!(!extended(returned(&ir, &[])));
    }

    /// A word at the last two bytes of a 32-bit address space ends in its
    /// first two; a 64-bit address space goes on past them.
    #[test]
    fn a_word_at_the_end_of_a_32_bit_address_space_wraps_to_its_start() {
        let run_on = |isa| {
            let ir = FunctionIr::single_block(
                isa,
                vec![
                    Stmt::store(Expr::number(0xffff_fffe), Expr::number(0x1122_3344), 4),
                    Stmt::ret(Expr::load(Expr::number(0), 2)),
                ],
            );
            let setup = Setup {
                seed: 3,
                step_limit: 100,
                ..Default::default()
            };
            match run(&ir, &setup) {
                Outcome::Return { value, memory, .. } => (value, memory),
                other => panic!("{other:?}"),
            }
        };
        let (value, memory) = run_on(vlk_base::target::Isa::RiscV32);
        assert_eq!(value, 0x1122);
        assert_eq!(
            memory,
            [
                (0xffff_fffe, 0x44),
                (0xffff_ffff, 0x33),
                (0, 0x22),
                (1, 0x11)
            ]
            .into()
        );
        let (value, memory) = run_on(vlk_base::target::Isa::RiscV64);
        assert_ne!(value, 0x1122);
        assert_eq!(
            memory,
            [
                (0xffff_fffe, 0x44),
                (0xffff_ffff, 0x33),
                (0x1_0000_0000, 0x22),
                (0x1_0000_0001, 0x11)
            ]
            .into()
        );
    }
}

#[cfg(test)]
mod data_tests;
