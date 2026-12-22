//! Values the function did not produce come from a seeded hash, so two runs with the
//! same seed see the same inputs. Signed operations act at their operands' width, as a
//! 32-bit instruction does.

use rustc_hash::FxHashMap;
use std::collections::{BTreeMap, BTreeSet};

mod cxx;
pub mod emulation;
mod random;
mod stdio;
pub(crate) mod symbolic;
mod syscalls;
pub mod trials;

use vlk_ir::ir::semantics::{holds, mask, operand_width, sign_extend};
use vlk_ir::ir::{Block, Expr, FunctionIr, RegRef, Stmt};

pub const STACK_TOP: u64 = 0x7fff_ff00_0000;

#[must_use]
pub fn stack_top(isa: vlk_base::target::Isa) -> u64 {
    if vlk_arch::arch::pointer_bytes(isa) == 4 {
        0x7f00_0000
    } else {
        STACK_TOP
    }
}

pub struct Convention<'a> {
    pub arguments: &'a [u16],
    pub clobbered: &'a [u16],
}

pub struct Setup<'a> {
    pub seed: u64,
    pub convention: Convention<'a>,
    /// Initial register values; any other register reads a hashed value.
    pub registers: &'a [(u16, u64)],
    /// Initial little-endian 64-bit words; other memory reads hashed bytes.
    pub memory: &'a [(u64, u64)],
    pub step_limit: usize,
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
    fn register(&self, index: u16) -> u64;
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
    fn result(&mut self, target: Option<u64>, register: u16, value: u64) -> u64 {
        let _ = (target, register);
        value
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

/// No call's result is known to be extended.
static NO_EXTENSIONS: vlk_ir::ir::ResultExtensions = vlk_ir::ir::ResultExtensions {
    callees: std::collections::BTreeMap::new(),
    sites: std::collections::BTreeMap::new(),
};

struct Machine<'a> {
    strict_memory: Option<crate::emulation::Memory<'a>>,
    data: Option<&'a Data>,
    /// A store reached read-only data.
    faulted: bool,
    source: Option<&'a MachineSource<'a>>,
    isa: vlk_base::target::Isa,
    big_endian: bool,
    convention: &'a Convention<'a>,
    seed: u64,
    registers: FxHashMap<u16, u64>,
    memory: FxHashMap<u64, u8>,
    calls: Vec<Call>,
    blocks: &'a [Block],
    block_indices_by_address: FxHashMap<u64, usize>,
    result_extensions: &'a vlk_ir::ir::ResultExtensions,
    undefined_read: std::cell::Cell<Option<u64>>,
    touched: std::cell::RefCell<BTreeSet<u64>>,
}

/// Supplies raw instruction outputs in their declared order. For `WriteFlags`,
/// return the effective flags after privilege and reserved-bit restrictions.
pub type MachineSource<'a> =
    dyn Fn(vlk_ir::ir::MachineInstruction, &[u64]) -> Result<Vec<u64>, &'static str> + 'a;

#[must_use]
pub fn run(ir: &FunctionIr, setup: &Setup<'_>) -> Outcome {
    run_with_machine(ir, setup, &|_, _| Err("machine state unavailable"))
}

pub fn run_with_machine(ir: &FunctionIr, setup: &Setup<'_>, source: &MachineSource<'_>) -> Outcome {
    let mut machine = Machine::new(ir, setup);
    machine.source = Some(source);
    machine.outcome(ir, setup.step_limit, &mut Unobserved)
}

/// Runs `ir` over `data`, where memory nothing wrote holds its bytes, and
/// shows its calls and blocks to `observe`.
pub fn run_with_data(
    ir: &FunctionIr,
    setup: &Setup<'_>,
    data: &Data,
    observe: &mut dyn Observer,
) -> Outcome {
    let mut machine = Machine::new(ir, setup);
    machine.source = Some(&|_, _| Err("machine state unavailable"));
    machine.data = Some(data);
    machine.outcome(ir, setup.step_limit, observe)
}

impl Machine<'_> {
    fn outcome(
        mut self,
        ir: &FunctionIr,
        step_limit: usize,
        observe: &mut dyn Observer,
    ) -> Outcome {
        let executed = self.execute(step_limit, observe);
        if let Some(address) = self.undefined_read.get() {
            observe.undefined_read(address);
        }
        observe.touched(self.touched.take());
        match executed {
            Ok(Some(value)) => Outcome::Return {
                value,
                calls: self.calls,
                memory: memory_outside_stack(&self.memory, ir.isa),
            },
            Ok(None) => Outcome::Trap {
                calls: self.calls,
                memory: memory_outside_stack(&self.memory, ir.isa),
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
) -> Result<FxHashMap<u16, u64>, &'static str> {
    let state = match state_after(ir, setup) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    Ok(state.0)
}

pub type State = (FxHashMap<u16, u64>, FxHashMap<u64, u8>);

/// The registers and every byte of memory the run wrote, or that the setup
/// gave, after running `ir`.
pub fn state_after(ir: &FunctionIr, setup: &Setup<'_>) -> Result<State, &'static str> {
    state_after_with_machine(ir, setup, &|_, _| Err("machine state unavailable"))
}

pub fn state_after_with_machine(
    ir: &FunctionIr,
    setup: &Setup<'_>,
    source: &MachineSource<'_>,
) -> Result<State, &'static str> {
    let mut machine = Machine::new(ir, setup);
    machine.source = Some(source);
    if let Err(reason) = machine.execute(setup.step_limit, &mut Unobserved) {
        return Err(reason);
    }
    Ok((machine.registers, machine.memory))
}

impl<'a> Machine<'a> {
    fn new(ir: &'a FunctionIr, setup: &'a Setup<'a>) -> Self {
        let mut machine = Machine {
            strict_memory: None,
            data: None,
            faulted: false,
            source: None,
            isa: ir.isa,
            big_endian: ir.big_endian,
            convention: &setup.convention,
            seed: setup.seed,
            registers: setup.registers.iter().copied().collect(),
            memory: FxHashMap::default(),
            calls: Vec::new(),
            blocks: &ir.blocks,
            block_indices_by_address: vlk_ir::ir::cfg::index(&ir.blocks),
            result_extensions: &ir.result_extensions,
            undefined_read: std::cell::Cell::new(None),
            touched: std::cell::RefCell::default(),
        };
        // The caller extended the narrow integers the declaration takes.
        for (&register, extension) in &ir.entry_extensions {
            let value = extension.apply(machine.register(register));
            machine.registers.insert(register, value);
        }
        for param in &ir.params {
            if let Some(register) = crate::eval::trials::register_pair(ir, param)
                && !machine.registers.contains_key(&param.index)
            {
                let value = crate::eval::trials::pair_input(
                    ir.convention,
                    register,
                    setup.registers,
                    setup.seed,
                    ir.big_endian,
                );
                machine.registers.insert(param.index, value);
            } else if let Some((register, shift)) =
                crate::eval::trials::shared_float_register(ir, param)
                && !machine.registers.contains_key(&param.index)
            {
                let value = machine.register(register) >> shift & 0xffff_ffff;
                machine.registers.insert(param.index, value);
            }
        }
        machine
            .registers
            .insert(vlk_arch::arch::stack_pointer(ir.isa), stack_top(ir.isa));
        for (addr, value) in setup.memory {
            machine.store(*addr, *value, 8);
        }
        machine
    }
}

fn memory_outside_stack(
    memory: &FxHashMap<u64, u8>,
    isa: vlk_base::target::Isa,
) -> BTreeMap<u64, u8> {
    memory
        .iter()
        .filter(|(addr, _)| !in_stack(**addr, isa))
        .map(|(addr, byte)| (*addr, *byte))
        .collect()
}

fn in_stack(addr: u64, isa: vlk_base::target::Isa) -> bool {
    let top = stack_top(isa);
    (top - vlk_arch::arch::STACK_SPAN..top + vlk_arch::arch::STACK_SPAN).contains(&addr)
}

/// The NaN an x86 SSE operation gives, where the processor running the
/// tests would give its own: the first NaN operand made quiet, or with none
/// the negative quiet NaN x86 calls indefinite.
fn x86_nan(op: vlk_ir::ir::Operation, args: &[u64], result: u64) -> u64 {
    use vlk_ir::ir::Operation;
    use vlk_types::types::Precision;
    let (Operation::FloatAdd(precision)
    | Operation::FloatSub(precision)
    | Operation::FloatMul(precision)
    | Operation::FloatDiv(precision)
    | Operation::FloatSqrt(precision)
    | Operation::FloatMulAdd(precision)) = op
    else {
        return result;
    };
    let (nan, quiet, indefinite) = match precision {
        Precision::Double => (
            (|bits: u64| f64::from_bits(bits).is_nan()) as fn(u64) -> bool,
            1u64 << 51,
            0xfff8_0000_0000_0000,
        ),
        Precision::Single => (
            (|bits: u64| f32::from_bits(bits as u32).is_nan()) as fn(u64) -> bool,
            1 << 22,
            0xffc0_0000,
        ),
    };
    if !nan(result) {
        return result;
    }
    let low = |bits: u64| match precision {
        Precision::Double => bits,
        Precision::Single => bits & 0xffff_ffff,
    };
    match args.iter().find(|arg| nan(**arg)) {
        Some(first) => low(*first) | quiet,
        None => indefinite,
    }
}

#[must_use]
pub fn hash(seed: u64, key: u64) -> u64 {
    let mut value = seed ^ key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

impl CallState for Machine<'_> {
    fn register(&self, index: u16) -> u64 {
        Machine::register(self, index)
    }

    fn byte(&self, address: u64) -> u8 {
        Machine::byte(self, address)
    }

    fn written(&self, address: u64) -> bool {
        self.memory.contains_key(&address)
    }
}

impl Machine<'_> {
    fn register(&self, index: u16) -> u64 {
        let value = self
            .registers
            .get(&index)
            .copied()
            .unwrap_or_else(|| hash(self.seed, 0x1_0000 + u64::from(index)));
        if vlk_arch::arch::narrow_registers(self.isa).contains(&index) {
            value & 0xffff_ffff
        } else {
            value
        }
    }

    fn byte(&self, addr: u64) -> u8 {
        self.memory
            .get(&addr)
            .copied()
            .unwrap_or_else(|| match &self.strict_memory {
                Some(memory) => memory.byte(addr),
                None => self
                    .data
                    .and_then(|data| data.byte(addr))
                    .unwrap_or_else(|| hash(self.seed, addr) as u8),
            })
    }

    /// Notes the pages of an access, where a run over data is observed.
    fn touch(&self, addr: u64, bytes: u8) {
        if self.data.is_some() {
            let last = self.byte_address(addr, u64::from(bytes).saturating_sub(1));
            self.touched
                .borrow_mut()
                .extend([addr / TOUCHED_PAGE, last / TOUCHED_PAGE]);
        }
    }

    /// Which byte of a value of `bytes` bytes the one at `offset` from
    /// its address is, counted from the least significant.
    fn place(&self, offset: u64, bytes: u8) -> u64 {
        if self.big_endian {
            u64::from(bytes) - 1 - offset
        } else {
            offset
        }
    }

    /// The address of the byte `offset` bytes after `addr`. The address
    /// space of a target with 32-bit pointers is circular.
    pub(crate) fn byte_address(&self, addr: u64, offset: u64) -> u64 {
        let at = addr.wrapping_add(offset);
        if vlk_arch::arch::pointer_bytes(self.isa) == 4 {
            at & 0xffff_ffff
        } else {
            at
        }
    }

    /// The ranges, as start and size, that `bytes` bytes at `addr` cover:
    /// two where they wrap around the end of a 32-bit address space.
    fn ranges(&self, addr: u64, bytes: u8) -> impl Iterator<Item = (u64, u64)> {
        let bytes = u64::from(bytes);
        let first = if vlk_arch::arch::pointer_bytes(self.isa) == 4 {
            bytes.min((1 << 32) - addr)
        } else {
            bytes
        };
        std::iter::once((addr, first)).chain((first < bytes).then_some((0, bytes - first)))
    }

    fn load(&self, addr: u64, bytes: u8) -> u64 {
        let addr = self.byte_address(addr, 0);
        if let Some(memory) = &self.strict_memory
            && !self
                .ranges(addr, bytes)
                .all(|(start, size)| memory.check(start, size, /* write */ false))
        {
            return 0;
        }
        self.touch(addr, bytes);
        (0..u64::from(bytes)).fold(0, |value, offset| {
            let place = self.place(offset, bytes);
            let at = self.byte_address(addr, offset);
            if self.undefined_read.get().is_none()
                && self.strict_memory.is_none()
                && !self.memory.contains_key(&at)
                && in_stack(at, self.isa)
            {
                self.undefined_read.set(Some(at));
            }
            value | (u64::from(self.byte(at)) << (8 * place))
        })
    }

    fn store(&mut self, addr: u64, value: u64, bytes: u8) {
        let addr = self.byte_address(addr, 0);
        self.touch(addr, bytes);
        if let Some(data) = self.data
            && (0..u64::from(bytes)).any(|offset| data.read_only(self.byte_address(addr, offset)))
        {
            self.faulted = true;
            return;
        }
        if let Some(memory) = &self.strict_memory
            && !self
                .ranges(addr, bytes)
                .all(|(start, size)| memory.check(start, size, /* write */ true))
        {
            return;
        }
        if let Some(memory) = &self.strict_memory
            && !self
                .ranges(addr, bytes)
                .all(|(start, size)| memory.record_write(start, size))
        {
            return;
        }
        for offset in 0..u64::from(bytes) {
            let place = self.place(offset, bytes);
            let at = self.byte_address(addr, offset);
            self.memory.insert(at, (value >> (8 * place)) as u8);
        }
    }

    fn eval(&self, expr: &Expr) -> Result<u64, &'static str> {
        self.eval_resolved(expr, &[])
    }

    fn eval_resolved(&self, expr: &Expr, resolved: &[(&Expr, u64)]) -> Result<u64, &'static str> {
        for (operand, value) in resolved {
            if std::ptr::eq(*operand, expr) {
                return Ok(*value);
            }
        }
        Ok(match expr {
            Expr::Apply { op, args } => {
                let mut values = Vec::new();
                for arg in args {
                    match self.eval_resolved(arg, resolved) {
                        Ok(value) => values.push(value),
                        Err(reason) => return Err(reason),
                    }
                }
                if self.strict_memory.is_some() && *op == vlk_ir::ir::Operation::Undefined {
                    return Err("undefined operation result");
                }
                if vlk_ir::ir::semantics::faults(*op, &values) {
                    return Err("division by zero");
                }
                let result = vlk_ir::ir::semantics::apply(*op, &values);
                if self.isa == vlk_base::target::Isa::X86_64 {
                    x86_nan(*op, &values, result)
                } else {
                    result
                }
            }
            Expr::Reg { index, width } => {
                if self.strict_memory.is_some() && !self.registers.contains_key(index) {
                    return Err("read of an undefined register");
                }
                self.register(*index) & mask(u32::from(*width))
            }
            Expr::Const(value) => *value,
            Expr::Load {
                addr,
                width,
                signed,
            } => {
                let value = self.load(
                    match self.eval_resolved(addr, resolved) {
                        Ok(value) => value,
                        Err(reason) => return Err(reason),
                    },
                    *width,
                );
                if *signed {
                    sign_extend(value, u32::from(*width) * 8) as u64
                } else {
                    value
                }
            }
            Expr::SignExtend { value, width } => sign_extend(
                match self.eval_resolved(value, resolved) {
                    Ok(value) => value,
                    Err(reason) => return Err(reason),
                },
                u32::from(*width) * 8,
            ) as u64,
            Expr::Select {
                cond,
                lhs,
                rhs,
                then,
                els,
            } => {
                let bits = operand_width(lhs, rhs);
                if holds(
                    *cond,
                    match self.eval_resolved(lhs, resolved) {
                        Ok(value) => value,
                        Err(reason) => return Err(reason),
                    },
                    match self.eval_resolved(rhs, resolved) {
                        Ok(value) => value,
                        Err(reason) => return Err(reason),
                    },
                    bits,
                ) {
                    match self.eval_resolved(then, resolved) {
                        Ok(value) => value,
                        Err(reason) => return Err(reason),
                    }
                } else {
                    match self.eval_resolved(els, resolved) {
                        Ok(value) => value,
                        Err(reason) => return Err(reason),
                    }
                }
            }
            Expr::Bin { op, lhs, rhs } => {
                let (a, b) = (
                    match self.eval_resolved(lhs, resolved) {
                        Ok(value) => value,
                        Err(reason) => return Err(reason),
                    },
                    match self.eval_resolved(rhs, resolved) {
                        Ok(value) => value,
                        Err(reason) => return Err(reason),
                    },
                );
                let bits = operand_width(lhs, rhs);
                match vlk_ir::ir::semantics::scalar(*op, a, b, bits) {
                    Some(value) => value,
                    None => return Err("division by zero"),
                }
            }
        })
    }

    fn assign(&mut self, dest: RegRef, value: u64) {
        self.registers
            .insert(dest.index, value & mask(u32::from(dest.width)));
    }

    /// A branch to a block, or out of the function: a tail call that returns its callee's result.
    fn jump(&mut self, target: u64, at: Option<u64>, observe: &mut dyn Observer) -> Flow {
        match self.block_indices_by_address.get(&target) {
            Some(index) => Flow::Block(*index),
            None => {
                self.call(Some(target), at, observe);
                Flow::Return(self.register(vlk_arch::arch::RETURN))
            }
        }
    }

    /// A call the code leaves by, passing what the convention passes; it
    /// changes what the convention lets it.
    fn call(&mut self, target: Option<u64>, at: Option<u64>, observe: &mut dyn Observer) {
        let target = target.map(|target| vlk_arch::arch::code_address(self.isa, target));
        let arguments = self
            .convention
            .arguments
            .iter()
            .map(|index| self.register(*index))
            .collect();
        let call = Call { target, arguments };
        observe.call(&call, at, self);
        self.calls.push(call);
        let ordinal = self.calls.len() as u64;
        for index in self.convention.clobbered {
            let value = hash(self.seed ^ ordinal, 0x2_0000 + u64::from(*index));
            self.registers
                .insert(*index, observe.result(target, *index, value));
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
                last_was_call = matches!(stmt, Stmt::Call { .. });
                steps += 1;
                if steps > step_limit {
                    return Err("step limit");
                }
                match stmt {
                    Stmt::Assign { dest, value, .. } => {
                        let value = match self.eval(value) {
                            Ok(value) => value,
                            Err(reason) => return Err(reason),
                        };
                        self.assign(*dest, value);
                    }
                    Stmt::Store {
                        addr, value, width, ..
                    } => {
                        let (addr, value) = (
                            match self.eval(addr) {
                                Ok(value) => value,
                                Err(reason) => return Err(reason),
                            },
                            match self.eval(value) {
                                Ok(value) => value,
                                Err(reason) => return Err(reason),
                            },
                        );
                        self.store(addr, value, *width);
                    }
                    Stmt::Brif {
                        cond,
                        lhs,
                        rhs,
                        target,
                        ..
                    } => {
                        let bits = operand_width(lhs, rhs);
                        if holds(
                            *cond,
                            match self.eval(lhs) {
                                Ok(value) => value,
                                Err(reason) => return Err(reason),
                            },
                            match self.eval(rhs) {
                                Ok(value) => value,
                                Err(reason) => return Err(reason),
                            },
                            bits,
                        ) {
                            next = match self.jump(*target, stmt.origin(), observe) {
                                Flow::Block(index) => index,
                                Flow::Return(value) => return Ok(Some(value)),
                            };
                            break;
                        }
                    }
                    Stmt::BrifFlags { target, .. } => {
                        let count = branch_decisions_by_target.entry(*target).or_insert(0);
                        *count += 1;
                        if hash(self.seed, *target ^ (*count << 48)) & 1 == 1 {
                            next = match self.jump(*target, stmt.origin(), observe) {
                                Flow::Block(index) => index,
                                Flow::Return(value) => return Ok(Some(value)),
                            };
                            break;
                        }
                    }
                    Stmt::Br {
                        target: Some(target),
                        ..
                    } => {
                        next = match self.jump(*target, stmt.origin(), observe) {
                            Flow::Block(index) => index,
                            Flow::Return(value) => return Ok(Some(value)),
                        };
                        break;
                    }
                    Stmt::Br { target: None, .. } => return Err("dynamic branch"),
                    Stmt::BrIndirect { target, .. } => {
                        let target = match self.eval(target) {
                            Ok(value) => value,
                            Err(reason) => return Err(reason),
                        };
                        let target = vlk_arch::arch::code_address(self.isa, target);
                        match self.jump(target, stmt.origin(), observe) {
                            Flow::Block(index) => {
                                next = index;
                                break;
                            }
                            Flow::Return(value) => return Ok(Some(value)),
                        }
                    }
                    Stmt::Switch {
                        index,
                        cases,
                        default,
                        ..
                    } => {
                        let index = match self.eval(index) {
                            Ok(value) => value,
                            Err(reason) => return Err(reason),
                        } as i64;
                        let Some(target) = cases
                            .iter()
                            .find(|(value, _)| *value == index)
                            .map(|(_, target)| *target)
                            .or(*default)
                        else {
                            return Err("switch without a matching case");
                        };
                        next = match self.jump(target, stmt.origin(), observe) {
                            Flow::Block(index) => index,
                            Flow::Return(value) => return Ok(Some(value)),
                        };
                        break;
                    }
                    Stmt::Call {
                        target,
                        through,
                        args,
                        outputs,
                        convention,
                        clobbers,
                        ..
                    } => {
                        let target = match through {
                            Some(through) => Some(match self.eval(through) {
                                Ok(value) => value,
                                Err(reason) => return Err(reason),
                            }),
                            None => *target,
                        }
                        .map(|target| vlk_arch::arch::code_address(self.isa, target));
                        let arguments = match args {
                            Some(args) => {
                                match args
                                    .iter()
                                    .map(|arg| self.eval(arg))
                                    .collect::<Result<Vec<u64>, _>>()
                                {
                                    Ok(arguments) => arguments,
                                    Err(reason) => return Err(reason),
                                }
                            }
                            // The registers its own convention passes, as a
                            // system call's number and arguments.
                            None => convention
                                .arguments()
                                .iter()
                                .map(|index| self.register(*index))
                                .collect(),
                        };
                        let call = Call { target, arguments };
                        observe.call(&call, stmt.origin(), self);
                        self.calls.push(call);
                        // A register it changes holds a result, or else a
                        // value the caller cannot rely on, read as zero as
                        // the undefined value is.
                        let ordinal = self.calls.len() as u64;
                        let changed = convention.clobbered_by(*clobbers);
                        let effects: Vec<(u16, u64)> = changed
                            .iter()
                            .map(|index| {
                                let value =
                                    if outputs.iter().any(|output| output.register == *index) {
                                        let value =
                                            hash(self.seed ^ ordinal, 0x2_0000 + u64::from(*index));
                                        observe.result(target, *index, value)
                                    } else {
                                        0
                                    };
                                (*index, value)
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
                                        || self.register(output.register),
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
                                self.registers.insert(index, value);
                            }
                        }
                        for (dest, value) in values {
                            self.assign(dest, value);
                        }
                    }
                    Stmt::Ret { value, .. } => {
                        return Ok(Some(match self.eval(value) {
                            Ok(value) => value,
                            Err(reason) => return Err(reason),
                        }));
                    }
                    Stmt::Trap { .. } => return Ok(None),
                    Stmt::ExceptionReturn { .. } => return Err("an exception return"),
                    Stmt::Machine {
                        instruction,
                        inputs,
                        outputs,
                        ..
                    } => {
                        let ran = match vlk_ir::ir::va_list::expansion(stmt, self.big_endian) {
                            Some(expanded) => expanded.iter().try_for_each(|stmt| self.plain(stmt)),
                            None => self.machine_statement(instruction, inputs, outputs),
                        };
                        if let Err(reason) = ran {
                            return Err(reason);
                        }
                    }
                    Stmt::Unsupported { .. } => return Err("unsupported instruction"),
                }
                // A write to read-only data faults, as on the processor.
                if self.faulted {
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
        match stmt {
            Stmt::Assign { dest, value, .. } => {
                let value = match self.eval(value) {
                    Ok(value) => value,
                    Err(reason) => return Err(reason),
                };
                self.assign(*dest, value);
            }
            Stmt::Store {
                addr, value, width, ..
            } => {
                let addr = match self.eval(addr) {
                    Ok(value) => value,
                    Err(reason) => return Err(reason),
                };
                let value = match self.eval(value) {
                    Ok(value) => value,
                    Err(reason) => return Err(reason),
                };
                self.store(addr, value, *width);
            }
            _ => return Err("not an assignment or a store"),
        }
        Ok(())
    }

    /// Runs a machine instruction: an acquire load, an atomic memory operation,
    /// or one whose outputs the machine source supplied by the caller computes.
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
        if let vlk_ir::ir::MachineInstruction::ArmLoadAcquire { width } = instruction {
            let Some(input) = inputs.first() else {
                return Err("missing acquire-load address");
            };
            let address = match self.eval(input) {
                Ok(address) => address,
                Err(reason) => return Err(reason),
            };
            let value = self.load(address, *width);
            for output in outputs {
                self.assign(*output, value);
            }
            return Ok(());
        }
        if let vlk_ir::ir::MachineInstruction::Atomic { op, width, .. } = instruction {
            let mut args = Vec::new();
            for input in inputs {
                match self.eval(input) {
                    Ok(value) => args.push(value),
                    Err(reason) => return Err(reason),
                }
            }
            if outputs.len() == 2 {
                let half = *width / 2;
                let upper = args[0].wrapping_add(u64::from(half));
                let low = self.load(args[0], half);
                let high = self.load(upper, half);
                let bits = u32::from(half) * 8;
                if low == args[2] & mask(bits) && high == args[4] & mask(bits) {
                    self.store(args[0], args[1], half);
                    self.store(upper, args[3], half);
                }
                self.assign(outputs[0], low);
                self.assign(outputs[1], high);
                return Ok(());
            }
            let old = self.load(args[0], *width);
            let operand = args.get(1).copied().unwrap_or(0);
            let expected = args.get(2).copied();
            let bits = u32::from(*width) * 8;
            if op.writes(old, expected, bits) {
                self.store(args[0], op.stored(old, operand, expected, bits), *width);
            }
            if let Some(dest) = outputs.first() {
                self.assign(*dest, old);
            }
            return Ok(());
        }
        let Some(source) = self.source else {
            return Err("machine state unavailable");
        };
        let mut arguments = Vec::new();
        for input in inputs {
            match self.eval(input) {
                Ok(value) => arguments.push(value),
                Err(reason) => return Err(reason),
            }
        }
        let mut values = match source(*instruction, &arguments) {
            Ok(values) => values,
            Err(reason) => return Err(reason),
        };
        if values.len() != outputs.len() {
            return Err("invalid machine-state output count");
        }
        if *instruction == vlk_ir::ir::MachineInstruction::ReadFlags {
            values[0] = (values[0] & !(arguments[0] | 0x30000)) | arguments[1];
        }
        for (dest, value) in outputs.iter().zip(values) {
            self.assign(*dest, value);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_types::types::{CallKind, Convention as CallingConvention, Extension};

    const WORD: Extension = Extension {
        bits: 32,
        width: 64,
        signed: true,
    };

    fn returned(ir: &FunctionIr, registers: &[(u16, u64)]) -> u64 {
        let setup = Setup {
            seed: 3,
            convention: Convention {
                arguments: &[0, 1],
                clobbered: &[0, 1],
            },
            registers,
            memory: &[],
            step_limit: 100,
        };
        match run(ir, &setup) {
            Outcome::Return { value, .. } => value,
            other => panic!("{other:?}"),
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
                    Stmt::Machine {
                        at: None,
                        instruction: MachineInstruction::Atomic {
                            op: AtomicOp::CompareExchange,
                            width: 4,
                            ordering: Ordering::SeqCst,
                        },
                        inputs: vec![Expr::Const(0x5000), Expr::Const(9), Expr::Const(expected)],
                        outputs: vec![RegRef {
                            index: 0,
                            width: 64,
                        }],
                    },
                    Stmt::Ret {
                        at: None,
                        value: Expr::reg(0, 64),
                    },
                ],
            )
        };
        let setup = Setup {
            seed: 3,
            convention: Convention {
                arguments: &[],
                clobbered: &[],
            },
            registers: &[],
            memory: &[],
            step_limit: 100,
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
            vec![Stmt::Ret {
                at: None,
                value: Expr::reg(1, 64),
            }],
        );
        let raw = 0x1234_5678_8000_0000;
        assert_eq!(returned(&ir, &[(1, raw)]), raw);
        ir.entry_extensions = [(1, WORD)].into();
        assert_eq!(returned(&ir, &[(1, raw)]), 0xffff_ffff_8000_0000);
    }

    /// A callee declared to return a narrow integer extends it; another
    /// callee's result may be anything.
    #[test]
    fn a_declared_narrow_result_arrives_extended() {
        let call = |target| Stmt::Call {
            kind: CallKind::Invoke,
            target: Some(target),
            through: None,
            convention: CallingConvention::Lp64,
            args: Some(Vec::new()),
            floats_named: false,
            outputs: vec![vlk_ir::ir::CallOutput {
                register: 0,
                dest: RegRef {
                    index: 0,
                    width: 64,
                },
            }],
            clobbers: None,
            via: None,
            pushed_args: 0,
            stack_depth: 0,
            argument_bytes: None,
            at: None,
        };
        let ret = Stmt::Ret {
            at: None,
            value: Expr::reg(0, 64),
        };
        let extended = |value: u64| value == WORD.apply(value);
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::RiscV64,
            vec![call(0x2000), ret.clone()],
        );
        ir.result_extensions.callees = [(0x2000, WORD)].into();
        assert!(extended(returned(&ir, &[])));
        ir.blocks[0].stmts = vec![call(0x3000), ret];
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
                    Stmt::Store {
                        at: None,
                        addr: Expr::Const(0xffff_fffe),
                        value: Expr::Const(0x1122_3344),
                        width: 4,
                    },
                    Stmt::Ret {
                        at: None,
                        value: Expr::Load {
                            addr: Box::new(Expr::Const(0)),
                            width: 2,
                            signed: false,
                        },
                    },
                ],
            );
            let setup = Setup {
                seed: 3,
                convention: Convention {
                    arguments: &[],
                    clobbered: &[],
                },
                registers: &[],
                memory: &[],
                step_limit: 100,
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
