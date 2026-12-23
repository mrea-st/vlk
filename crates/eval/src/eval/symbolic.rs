mod domain;
mod libc;
mod memory;
mod runtime;
mod syscalls;

use rustc_hash::FxHashSet;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use super::code::Code;
use crate::emulation::Memory;
use crate::symbolic::{Inputs, Options, Report, Solver, invalid};
use vlk_base::error::{Error, Result};
use vlk_base::target::Isa;
use vlk_ir::ir::semantics;
use vlk_ir::ir::{Block, Call, CallOutput, Cond, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_smt::smt;
use vlk_types::types::CallKind;

/// An opaque 64-bit bit-vector value, optionally known without a solver query.
#[derive(Clone)]
pub struct Term {
    text: String,
    concrete: Option<u64>,
    defined: u64,
    bits: u32,
    session: Option<Rc<RefCell<Solver>>>,
}

impl Term {
    #[must_use]
    pub fn constant(value: u64) -> Self {
        Self {
            text: smt::constant(value),
            concrete: Some(value),
            bits: 64 - value.leading_zeros(),
            defined: u64::MAX,
            session: None,
        }
    }
}

#[derive(Clone)]
struct Cursor {
    code: Rc<Code>,
    block: usize,
    statement: usize,
}

impl Cursor {
    fn new(code: Rc<Code>) -> Self {
        Self {
            code,
            block: 0,
            statement: 0,
        }
    }
}

/// The code lifted so far, by address, which the states of one search share.
type Lifted = Rc<RefCell<BTreeMap<u64, Rc<Code>>>>;

#[derive(Clone)]
struct ReturnFrame {
    cursor: Cursor,
    temporaries: BTreeMap<u16, Term>,
    outputs: Vec<CallOutput>,
    pushed: u64,
    return_address: u64,
}

#[derive(Clone)]
pub(super) struct ScannedInteger {
    pub(super) start: usize,
    pub(super) length: usize,
    pub(super) whitespace: usize,
    pub(super) sign: Option<u8>,
    pub(super) digits: usize,
    pub(super) unsigned: bool,
    pub(super) canonical: bool,
    pub(super) value: Term,
}

#[derive(Default)]
struct BranchObservations {
    sides: BTreeMap<u64, [bool; 2]>,
}

/// A forkable execution state. Forks share immutable solver definitions only.
#[derive(Clone)]
pub struct State {
    solver: Rc<RefCell<Solver>>,
    source_digest: [u8; 32],
    isa: Isa,
    convention: vlk_types::types::Convention,
    registers: BTreeMap<u16, Term>,
    memory: Rc<BTreeMap<u64, Term>>,
    #[expect(
        clippy::rc_buffer,
        reason = "a path adds to its own; only a fork shares them"
    )]
    constraints: Rc<Vec<String>>,
    lifted: Lifted,
    cursor: Cursor,
    address: u64,
    steps: usize,
    options: Options,
    layout: crate::emulation::Layout,
    #[expect(
        clippy::rc_buffer,
        reason = "a path adds to its own; only a fork shares them"
    )]
    path: Rc<Vec<u64>>,
    files: super::stdio::Files<Term>,
    input_files: BTreeMap<String, Vec<Term>>,
    stdin: Vec<Term>,
    scanned_integers: Vec<ScannedInteger>,
    input_position: usize,
    stdout: Vec<Term>,
    standard_streams: [u64; 3],
    heap_next: u64,
    allocations: BTreeMap<u64, u64>,
    /// The ends of the heap ranges that hold unknown bytes until written, by
    /// their starts, and those bytes that were read.
    uninitialized: BTreeMap<u64, u64>,
    unwritten: RefCell<BTreeMap<u64, Term>>,
    process: super::library::process::Process<Term>,
    random: runtime::Random,
    cxx: Rc<super::cxx::Library>,
    argv: Vec<Vec<Term>>,
    arguments: BTreeMap<usize, Term>,
    input_memory: BTreeMap<u64, Term>,
    input_registers: BTreeMap<u16, Term>,
    returns: Vec<ReturnFrame>,
    stop: Option<Stop>,
    model_diagnostics: Vec<String>,
    model_call_kind: CallKind,
    branch_observations: Option<Rc<RefCell<BranchObservations>>>,
}

pub enum Step {
    /// Successors, with the taken branch first; infeasible states are removed.
    Branch(Vec<State>),
    /// The next instruction is one of the requested stop addresses.
    Reached,
    /// Execution stopped, including returns, traps, and deterministic limits.
    Stopped(Stop),
}

/// Why a state goes no further.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stop {
    Return,
    Exit,
    Trap,
    ExceptionReturn,
    LeftCode,
    Forked,
    StepBudget,
    AddressBound,
    Failed(String),
}

impl std::fmt::Display for Stop {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::Return => "return",
            Self::Exit => "exit",
            Self::Trap => "trap",
            Self::ExceptionReturn => "exception return",
            Self::LeftCode => "execution left lifted code",
            Self::Forked => "state has forked; step a successor",
            Self::StepBudget => "step budget",
            Self::AddressBound => "address enumeration bound reached",
            Self::Failed(error) => error,
        })
    }
}

impl serde::Serialize for Stop {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

enum Failure {
    Error(Error),
    Stop(Stop),
    Address(Term, Vec<u64>, bool),
}

impl From<Error> for Failure {
    fn from(error: Error) -> Self {
        Self::Error(error)
    }
}

type Evaluation<T> = Result<T, Failure>;

impl State {
    pub fn new(
        binary: &dyn crate::emulation::Executable,
        start: &str,
        options: &Options,
    ) -> Result<Self> {
        Self::check_options(options)?;
        let image = binary.image();
        if !matches!(image.isa, Isa::I386 | Isa::X86_64 | Isa::AArch64)
            || image.byte_order() == Some(object::Endianness::Big)
        {
            return Err(invalid(
                "symbolic execution supports little-endian i386, x86-64 and AArch64",
            ));
        }
        let address = binary.find_address(start)?;
        let lifted = Lifted::default();
        let code = lift(&lifted, binary.program(), address)?;
        let tls_base = match &options.tls_base {
            Some(word) => Some(word.value()?),
            None => None,
        };
        let layout = Memory::layout(image, tls_base).map_err(invalid)?;
        let solver = Solver::new()?;
        let solver = Rc::new(RefCell::new(solver));
        let files = super::stdio::Files::new(BTreeMap::new()).map_err(invalid)?;
        let mut state = Self {
            solver,
            source_digest: image.input_digest,
            isa: image.isa,
            convention: vlk_analysis::lift::convention_of(binary.program(), address),
            registers: BTreeMap::new(),
            memory: Rc::default(),
            constraints: Rc::default(),
            lifted,
            cursor: Cursor::new(code),
            address,
            steps: 0,
            options: options.clone(),
            layout,
            path: Rc::default(),
            files,
            input_files: BTreeMap::new(),
            stdin: Vec::new(),
            scanned_integers: Vec::new(),
            input_position: 0,
            stdout: Vec::new(),
            standard_streams: [0; 3],
            heap_next: 0,
            allocations: BTreeMap::new(),
            uninitialized: BTreeMap::new(),
            unwritten: RefCell::default(),
            process: super::library::process::Process::new(Term::constant(0)),
            random: runtime::Random::default(),
            cxx: Rc::default(),
            argv: Vec::new(),
            arguments: BTreeMap::new(),
            input_memory: BTreeMap::new(),
            input_registers: BTreeMap::new(),
            returns: Vec::new(),
            stop: None,
            model_diagnostics: Vec::new(),
            model_call_kind: CallKind::Invoke,
            branch_observations: None,
        };
        let physical = super::emulation::physical_registers(image.isa);
        let stack = state.initialize_registers(image, options, &physical)?;
        state.initialize_inputs(binary, options, &physical, stack)?;
        if !options.argv.is_empty() {
            state.initialize_argv(binary, options, stack)?;
        }
        state.initialize_streams(binary)?;
        if let Err(failure) = state.initialize_cxx(binary) {
            return match failure {
                Failure::Error(error) => Err(error),
                _ => Err(invalid("C++ stream setup requires concrete addresses")),
            };
        }
        Ok(state)
    }

    fn check_options(options: &Options) -> Result<()> {
        if options.address_limit == 0 || options.address_limit > 256 || options.path_limit == 0 {
            return Err(invalid(
                "addressLimit must be 1..256 and pathLimit must be positive",
            ));
        }
        let total = options.stdin.saturating_add(
            options
                .argv
                .iter()
                .copied()
                .fold(0usize, usize::saturating_add),
        );
        let total = options
            .memory
            .iter()
            .fold(total, |total, range| total.saturating_add(range.size));
        let total = options
            .files
            .values()
            .fold(total, |n, bytes| n.saturating_add(bytes.len()));
        if total.saturating_add(options.argv.len()) > 65536 {
            return Err(invalid("symbolic byte inputs exceed 65536"));
        }
        Ok(())
    }

    /// Writes the initial thread block and gives every machine register its
    /// entry value. Returns the stack pointer at entry.
    fn initialize_registers(
        &mut self,
        image: &Image,
        options: &Options,
        physical: &[u16],
    ) -> Result<u64> {
        let memory = self.mapped_memory(image);
        let initial = match crate::emulation::tls::initial(image, &memory, options.canary.as_ref())
        {
            Ok(initial) => initial,
            Err(error) => return Err(invalid(error)),
        };
        for (address, byte) in initial {
            Rc::make_mut(&mut self.memory).insert(address, Term::constant(u64::from(byte)));
        }
        for &register in physical {
            self.registers.insert(register, Term::constant(0));
        }
        if let Some(register) = crate::emulation::tls::register(image) {
            self.registers
                .insert(register, Term::constant(memory.tls_base));
        }
        let stack = super::stack_top(image.isa)
            - vlk_types::types::Convention::of(image.isa, image.format, image.go).pushed_by_call()
                as u64;
        self.registers.insert(
            vlk_arch::arch::stack_pointer(image.isa),
            Term::constant(stack),
        );
        self.registers
            .insert(vlk_analysis::lift::execution::DIRECTION, Term::constant(0));
        for (&index, value) in &options.register_values {
            if !physical.contains(&index) {
                return Err(invalid(format!("unknown physical register {index}")));
            }
            let initial = value.value()?;
            self.registers.insert(index, Term::constant(initial));
        }
        Ok(stack)
    }

    fn initialize_inputs(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        options: &Options,
        physical: &[u16],
        stack: u64,
    ) -> Result<()> {
        for (index, value) in options.argument_values.iter().enumerate() {
            let argument_number = value.value()?;
            let term = Term::constant(argument_number);
            self.arguments.insert(index, term.clone());
            self.initialize_argument(binary, index, term, stack)?;
        }
        for &index in &options.arguments {
            let term = self.symbolic()?;
            self.arguments.insert(index, term.clone());
            self.initialize_argument(binary, index, term, stack)?;
        }
        for &index in &options.registers {
            if !physical.contains(&index) {
                return Err(invalid("symbolic inputs require physical registers"));
            }
            let term = self.symbolic()?;
            self.input_registers.insert(index, term.clone());
            for (&argument, value) in &mut self.arguments {
                if self.convention.arguments().get(argument) == Some(&index) {
                    *value = term.clone();
                }
            }
            self.registers.insert(index, term);
        }
        for range in &options.memory {
            let address = range.address.value()?;
            for offset in 0..range.size {
                let Some(at) = address.checked_add(offset as u64) else {
                    return Err(invalid("symbolic memory range overflows"));
                };
                let byte = self.symbolic_byte()?;
                self.write_memory(binary, at, std::slice::from_ref(&byte))?;
                self.input_memory.insert(at, byte);
            }
        }
        for (path, bytes) in &options.files {
            let mut terms = Vec::new();
            for _ in bytes {
                let byte = self.symbolic_byte()?;
                terms.push(byte);
            }
            self.input_files.insert(path.clone(), terms);
        }
        self.files = super::stdio::Files::new(self.input_files.clone()).map_err(invalid)?;
        for _ in 0..options.stdin {
            let byte = self.symbolic_byte()?;
            self.stdin.push(byte);
        }
        Ok(())
    }

    /// Builds the argument vector on the heap with symbolic strings of the
    /// requested lengths, and passes its count and address as the first two
    /// arguments.
    fn initialize_argv(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        options: &Options,
        stack: u64,
    ) -> Result<()> {
        let image = binary.image();
        if !options.arguments.is_empty() || !options.argument_values.is_empty() {
            return Err(invalid("argv and scalar arguments are mutually exclusive"));
        }
        let memory = self.mapped_memory(image);
        let heap_end = memory
            .heap_base
            .checked_add(crate::emulation::HEAP_SIZE)
            .ok_or_else(|| invalid("heap address overflows"))?;
        let mut base = memory.heap_base;
        for &address in self.memory.keys() {
            if (memory.heap_base..heap_end).contains(&address) {
                let end = address
                    .checked_add(1)
                    .ok_or_else(|| invalid("heap input range overflows"))?;
                base = base.max(end);
            }
        }
        let width = vlk_arch::arch::pointer_bytes(image.isa);
        let strings = options
            .argv
            .iter()
            .copied()
            .fold(options.argv.len(), usize::saturating_add);
        let required = (options.argv.len() + 1)
            .saturating_mul(width as usize)
            .saturating_add(strings);
        if base
            .checked_add(required as u64)
            .is_none_or(|end| end > heap_end)
        {
            return Err(invalid("argv exceeds heap capacity"));
        }
        let mut address = base
            .checked_add((options.argv.len() as u64 + 1).saturating_mul(u64::from(width)))
            .ok_or_else(|| invalid("argv table overflows"))?;
        for (index, &length) in options.argv.iter().enumerate() {
            self.store(
                image,
                base + index as u64 * u64::from(width),
                &Term::constant(address),
                width,
            )?;
            let mut bytes = Vec::new();
            for _ in 0..length {
                let byte = self.symbolic_byte()?;
                Rc::make_mut(&mut self.constraints).push(format!(
                    "(not (= {} {}))",
                    byte.text,
                    smt::constant(0)
                ));
                Rc::make_mut(&mut self.memory).insert(address, byte.clone());
                bytes.push(byte);
                address = address
                    .checked_add(1)
                    .ok_or_else(|| invalid("argv address overflows"))?;
            }
            Rc::make_mut(&mut self.memory).insert(address, Term::constant(0));
            address = address
                .checked_add(1)
                .ok_or_else(|| invalid("argv terminator overflows"))?;
            self.argv.push(bytes);
        }
        self.store(
            image,
            base + options.argv.len() as u64 * u64::from(width),
            &Term::constant(0),
            width,
        )?;
        self.initialize_argument(binary, 0, Term::constant(options.argv.len() as u64), stack)?;
        self.initialize_argument(binary, 1, Term::constant(base), stack)?;
        Ok(())
    }

    pub fn symbolic(&self) -> Result<Term> {
        let text = self.solver.borrow_mut().define(None)?;
        Ok(Term {
            text,
            concrete: None,
            bits: 64,
            defined: u64::MAX,
            session: Some(Rc::clone(&self.solver)),
        })
    }

    fn symbolic_byte(&self) -> Result<Term> {
        let term = self.symbolic()?;
        self.low(&term, 8)
    }

    fn bind(&self, expression: String) -> Result<Term> {
        let text = self.solver.borrow_mut().define(Some(&expression))?;
        Ok(Term {
            text,
            concrete: None,
            bits: 64,
            defined: u64::MAX,
            session: Some(Rc::clone(&self.solver)),
        })
    }

    fn predicate(&self, condition: &str) -> Result<Term> {
        let mut term = self.bind(format!(
            "(ite {condition} {} {})",
            smt::constant(1),
            smt::constant(0)
        ))?;
        term.bits = 1;
        Ok(term)
    }

    /// Reads a physical or lifted register. Uninitialized registers are errors.
    pub fn read_register(&self, index: u16) -> Result<Term> {
        self.registers.get(&index).cloned().ok_or_else(|| {
            invalid(format!(
                "undefined register {index} at 0x{:x}",
                self.address
            ))
        })
    }

    /// Writes a full register value. Partial writes are represented by the lifted IR.
    pub fn write_register(&mut self, index: u16, term: Term) -> Result<()> {
        self.check_term(&term)?;
        if !super::emulation::physical_registers(self.isa).contains(&index) {
            return Err(invalid(format!("unknown physical register {index}")));
        }
        if self.steps == 0 {
            self.input_registers.insert(index, term.clone());
            for (&argument, value) in &mut self.arguments {
                if self.convention.arguments().get(argument) == Some(&index) {
                    *value = term.clone();
                }
            }
        }
        self.registers.insert(index, term);
        Ok(())
    }

    fn check_binary(&self, binary: &dyn crate::emulation::Executable) -> Result<()> {
        if binary.image().input_digest != self.source_digest || binary.image().isa != self.isa {
            return Err(invalid("state belongs to another binary or architecture"));
        }
        Ok(())
    }

    fn check_term(&self, term: &Term) -> Result<()> {
        if let Some(session) = &term.session
            && !Rc::ptr_eq(session, &self.solver)
        {
            return Err(invalid("term belongs to another solver session"));
        }
        Ok(())
    }

    pub(super) fn mapped_memory<'image>(&self, image: &'image Image) -> Memory<'image> {
        Memory::at(image, self.layout)
    }

    fn is_uninitialized(&self, address: u64) -> bool {
        self.uninitialized
            .range(..=address)
            .next_back()
            .is_some_and(|(_, &end)| address < end)
    }

    fn unwritten_byte(&self, address: u64) -> Result<Term> {
        if let Some(byte) = self.unwritten.borrow().get(&address) {
            return Ok(byte.clone());
        }
        let byte = self.symbolic_byte()?;
        self.unwritten.borrow_mut().insert(address, byte.clone());
        Ok(byte)
    }

    /// Takes `size` bytes of the heap at a multiple of `alignment`.
    fn take_heap(&mut self, image: &Image, size: u64, alignment: u64) -> Result<u64> {
        let memory = self.mapped_memory(image);
        let limit = memory.heap_base + crate::emulation::HEAP_SIZE;
        let start = self.heap_next.next_multiple_of(alignment);
        let Some(end) = start.checked_add(size).filter(|end| *end <= limit) else {
            return Err(invalid("the 16 MiB heap is exhausted"));
        };
        self.heap_next = end;
        Ok(start)
    }

    pub fn read_memory(
        &self,
        binary: &dyn crate::emulation::Executable,
        address: u64,
        size: usize,
    ) -> Result<Vec<Term>> {
        self.check_binary(binary)?;
        let memory = self.mapped_memory(binary.image());
        if !memory.check(address, size as u64, /* write */ false) {
            return Err(memory_failure(&memory));
        }
        let mut bytes = Vec::new();
        for offset in 0..size {
            let at = address + offset as u64;
            bytes.push(match self.memory.get(&at) {
                Some(byte) => byte.clone(),
                None if self.is_uninitialized(at) => self.unwritten_byte(at)?,
                None => Term::constant(u64::from(memory.byte(at))),
            });
        }
        if memory.fault.borrow().is_some() {
            return Err(memory_failure(&memory));
        }
        Ok(bytes)
    }

    /// Writes low eight bits of each term to writable concrete byte addresses.
    pub fn write_memory(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        address: u64,
        bytes: &[Term],
    ) -> Result<()> {
        self.check_binary(binary)?;
        let memory = self.mapped_memory(binary.image());
        if !memory.check(address, bytes.len() as u64, /* write */ true) {
            return Err(memory_failure(&memory));
        }
        for (offset, byte) in bytes.iter().enumerate() {
            let byte = self.low(byte, 8)?;
            self.require_defined(&byte, 8)?;
            let at = address + offset as u64;
            if self.steps == 0 {
                self.input_memory.insert(at, byte.clone());
            }
            Rc::make_mut(&mut self.memory).insert(at, byte);
        }
        Ok(())
    }

    /// Adds a comparison constraint. Width must be 1..64 bits.
    pub fn constrain(&mut self, cond: Cond, lhs: &Term, rhs: &Term, bits: u32) -> Result<()> {
        self.check_term(lhs)?;
        self.check_term(rhs)?;
        self.require_defined(lhs, bits)?;
        self.require_defined(rhs, bits)?;
        if !(1..=64).contains(&bits) {
            return Err(invalid("constraint width must be 1..64"));
        }
        Rc::make_mut(&mut self.constraints).push(smt::condition(cond, &lhs.text, &rhs.text, bits));
        Ok(())
    }

    /// Checks the complete path constraints without changing them.
    pub fn satisfiable(&self) -> Result<bool> {
        let model = self
            .solver
            .borrow_mut()
            .query(&self.constraints, None, None)?;
        Ok(model.is_some())
    }

    /// Whether the path constraints admit `condition`.
    pub(super) fn possible(&self, condition: &str) -> Result<bool> {
        let mut solver = self.solver.borrow_mut();
        let model = solver.query(&self.constraints, Some(condition), None)?;
        Ok(model.is_some())
    }

    /// Enumerates up to `count` unsigned values, in increasing order.
    pub fn evaluate(&self, term: &Term, count: usize) -> Result<Vec<u64>> {
        self.check_term(term)?;
        if count > 256 {
            return Err(invalid("value count exceeds 256"));
        }
        self.enumerate(term, count)
    }

    fn enumerate(&self, term: &Term, count: usize) -> Result<Vec<u64>> {
        self.require_defined(term, 64)?;
        let mut constraints = self.constraints.to_vec();
        let mut values = Vec::new();
        for _ in 0..count {
            let Some(value) = self.extreme(term, &constraints, /* maximum */ false)? else {
                break;
            };
            values.push(value);
            constraints.push(format!("(bvugt {} {})", term.text, smt::constant(value)));
        }
        Ok(values)
    }

    /// Returns the unsigned minimum and maximum, or None for an infeasible state.
    pub fn bounds(&self, term: &Term) -> Result<Option<(u64, u64)>> {
        self.check_term(term)?;
        let smallest = self.extreme(term, &self.constraints, /* maximum */ false)?;
        let Some(minimum) = smallest else {
            return Ok(None);
        };
        let extreme = self.extreme(term, &self.constraints, /* maximum */ true)?;
        let Some(maximum) = extreme else {
            return Err(invalid(
                "solver gave inconsistent satisfiability results for bounds",
            ));
        };
        Ok(Some((minimum, maximum)))
    }

    fn extreme(&self, term: &Term, constraints: &[String], maximum: bool) -> Result<Option<u64>> {
        self.require_defined(term, 64)?;
        let Some(model) = self
            .solver
            .borrow_mut()
            .query(constraints, None, Some(&term.text))?
        else {
            return Ok(None);
        };
        if let Some(value) = term.concrete {
            return Ok(Some(value));
        }
        let mut low = if maximum { model } else { 0 };
        let mut high = if maximum {
            semantics::mask(term.bits)
        } else {
            model
        };
        while low < high {
            let middle = low + (high - low) / 2;
            let trial = format!(
                "({} {} {})",
                if maximum { "bvugt" } else { "bvule" },
                term.text,
                smt::constant(middle)
            );
            let mut solver = self.solver.borrow_mut();
            let sat = solver.query(constraints, Some(&trial), None)?.is_some();
            if sat == maximum {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        Ok(Some(low))
    }

    fn low(&self, value: &Term, bits: u32) -> Result<Term> {
        self.check_term(value)?;
        let mask = semantics::mask(bits);
        match value.concrete {
            Some(value) => Ok(Term::constant(value & mask)),
            None => {
                let mut result = self.bind(smt::low(&value.text, bits))?;
                result.defined = value.defined | !mask;
                result.bits = value.bits.min(bits);
                Ok(result)
            }
        }
    }

    fn require_defined(&self, value: &Term, bits: u32) -> Result<()> {
        let mask = semantics::mask(bits);
        if value.defined & mask != mask {
            return Err(invalid("value depends on an undefined register"));
        }
        Ok(())
    }

    fn resolve(&self, term: Term) -> Evaluation<u64> {
        self.require_defined(&term, 64)?;
        if let Some(value) = term.concrete {
            return Ok(value);
        }
        let value = self
            .solver
            .borrow_mut()
            .query(&self.constraints, None, Some(&term.text))?;
        if let Some(value) = value {
            let other = format!("(not (= {} {}))", term.text, smt::constant(value));
            if !self.possible(&other)? {
                return Ok(value);
            }
        }
        let values = self.enumerate(&term, self.options.address_limit + 1)?;
        if values.len() == 1 {
            return Ok(values[0]);
        }
        let limited = values.len() > self.options.address_limit;
        Err(Failure::Address(
            term,
            values
                .into_iter()
                .take(self.options.address_limit)
                .collect(),
            limited,
        ))
    }

    fn store(&mut self, image: &Image, address: u64, term: &Term, width: u8) -> Result<()> {
        if width == 0 || width > 8 {
            return Err(invalid("invalid memory width"));
        }
        self.require_defined(term, u32::from(width) * 8)?;
        let memory = self.mapped_memory(image);
        if !memory.check(address, u64::from(width), /* write */ true) {
            return Err(memory_failure(&memory));
        }
        for byte in 0..width {
            let value = match term.concrete {
                Some(value) => Term::constant((value >> (u32::from(byte) * 8)) & 255),
                None => self.bind(smt::low(
                    &format!(
                        "(bvlshr {} {})",
                        term.text,
                        smt::constant(u64::from(byte) * 8)
                    ),
                    8,
                ))?,
            };
            Rc::make_mut(&mut self.memory).insert(address + u64::from(byte), value);
        }
        Ok(())
    }

    fn eval(
        &self,
        binary: &dyn crate::emulation::Executable,
        expression: &Expr,
    ) -> Evaluation<Term> {
        match expression {
            Expr::Const(value) => return Ok(Term::constant(*value)),
            Expr::Reg { index, width } => {
                if !(1..=64).contains(width) {
                    return Err(invalid("invalid register width").into());
                }
                let register = self.read_register(*index)?;
                let truncated = self.low(&register, u32::from(*width))?;
                return Ok(truncated);
            }
            Expr::Load {
                addr,
                width,
                signed,
            } => {
                if *width == 0 || *width > 8 {
                    return Err(invalid("invalid load width").into());
                }
                let address_term = self.eval(binary, addr)?;
                let address = match self.resolve(address_term) {
                    Ok(address) => address,
                    Err(Failure::Address(term, values, limited)) => {
                        let table_result =
                            self.table_load(binary, &term, &values, *width, *signed)?;
                        if let Some(value) = table_result {
                            return Ok(value);
                        }
                        return Err(Failure::Address(term, values, limited));
                    }
                    Err(error) => return Err(error),
                };
                let bytes = self.read_memory(binary, address, usize::from(*width))?;
                let mut text = smt::constant(0);
                let mut concrete = Some(0u64);
                for (index, byte) in bytes.iter().enumerate() {
                    text = format!(
                        "(bvor {text} (bvshl {} {}))",
                        byte.text,
                        smt::constant(index as u64 * 8)
                    );
                    concrete = concrete
                        .zip(byte.concrete)
                        .map(|(sum, byte)| sum | (byte << (index * 8)));
                }
                if *signed {
                    text = smt::signed(&text, u32::from(*width) * 8);
                    concrete = concrete
                        .map(|value| semantics::sign_extend(value, u32::from(*width) * 8) as u64);
                }
                return Ok(match concrete {
                    Some(value) => Term::constant(value),
                    None => self.bind(text)?,
                });
            }
            Expr::Select {
                cond,
                lhs,
                rhs,
                then,
                els,
            } => {
                let a = self.eval(binary, lhs)?;
                let b = self.eval(binary, rhs)?;
                let bits = semantics::operand_width(lhs, rhs);
                self.require_defined(&a, bits)?;
                self.require_defined(&b, bits)?;
                if let (Some(a), Some(b)) = (a.concrete, b.concrete) {
                    return self.eval(
                        binary,
                        if semantics::holds(*cond, a, b, bits) {
                            then
                        } else {
                            els
                        },
                    );
                }
                let test = smt::condition(*cond, &a.text, &b.text, bits);
                if let (Ok(then), Ok(els)) = (self.eval(binary, then), self.eval(binary, els)) {
                    let mut value =
                        self.bind(format!("(ite {test} {} {})", then.text, els.text))?;
                    value.defined = then.defined & els.defined;
                    value.bits = then.bits.max(els.bits);
                    return Ok(value);
                }
                // One side is no value in this state: only the paths that
                // choose it need it.
                let test = self.predicate(&test)?;
                let choice = self.resolve(test)?;
                return self.eval(binary, if choice == 1 { then } else { els });
            }
            Expr::SignExtend { width, .. } if !(1..=8).contains(width) => {
                return Err(invalid("invalid extension width").into());
            }
            Expr::Apply {
                op: vlk_ir::ir::Operation::Undefined,
                ..
            } => return Err(invalid("undefined operation result").into()),
            _ => {}
        }
        let mut operands = Vec::new();
        let mut all_concrete = true;
        for child in vlk_ir::ir::visit::children(expression) {
            let value = self.eval(binary, child)?;
            all_concrete &= value.concrete.is_some();
            operands.push((child, value));
        }
        if all_concrete {
            let convention = super::Convention {
                arguments: &[],
                clobbered: &[],
            };
            let machine = super::Machine {
                strict_memory: None,
                data: None,
                faulted: false,
                source: None,
                isa: binary.image().isa,
                big_endian: false,
                convention: &convention,
                seed: 0,
                registers: rustc_hash::FxHashMap::default(),
                memory: rustc_hash::FxHashMap::default(),
                calls: Vec::new(),
                blocks: &[],
                block_indices_by_address: rustc_hash::FxHashMap::default(),
                result_extensions: &super::NO_EXTENSIONS,
                undefined_read: std::cell::Cell::new(None),
                touched: std::cell::RefCell::default(),
            };
            let concrete: Vec<(&Expr, u64)> = operands
                .iter()
                .map(|(expr, value)| (*expr, value.concrete.expect("all operands are concrete")))
                .collect();
            return match machine.eval_resolved(expression, &concrete) {
                Ok(value) => Ok(Term::constant(value)),
                Err(reason) => Err(invalid(reason).into()),
            };
        }
        if let Expr::Apply { op, args } = expression
            && (args.len() != op.arity()
                || !matches!(
                    op,
                    vlk_ir::ir::Operation::Narrow(16 | 32 | 64)
                        | vlk_ir::ir::Operation::Pack {
                            from: 16 | 32 | 64,
                            ..
                        }
                        | vlk_ir::ir::Operation::CountLeadingZeros(8 | 16 | 32 | 64)
                        | vlk_ir::ir::Operation::InterleaveLow(8 | 16 | 32)
                        | vlk_ir::ir::Operation::InterleaveHigh(8 | 16 | 32)
                        | vlk_ir::ir::Operation::Widen {
                            bits: 8 | 16 | 32,
                            ..
                        }
                        | vlk_ir::ir::Operation::SumLanes(8 | 16 | 32 | 64)
                        | vlk_ir::ir::Operation::Lanes(
                            vlk_ir::ir::LaneOp::Add | vlk_ir::ir::LaneOp::ShiftRight,
                            8 | 16 | 32 | 64
                        )
                ))
        {
            return Err(invalid(format!("unsupported symbolic operation: {op:?}")).into());
        }
        let terms: Vec<(&Expr, &str)> = operands
            .iter()
            .map(|(expr, value)| (*expr, value.text.as_str()))
            .collect();
        let translated = smt::resolved_value(expression, &terms);
        // Undefined arithmetic is an execution error, rather than a silently removed path.
        let is_division = matches!(
            expression,
            Expr::Bin {
                op: vlk_ir::ir::BinOp::DivU
                    | vlk_ir::ir::BinOp::DivS
                    | vlk_ir::ir::BinOp::ModU
                    | vlk_ir::ir::BinOp::ModS,
                ..
            }
        );
        if is_division && self.possible(&format!("(not {})", translated.defined))? {
            return Err(invalid("arithmetic may be undefined (division by zero)").into());
        }
        let mut result = self.bind(translated.term)?;
        if operands.iter().any(|(_, term)| term.defined != u64::MAX) {
            result.defined = match expression {
                Expr::Bin { op, .. } => {
                    let a = &operands[0].1;
                    let b = &operands[1].1;
                    defined_binary(*op, a, b)
                }
                _ => 0,
            };
        }
        Ok(result)
    }

    /// Evaluates a lifted expression in the current register and memory state.
    /// A symbolic memory address must have exactly one possible value here.
    pub fn expression(
        &self,
        binary: &dyn crate::emulation::Executable,
        expression: &Expr,
    ) -> Result<Term> {
        self.check_binary(binary)?;
        match self.eval(binary, expression) {
            Ok(term) => Ok(term),
            Err(Failure::Error(error)) => Err(error),
            Err(Failure::Stop(stop)) => Err(invalid(stop.to_string())),
            Err(Failure::Address(_, _, _)) => Err(invalid("expression requires a fork; use step")),
        }
    }

    #[must_use]
    pub fn address(&self) -> u64 {
        self.address
    }

    fn jump(&mut self, binary: &dyn crate::emulation::Executable, target: u64) -> Result<()> {
        if let Some(block) = self.cursor.code.block_at(target) {
            self.cursor.block = block;
            self.cursor.statement = 0;
            return Ok(());
        }
        let code = if binary.image().functions.contains_key(&target)
            || binary.image().imports.contains_key(&target)
        {
            Rc::new(Code::new(vec![Block {
                start: target,
                stmts: vec![Stmt {
                    at: None,
                    kind: StmtKind::Call(Call {
                        target: Some(target),
                        ..Call::new(
                            CallKind::Tail,
                            vlk_analysis::lift::convention_of(binary.program(), target),
                        )
                    }),
                }],
            }]))
        } else {
            lift(&self.lifted, binary.program(), target)?
        };
        self.cursor = Cursor::new(code);
        Ok(())
    }

    /// Continues at `target`; the state stops where that is no code.
    fn enter(&mut self, binary: &dyn crate::emulation::Executable, target: u64) {
        if let Err(error) = self.jump(binary, target) {
            self.stop = Some(Stop::Failed(error.to_string()));
        }
    }

    fn follow(&mut self, binary: &dyn crate::emulation::Executable, target: Option<u64>) {
        match target {
            Some(target) => self.enter(binary, target),
            None => {
                self.stop = Some(Stop::Failed(
                    "unsupported switch without default".to_owned(),
                ))
            }
        }
    }

    /// Runs until a branch or stop address. Returned successors may be stepped independently.
    pub fn step(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        until: &[u64],
    ) -> Result<Step> {
        self.check_binary(binary)?;
        for &address in until {
            let imported = binary.image().imports.contains_key(&address)
                || binary
                    .image()
                    .functions
                    .get(&address)
                    .is_some_and(|function| function.is_import_stub());
            if imported {
                return Err(invalid(format!(
                    "stopping at imported address 0x{address:x} is unsupported; use the call-site address"
                )));
            }
        }
        loop {
            if let Some(reason) = &self.stop {
                return Ok(Step::Stopped(reason.clone()));
            }
            let code = Rc::clone(&self.cursor.code);
            let Some(block) = code.blocks.get(self.cursor.block) else {
                return Ok(Step::Stopped(Stop::LeftCode));
            };
            let Some(statement) = block.stmts.get(self.cursor.statement) else {
                self.cursor.block += 1;
                self.cursor.statement = 0;
                continue;
            };
            if let StmtKind::Assign {
                dest,
                value: Expr::Const(address),
                ..
            } = &statement.kind
                && dest.index == vlk_analysis::lift::execution::ADDRESS
            {
                self.address = *address;
                if until.contains(address) {
                    return Ok(Step::Reached);
                }
            }
            if self.steps >= self.options.step_limit {
                return Ok(Step::Stopped(Stop::StepBudget));
            }
            // A call or a return may change the state before it finds an
            // address it must fork on; other statements find theirs first.
            let before = matches!(&statement.kind, StmtKind::Call(_) | StmtKind::Ret { .. })
                .then(|| self.clone());
            self.steps += 1;
            self.cursor.statement += 1;
            match self.statement(binary, statement, until) {
                Ok(Some(Step::Branch(states))) => {
                    self.stop = Some(Stop::Forked);
                    return Ok(Step::Branch(states));
                }
                Ok(Some(Step::Stopped(reason))) => {
                    self.stop = Some(reason.clone());
                    return Ok(Step::Stopped(reason));
                }
                Ok(Some(Step::Reached)) => return Ok(Step::Reached),
                Ok(None) => {}
                Err(Failure::Stop(reason)) => {
                    self.stop = Some(reason.clone());
                    return Ok(Step::Stopped(reason));
                }
                Err(Failure::Error(error)) => {
                    let reason = Stop::Failed(format!("0x{:x}: {error}", self.address));
                    self.stop = Some(reason.clone());
                    return Ok(Step::Stopped(reason));
                }
                Err(Failure::Address(term, values, limited)) => {
                    let before = before.unwrap_or_else(|| {
                        let mut state = self.clone();
                        state.steps -= 1;
                        state.cursor.statement -= 1;
                        state
                    });
                    let mut successors = Vec::new();
                    for value in values {
                        let mut state = before.clone();
                        Rc::make_mut(&mut state.constraints).push(format!(
                            "(= {} {})",
                            term.text,
                            smt::constant(value)
                        ));
                        successors.push(state);
                    }
                    if limited {
                        // A separate stopped successor preserves the incomplete-search diagnostic.
                        let mut state = before;
                        state.stop = Some(Stop::AddressBound);
                        successors.push(state);
                    }
                    self.stop = Some(Stop::Forked);
                    return Ok(Step::Branch(successors));
                }
            }
        }
    }

    fn statement(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        statement: &Stmt,
        until: &[u64],
    ) -> Evaluation<Option<Step>> {
        match &statement.kind {
            StmtKind::Assign { dest, value, .. } => {
                if dest.index == vlk_analysis::lift::execution::ADDRESS {
                    Rc::make_mut(&mut self.path).push(self.address);
                } else {
                    let value = self.eval(binary, value)?;
                    let value = self.low(&value, u32::from(dest.width))?;
                    self.registers.insert(dest.index, value);
                }
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let address_term = self.eval(binary, addr)?;
                let address = self.resolve(address_term)?;
                let value = self.eval(binary, value)?;
                self.store(binary.image(), address, &value, *width)?;
            }
            StmtKind::Brif {
                cond,
                lhs,
                rhs,
                target,
                ..
            } => {
                let a = self.eval(binary, lhs)?;
                let b = self.eval(binary, rhs)?;
                let bits = semantics::operand_width(lhs, rhs);
                self.require_defined(&a, bits)?;
                self.require_defined(&b, bits)?;
                let test = smt::condition(*cond, &a.text, &b.text, bits);
                let otherwise = format!("(not {test})");
                let feasible = match (a.concrete, b.concrete) {
                    (Some(a), Some(b)) => {
                        let holds = semantics::holds(*cond, a, b, bits);
                        [holds, !holds]
                    }
                    _ => [self.possible(&test)?, self.possible(&otherwise)?],
                };
                if let Some(observations) = &self.branch_observations {
                    let mut observations = observations.borrow_mut();
                    let sides = observations.sides.entry(self.address).or_default();
                    sides[0] |= feasible[0];
                    sides[1] |= feasible[1];
                }
                match feasible {
                    [true, false] => self.enter(binary, *target),
                    [false, true] => {}
                    [false, false] => return Ok(Some(Step::Branch(Vec::new()))),
                    [true, true] => {
                        let mut taken = self.clone();
                        Rc::make_mut(&mut taken.constraints).push(test);
                        taken.enter(binary, *target);
                        let mut fallthrough = self.clone();
                        Rc::make_mut(&mut fallthrough.constraints).push(otherwise);
                        return Ok(Some(Step::Branch(vec![taken, fallthrough])));
                    }
                }
            }
            StmtKind::Switch {
                index,
                cases,
                default,
                ..
            } => {
                let index = self.eval(binary, index)?;
                let mut possible = Vec::new();
                if let Some(value) = index.concrete {
                    let case = cases.iter().find(|(case, _)| *case as u64 == value);
                    let target = case.map(|&(_, target)| target).or(*default);
                    possible.push((String::new(), target));
                } else {
                    let mut others = Vec::new();
                    for &(value, target) in cases {
                        let test = format!("(= {} {})", index.text, smt::constant(value as u64));
                        if self.possible(&test)? {
                            others.push(format!("(not {test})"));
                            possible.push((test, Some(target)));
                        }
                    }
                    let test = format!("(and true {})", others.join(" "));
                    if self.possible(&test)? {
                        possible.push((test, *default));
                    }
                }
                if let [(_, target)] = possible[..] {
                    self.follow(binary, target);
                    return Ok(None);
                }
                let mut states = Vec::new();
                for (test, target) in possible {
                    let mut state = self.clone();
                    Rc::make_mut(&mut state.constraints).push(test);
                    state.follow(binary, target);
                    states.push(state);
                }
                return Ok(Some(Step::Branch(states)));
            }
            StmtKind::Br { target, .. } => self.jump(binary, *target)?,
            StmtKind::BrIndirect { target, .. } => {
                let evaluated = self.eval(binary, target)?;
                let target = self.resolve(evaluated)?;
                self.jump(binary, target)?;
            }
            StmtKind::Call(Call {
                kind,
                target,
                through,
                convention,
                outputs,
                ..
            }) => {
                if *kind == CallKind::Syscall {
                    return match self.syscall(binary, *convention, outputs)? {
                        true => Ok(Some(Step::Stopped(Stop::Exit))),
                        false => Ok(None),
                    };
                }
                let target = match target {
                    Some(target) => *target,
                    None => match through {
                        Some(expression @ Expr::Load { addr, .. }) if matches!(addr.as_ref(), Expr::Const(slot) if binary.image().imports.contains_key(slot)) =>
                        {
                            let Expr::Const(slot) = addr.as_ref() else {
                                return Err(invalid("invalid import slot").into());
                            };
                            if self
                                .memory
                                .range(*slot..slot.saturating_add(8))
                                .next()
                                .is_some()
                            {
                                let evaluated = self.eval(binary, expression)?;
                                self.resolve(evaluated)?
                            } else {
                                *slot
                            }
                        }
                        Some(expression) => {
                            let evaluated = self.eval(binary, expression)?;
                            self.resolve(evaluated)?
                        }
                        None => return Err(invalid("unsupported call target").into()),
                    },
                };
                self.call(binary, target, *convention, *kind, outputs, until)?;
            }
            StmtKind::Ret { value, .. } => {
                let value = self.eval(binary, value)?;
                self.registers.insert(vlk_arch::arch::RETURN, value);
                return self.return_from_call(binary, /* machine_return */ true);
            }
            StmtKind::Machine {
                instruction:
                    vlk_ir::ir::MachineInstruction::Fence(_)
                    | vlk_ir::ir::MachineInstruction::X86Fence { .. },
                ..
            } => {}
            StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::Atomic { op, width, .. },
                inputs,
                outputs,
                ..
            } => {
                self.atomic(binary, *op, *width, inputs, outputs)?;
            }
            StmtKind::Machine {
                instruction:
                    vlk_ir::ir::MachineInstruction::ArmSystem {
                        register: 0x5e82,
                        write,
                    },
                inputs,
                outputs,
                ..
            } if self.isa == Isa::AArch64 => {
                let register = vlk_arch::arch::aarch64::TPIDR_EL0;
                if *write {
                    let value = self.eval(binary, &inputs[0])?;
                    self.registers.insert(register, value);
                } else {
                    let value = self.read_register(register)?;
                    self.registers.insert(outputs[0].index, value);
                }
            }
            StmtKind::Trap => return Ok(Some(Step::Stopped(Stop::Trap))),
            StmtKind::ExceptionReturn => {
                return Ok(Some(Step::Stopped(Stop::ExceptionReturn)));
            }
            StmtKind::Unsupported { text, .. } => {
                return Err(invalid(format!("unsupported instruction: {text}")).into());
            }
            _ => {
                return Err(
                    invalid(format!("unsupported symbolic statement: {statement:?}")).into(),
                );
            }
        }
        Ok(None)
    }

    fn atomic(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        op: vlk_ir::ir::AtomicOp,
        width: u8,
        inputs: &[Expr],
        outputs: &[vlk_ir::ir::RegRef],
    ) -> Evaluation<()> {
        if !(1..=8).contains(&width) {
            return Err(invalid("invalid atomic memory width").into());
        }
        let mut args = Vec::with_capacity(inputs.len());
        for input in inputs {
            let evaluated = self.eval(binary, input)?;
            args.push(evaluated);
        }
        let address = match args.first() {
            Some(address) => self.resolve(address.clone())?,
            None => return Err(invalid("missing atomic memory address").into()),
        };
        if outputs.len() == 2 {
            self.atomic_compare_exchange_pair(binary, width, address, &args, outputs)
        } else {
            self.atomic_operation(binary, op, width, address, &args, outputs)
        }
    }

    /// Runs an atomic compare-and-exchange of a value held in two registers,
    /// each half as wide as the memory operand.
    fn atomic_compare_exchange_pair(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        width: u8,
        address: u64,
        args: &[Term],
        outputs: &[vlk_ir::ir::RegRef],
    ) -> Evaluation<()> {
        let half = width / 2;
        if half == 0 || args.len() < 5 {
            return Err(invalid("invalid paired atomic operands").into());
        }
        let Some(upper) = address.checked_add(u64::from(half)) else {
            return Err(invalid("atomic memory address overflows").into());
        };
        let low = self.eval(
            binary,
            &Expr::Load {
                addr: Box::new(Expr::Const(address)),
                width: half,
                signed: false,
            },
        )?;
        let high = self.eval(
            binary,
            &Expr::Load {
                addr: Box::new(Expr::Const(upper)),
                width: half,
                signed: false,
            },
        )?;
        let bits = u32::from(half) * 8;
        let low_expected = self.low(&args[2], bits)?;
        let high_expected = self.low(&args[4], bits)?;
        self.require_defined(&low, bits)?;
        self.require_defined(&high, bits)?;
        self.require_defined(&low_expected, bits)?;
        self.require_defined(&high_expected, bits)?;
        let matches = match (
            low.concrete,
            high.concrete,
            low_expected.concrete,
            high_expected.concrete,
        ) {
            (Some(low), Some(high), Some(low_expected), Some(high_expected)) => {
                Some(low == low_expected && high == high_expected)
            }
            _ => None,
        };
        if matches != Some(false) {
            if matches == Some(true) {
                self.store(binary.image(), address, &args[1], half)?;
                self.store(binary.image(), upper, &args[3], half)?;
            } else {
                let low_replacement = self.low(&args[1], bits)?;
                let high_replacement = self.low(&args[3], bits)?;
                let condition = format!(
                    "(and (= {} {}) (= {} {}))",
                    low.text, low_expected.text, high.text, high_expected.text
                );
                let low_half = self.bind(format!(
                    "(ite {condition} {} {})",
                    low_replacement.text, low.text
                ))?;
                let high_half = self.bind(format!(
                    "(ite {condition} {} {})",
                    high_replacement.text, high.text
                ))?;
                self.store(binary.image(), address, &low_half, half)?;
                self.store(binary.image(), upper, &high_half, half)?;
            }
        }
        let low_result = self.low(&low, u32::from(outputs[0].width))?;
        let high_result = self.low(&high, u32::from(outputs[1].width))?;
        self.registers.insert(outputs[0].index, low_result);
        self.registers.insert(outputs[1].index, high_result);
        Ok(())
    }

    fn atomic_operation(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        op: vlk_ir::ir::AtomicOp,
        width: u8,
        address: u64,
        args: &[Term],
        outputs: &[vlk_ir::ir::RegRef],
    ) -> Evaluation<()> {
        use vlk_ir::ir::AtomicOp;

        let bits = u32::from(width) * 8;
        let evaluated = self.eval(
            binary,
            &Expr::Load {
                addr: Box::new(Expr::Const(address)),
                width,
                signed: false,
            },
        )?;
        let old = self.low(&evaluated, bits)?;
        let operand = match args.get(1) {
            Some(operand) => self.low(operand, bits)?,
            None => Term::constant(0),
        };
        self.require_defined(&old, bits)?;
        self.require_defined(&operand, bits)?;
        let expected = match args.get(2) {
            Some(expected) => self.low(expected, bits)?,
            None => Term::constant(0),
        };
        self.require_defined(&expected, bits)?;
        if let Some(output) = outputs.first() {
            let result = self.low(&old, u32::from(output.width))?;
            self.registers.insert(output.index, result);
        }
        let matches = old
            .concrete
            .zip(expected.concrete)
            .map(|(old, expected)| old == expected);
        let writes = match op {
            AtomicOp::Load => false,
            AtomicOp::CompareExchange => matches != Some(false),
            _ => true,
        };
        let binary_operation = |name: &str| format!("({name} {} {})", old.text, operand.text);
        let extreme = |name: &str, old_side: String, operand_side: String| {
            let test = format!("({name} {old_side} {operand_side})");
            format!("(ite {test} {} {})", old.text, operand.text)
        };
        let signed = |term: &Term| smt::signed(&term.text, bits);
        let expression = match op {
            AtomicOp::Add => binary_operation("bvadd"),
            AtomicOp::Sub => binary_operation("bvsub"),
            AtomicOp::And => binary_operation("bvand"),
            AtomicOp::Or => binary_operation("bvor"),
            AtomicOp::Xor => binary_operation("bvxor"),
            AtomicOp::Exchange | AtomicOp::Store => operand.text.clone(),
            AtomicOp::Load => old.text.clone(),
            // A failed comparison stores what memory held.
            AtomicOp::CompareExchange => format!(
                "(ite (= {} {}) {} {})",
                old.text, expected.text, operand.text, old.text
            ),
            AtomicOp::Min => extreme("bvsle", signed(&old), signed(&operand)),
            AtomicOp::Max => extreme("bvsge", signed(&old), signed(&operand)),
            AtomicOp::MinUnsigned => extreme("bvule", old.text.clone(), operand.text.clone()),
            AtomicOp::MaxUnsigned => extreme("bvuge", old.text.clone(), operand.text.clone()),
        };
        let value = match (op, old.concrete, operand.concrete) {
            (AtomicOp::Exchange | AtomicOp::Store, _, _) => operand,
            (AtomicOp::CompareExchange, _, _) if matches == Some(true) => operand,
            (AtomicOp::CompareExchange, _, _) if matches.is_none() => {
                self.bind(smt::low(&expression, bits))?
            }
            (_, Some(old), Some(operand)) => {
                Term::constant(op.stored(old, operand, expected.concrete, bits))
            }
            _ => self.bind(smt::low(&expression, bits))?,
        };
        if writes {
            self.store(binary.image(), address, &value, width)?;
        }
        Ok(())
    }

    fn inputs(&self) -> Result<Inputs> {
        let mut state = self.clone();
        let mut result = Inputs::default();
        let mut scanned_values = Vec::new();
        for scanned in &self.scanned_integers {
            let Some(value) = state.solver.borrow_mut().query(
                &state.constraints,
                None,
                Some(&scanned.value.text),
            )?
            else {
                return Err(invalid("reached state is unsatisfiable"));
            };
            Rc::make_mut(&mut state.constraints).push(format!(
                "(= {} {})",
                scanned.value.text,
                smt::constant(value)
            ));
            scanned_values.push(value);
        }
        let mut choose = |term: &Term| -> Result<u64> {
            let extreme = state.extreme(term, &state.constraints, /* maximum */ false)?;
            let Some(value) = extreme else {
                return Err(invalid("reached state is unsatisfiable"));
            };
            Rc::make_mut(&mut state.constraints).push(format!(
                "(= {} {})",
                term.text,
                smt::constant(value)
            ));
            Ok(value)
        };
        for (path, terms) in &self.input_files {
            let mut bytes = Vec::new();
            for term in terms {
                let chosen = choose(term)?;
                bytes.push(chosen as u8);
            }
            result.files.insert(path.clone(), bytes);
        }
        let mut scanned_bytes = vec![false; self.stdin.len()];
        for scanned in &self.scanned_integers {
            let Some(end) = scanned.start.checked_add(scanned.length) else {
                return Err(invalid("scanf input range overflows"));
            };
            let Some(bytes) = scanned_bytes.get_mut(scanned.start..end) else {
                return Err(invalid("scanf input range is unavailable"));
            };
            bytes.fill(true);
        }
        for (index, byte) in self.stdin.iter().enumerate() {
            result.stdin.push(if scanned_bytes[index] {
                0
            } else {
                let chosen = choose(byte)?;
                chosen as u8
            });
        }
        for (scanned, value) in self.scanned_integers.iter().zip(scanned_values) {
            let (sign, magnitude) = if scanned.canonical {
                if scanned.unsigned {
                    (Some(b'+'), u64::from(value as u32))
                } else {
                    let signed = value as i64;
                    (
                        Some(if signed < 0 { b'-' } else { b'+' }),
                        signed.unsigned_abs(),
                    )
                }
            } else if scanned.unsigned {
                if scanned.sign == Some(b'-') {
                    (scanned.sign, u64::from(0u32.wrapping_sub(value as u32)))
                } else {
                    (scanned.sign, u64::from(value as u32))
                }
            } else {
                let signed = value as i64;
                if (scanned.sign == Some(b'-') && signed > 0)
                    || (scanned.sign != Some(b'-') && signed < 0)
                {
                    return Err(invalid("scanf model does not match its sign"));
                }
                (scanned.sign, signed.unsigned_abs())
            };
            let digits = format!("{:0>width$}", magnitude, width = scanned.digits);
            let mut replacement = vec![b' '; scanned.whitespace];
            if let Some(sign) = sign {
                replacement.push(sign);
            }
            replacement.extend_from_slice(digits.as_bytes());
            if replacement.len() != scanned.length {
                return Err(invalid("scanf model changes the input token length"));
            }
            let Some(end) = scanned.start.checked_add(scanned.length) else {
                return Err(invalid("scanf input range overflows"));
            };
            let Some(bytes) = result.stdin.get_mut(scanned.start..end) else {
                return Err(invalid("scanf input range is unavailable"));
            };
            bytes.copy_from_slice(&replacement);
        }
        for argument in &self.argv {
            let mut bytes = Vec::new();
            for byte in argument {
                let chosen = choose(byte)?;
                bytes.push(chosen as u8);
            }
            result.argv.push(bytes);
        }
        for (&index, term) in &self.arguments {
            let chosen = choose(term)?;
            result
                .arguments
                .insert(index, vlk_base::addr::format(chosen));
        }
        for (&address, term) in &self.input_memory {
            let chosen = choose(term)?;
            result
                .memory
                .insert(vlk_base::addr::format(address), chosen as u8);
        }
        for (&index, term) in &self.input_registers {
            let chosen = choose(term)?;
            result
                .registers
                .insert(index, vlk_base::addr::format(chosen));
        }
        for byte in &self.stdout {
            let chosen = choose(byte)?;
            result.stdout.push(chosen as u8);
        }
        for (path, terms) in &self.files.committed {
            let mut bytes = Vec::new();
            for term in terms {
                let chosen = choose(term)?;
                bytes.push(chosen as u8);
            }
            result.file_outputs.insert(path.clone(), bytes);
        }
        Ok(result)
    }

    fn visited(&self) -> Vec<String> {
        self.path
            .iter()
            .map(|&address| vlk_base::addr::format(address))
            .collect()
    }

    /// Explores successors from this state in deterministic depth-first order.
    pub fn explore(
        self,
        binary: &dyn crate::emulation::Executable,
        options: &Options,
    ) -> Result<Report> {
        if options.returns.is_some() && !options.find.is_empty() {
            return Err(invalid(
                "find addresses and return conditions are mutually exclusive",
            ));
        }
        let find: Vec<u64> = options
            .find
            .iter()
            .map(vlk_base::addr::Word::value)
            .collect::<Result<_>>()?;
        let avoid: Vec<u64> = options
            .avoid
            .iter()
            .map(vlk_base::addr::Word::value)
            .collect::<Result<_>>()?;
        if find.is_empty() && options.returns.is_none() {
            return Err(invalid("at least one find address is required"));
        }
        let until: Vec<u64> = find.iter().chain(&avoid).copied().collect();
        let mut pending = vec![self];
        let mut report = Report {
            found: false,
            reason: "paths exhausted".to_owned(),
            inputs: None,
            path: Vec::new(),
            paths: 0,
            diagnostics: Vec::new(),
        };
        let mut exhausted = true;
        let mut avoided = false;
        let mut stops: Vec<Stop> = Vec::new();
        while let Some(mut state) = pending.pop() {
            if report.paths >= options.path_limit {
                report.reason = "path budget".to_owned();
                exhausted = false;
                break;
            }
            report.paths += 1;
            let is_satisfiable = state.satisfiable()?;
            if !is_satisfiable {
                continue;
            }
            let step = state.step(binary, &until)?;
            for diagnostic in &state.model_diagnostics {
                if !report.diagnostics.contains(diagnostic) {
                    report.diagnostics.push(diagnostic.clone());
                }
            }
            match step {
                Step::Reached if avoid.contains(&state.address) => {
                    avoided = true;
                    report.diagnostics.push("avoided".to_owned());
                }
                Step::Reached => {
                    report.found = true;
                    report.reason = "found".to_owned();
                    let inputs = state.inputs()?;
                    report.inputs = Some(inputs);
                    report.path = state.visited();
                    report.path.push(vlk_base::addr::format(state.address));
                    return Ok(report);
                }
                Step::Branch(states) => pending.extend(states.into_iter().rev()),
                Step::Stopped(Stop::Return) if options.returns.is_some() => {
                    let Some(condition) = &options.returns else {
                        continue;
                    };
                    let (cond, value) = condition.comparison()?;
                    let returned = state.read_register(vlk_arch::arch::RETURN)?;
                    state.constrain(cond, &returned, &Term::constant(value), 64)?;
                    let satisfiable = state.satisfiable()?;
                    if satisfiable {
                        report.found = true;
                        report.reason = "found".into();
                        let found_inputs = state.inputs()?;
                        report.inputs = Some(found_inputs);
                        report.path = state.visited();
                        return Ok(report);
                    }
                }
                Step::Stopped(stop) => {
                    report.diagnostics.push(stop.to_string());
                    stops.push(stop);
                }
            }
        }
        if exhausted {
            if stops.is_empty() && avoided {
                report.reason = "all paths avoided".to_owned();
            } else if stops.contains(&Stop::AddressBound) {
                report.reason = Stop::AddressBound.to_string();
            } else if stops.contains(&Stop::StepBudget) {
                report.reason = Stop::StepBudget.to_string();
            } else if let Some(Stop::Failed(reason)) = stops
                .iter()
                .find(|stop| matches!(stop, Stop::Failed(text) if text.contains("unsupported")))
            {
                report.reason = reason.clone();
            }
        }
        report.diagnostics.sort();
        report.diagnostics.dedup();
        Ok(report)
    }
}

fn memory_failure(memory: &Memory<'_>) -> Error {
    invalid(
        memory
            .fault
            .borrow_mut()
            .take()
            .unwrap_or_else(|| "invalid memory access".to_owned()),
    )
}

fn lift(lifted: &Lifted, program: &Program, address: u64) -> Result<Rc<Code>> {
    if let Some(code) = lifted.borrow().get(&address) {
        return Ok(Rc::clone(code));
    }
    let ends = FxHashSet::default();
    let size =
        crate::eval::emulation::code_range(program.image(), address, &ends).map_err(invalid)?;
    let blocks = vlk_analysis::lift::lift_for_execution(program, address, size, &ends)
        .map_err(|error| invalid(format!("cannot lift 0x{address:x}: {error}")))?;
    let code = Rc::new(Code::new(blocks));
    lifted.borrow_mut().insert(address, Rc::clone(&code));
    Ok(code)
}

impl State {
    fn call(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        target: u64,
        convention: vlk_types::types::Convention,
        kind: CallKind,
        outputs: &[CallOutput],
        until: &[u64],
    ) -> Evaluation<()> {
        if kind == CallKind::Syscall {
            return Err(invalid("unsupported symbolic system call").into());
        }
        let image = binary.image();
        let library = Rc::clone(&self.cxx);
        let name = image
            .imports
            .get(&target)
            .map(String::as_str)
            .or_else(|| library.method(target))
            .or_else(|| library.local_name(image, target))
            .or_else(|| {
                image
                    .functions
                    .get(&target)
                    .filter(|function| function.is_import_stub())
                    .and_then(|function| function.name.as_deref())
            });
        let identification = if name.is_none() && !until.contains(&target) {
            let identifications = binary.symbolic_identifications()?;
            identifications.get(&target)
        } else {
            None
        };
        let candidate = identification.and_then(|evidence| {
            let first = evidence.candidates.first()?;
            (evidence.certainty == vlk_loader::loader::library::Certainty::Exact
                && evidence
                    .candidates
                    .iter()
                    .all(|candidate| candidate.name == first.name)
                && super::library::find(&first.name).is_some())
            .then_some(first)
        });
        let name = name.map(|display| library.imported(display).unwrap_or(display));
        let name = name.or_else(|| candidate.map(|candidate| candidate.name.as_str()));
        if let Some(name) = name {
            if let Some(candidate) = candidate {
                let diagnostic = format!(
                    "libc model at 0x{target:x}: {} (exact signature from {})",
                    candidate.name, candidate.set
                );
                if !self.model_diagnostics.contains(&diagnostic) {
                    self.model_diagnostics.push(diagnostic);
                }
            }
            if candidate.is_none() {
                let diagnostic = format!("import model at 0x{target:x}: {name} (import symbol)");
                if !self.model_diagnostics.contains(&diagnostic) {
                    self.model_diagnostics.push(diagnostic);
                }
            }
            return self.modelled_call(binary, name, convention, kind, outputs);
        }
        let code = lift(&self.lifted, binary.program(), target)?;
        if let Some(observations) = &self.branch_observations {
            record_branches(observations, &code.blocks);
        }
        if kind == CallKind::Tail {
            self.registers.retain(|index, _| {
                *index < vlk_ir::ir::TEMP_BASE || *index == vlk_analysis::lift::execution::DIRECTION
            });
            self.cursor = Cursor::new(code);
            return Ok(());
        }
        let sp = vlk_arch::arch::stack_pointer(image.isa);
        let stack_pointer = self.read_register(sp)?;
        let old_sp = self.resolve(stack_pointer)?;
        let pushed = convention.pushed_by_call() as u64;
        let Some(stack) = old_sp.checked_sub(pushed) else {
            return Err(invalid("call stack underflows").into());
        };
        if pushed != 0 {
            let instruction =
                super::emulation::x86_instruction_at(image, self.address).map_err(invalid)?;
            self.store(
                image,
                stack,
                &Term::constant(instruction.next_ip()),
                pushed as u8,
            )?;
        }
        let mut temporaries = BTreeMap::new();
        for (&index, value) in &self.registers {
            if index >= vlk_ir::ir::TEMP_BASE && index != vlk_analysis::lift::execution::DIRECTION {
                temporaries.insert(index, value.clone());
            }
        }
        self.registers.retain(|index, _| {
            *index < vlk_ir::ir::TEMP_BASE || *index == vlk_analysis::lift::execution::DIRECTION
        });
        self.returns.push(ReturnFrame {
            cursor: self.cursor.clone(),
            temporaries,
            outputs: outputs.to_vec(),
            pushed,
            return_address: if pushed != 0 {
                let x86_instruction_at_value =
                    super::emulation::x86_instruction_at(image, self.address).map_err(invalid)?;
                x86_instruction_at_value.next_ip()
            } else {
                self.address
                    .checked_add(4)
                    .ok_or_else(|| invalid("return address overflows"))?
            },
        });
        self.cursor = Cursor::new(code);
        self.registers.insert(sp, Term::constant(stack));
        Ok(())
    }

    fn place_result(&mut self, place: &super::results::Place, result: &Term) -> Result<()> {
        let mut held = self.low(result, place.bits)?;
        if let Some(value) = held.concrete {
            held = Term::constant(place.held(value));
        } else if let Some(extension) = place.extension.filter(|extension| extension.signed) {
            let extended = smt::signed(&held.text, u32::from(extension.bits));
            held = self.bind(smt::low(&extended, u32::from(extension.width)))?;
        }
        let width = u32::from(vlk_arch::arch::pointer_bytes(self.isa)) * 8;
        for (index, &register) in place.registers.iter().enumerate() {
            let shift = index as u32 * width;
            let word = match held.concrete {
                Some(value) => Term::constant(value >> shift),
                None if shift == 0 => held.clone(),
                None => self.bind(format!(
                    "(bvlshr {} {})",
                    held.text,
                    smt::constant(u64::from(shift))
                ))?,
            };
            let word = self.low(&word, width)?;
            self.registers.insert(register, word);
        }
        Ok(())
    }

    /// Runs the model of the library function `name` in place of a call, then
    /// applies the effects of the call on registers and the stack.
    fn modelled_call(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        name: &str,
        convention: vlk_types::types::Convention,
        kind: CallKind,
        outputs: &[CallOutput],
    ) -> Evaluation<()> {
        self.model_call_kind = kind;
        let result = if let Some(call) = self.cxx.find(name) {
            match self.cxx(binary, call, convention) {
                Ok(value) => value,
                Err(Failure::Error(error)) => {
                    return Err(invalid(format!("{error}: {name}")).into());
                }
                Err(failure) => return Err(failure),
            }
        } else {
            self.libc(binary, name, convention)?
        };
        if self.stop.is_some() {
            return Ok(());
        }
        for &register in convention.clobbered() {
            if kind == CallKind::Tail && self.isa == Isa::AArch64 && register == 30 {
                continue;
            }
            let mut unknown = self.symbolic()?;
            unknown.defined = 0;
            self.registers.insert(register, unknown);
        }
        if let Some(place) = super::results::place(name, binary.image(), convention) {
            self.place_result(&place, &result)?;
        }
        let mut values = Vec::new();
        for output in outputs {
            values.push((output.dest, self.registers.get(&output.register).cloned()));
        }
        for (dest, value) in values {
            match value {
                Some(value) => {
                    let low = self.low(&value, u32::from(dest.width))?;
                    self.registers.insert(dest.index, low);
                }
                None => {
                    self.registers.remove(&dest.index);
                }
            }
        }
        if kind == CallKind::Tail {
            let step = self.return_from_call(binary, /* machine_return */ false)?;
            if let Some(Step::Stopped(reason)) = step {
                self.stop = Some(reason);
            }
        }
        Ok(())
    }
}

impl State {
    fn return_from_call(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        machine_return: bool,
    ) -> Evaluation<Option<Step>> {
        let Some(frame) = self.returns.pop() else {
            return Ok(Some(Step::Stopped(Stop::Return)));
        };
        if frame.pushed != 0 {
            let sp = vlk_arch::arch::stack_pointer(binary.image().isa);
            let stack_pointer = self.read_register(sp)?;
            let stack = self.resolve(stack_pointer)?;
            let target = self.eval(
                binary,
                &Expr::Load {
                    addr: Box::new(Expr::Const(stack)),
                    width: frame.pushed as u8,
                    signed: false,
                },
            )?;
            let return_address = self.resolve(target)?;
            if return_address != frame.return_address {
                return Err(invalid("unsupported changed return address").into());
            }
            let instruction = super::emulation::x86_instruction_at(binary.image(), self.address)
                .map_err(invalid)?;
            let cleanup = if machine_return
                && instruction.mnemonic() == iced_x86::Mnemonic::Ret
                && instruction.op_count() != 0
            {
                u64::from(instruction.immediate16())
            } else {
                0
            };
            let stack = stack
                .checked_add(frame.pushed)
                .and_then(|value| value.checked_add(cleanup))
                .ok_or_else(|| invalid("return stack overflows"))?;
            self.registers.insert(sp, Term::constant(stack));
        }
        if binary.image().isa == Isa::AArch64 {
            let bytes = binary
                .image()
                .read_vaddr(self.address, 4)
                .ok_or_else(|| invalid("missing return instruction"))?;
            let word = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            if machine_return && word & 0xffff_fc1f != 0xd65f_0000 {
                return Err(invalid("unsupported authenticated return").into());
            }
            let register = if machine_return {
                ((word >> 5) & 31) as u16
            } else {
                30
            };
            let return_register = self.read_register(register)?;
            let target = self.resolve(return_register)?;
            if target != frame.return_address {
                return Err(invalid("unsupported changed return address").into());
            }
        }
        let mut outputs = Vec::new();
        for output in &frame.outputs {
            outputs.push((output.dest, self.registers.get(&output.register).cloned()));
        }
        self.registers.retain(|index, _| {
            *index < vlk_ir::ir::TEMP_BASE || *index == vlk_analysis::lift::execution::DIRECTION
        });
        self.registers.extend(frame.temporaries);
        for (dest, value) in outputs {
            match value {
                Some(value) => {
                    let low = self.low(&value, u32::from(dest.width))?;
                    self.registers.insert(dest.index, low);
                }
                None => {
                    self.registers.remove(&dest.index);
                }
            }
        }
        self.cursor = frame.cursor;
        Ok(None)
    }

    fn initialize_argument(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        index: usize,
        term: Term,
        stack: u64,
    ) -> Result<()> {
        if let Some(&register) = self.convention.arguments().get(index) {
            self.registers.insert(register, term);
            return Ok(());
        }
        if !matches!(
            self.convention,
            vlk_types::types::Convention::SysV
                | vlk_types::types::Convention::Aapcs64
                | vlk_types::types::Convention::AppleArm64
                | vlk_types::types::Convention::Lp64
                | vlk_types::types::Convention::N64
                | vlk_types::types::Convention::Cdecl
                | vlk_types::types::Convention::Stdcall
                | vlk_types::types::Convention::Fastcall
                | vlk_types::types::Convention::Thiscall
                | vlk_types::types::Convention::Regparm
        ) {
            return Err(invalid("unsupported stack argument convention"));
        }
        let base = stack.checked_add_signed(
            self.convention
                .stack_arguments()
                .expect("supported convention"),
        );
        let address = super::emulation::stack_argument_address(
            base,
            (index - self.convention.arguments().len()) as u64,
            vlk_arch::arch::pointer_bytes(self.isa),
        );
        let Some(address) = address else {
            return Err(invalid("stack argument address overflows"));
        };
        self.store(
            binary.image(),
            address,
            &term,
            vlk_arch::arch::pointer_bytes(self.isa),
        )
    }
    /// Explores reachable branch contexts before classifying an infeasible side.
    pub fn branch_feasibility(
        mut self,
        binary: &dyn crate::emulation::Executable,
        options: &Options,
    ) -> Result<crate::symbolic::FeasibilityReport> {
        if !options.find.is_empty() || !options.avoid.is_empty() || options.returns.is_some() {
            return Err(invalid(
                "branch feasibility does not accept find, avoid, or returns",
            ));
        }
        let observations = Rc::new(RefCell::new(BranchObservations::default()));
        record_branches(&observations, &self.cursor.code.blocks);
        self.branch_observations = Some(Rc::clone(&observations));
        let mut pending = vec![self];
        let mut report = crate::symbolic::FeasibilityReport {
            branches: Vec::new(),
            complete: true,
            paths: 0,
            diagnostics: Vec::new(),
        };
        while let Some(mut state) = pending.pop() {
            if report.paths >= options.path_limit {
                report.complete = false;
                report.diagnostics.push("path budget".into());
                break;
            }
            report.paths += 1;
            let step = state.step(binary, &[]);
            for diagnostic in &state.model_diagnostics {
                if !report.diagnostics.contains(diagnostic) {
                    report.diagnostics.push(diagnostic.clone());
                }
            }
            match step {
                Ok(Step::Branch(states)) => pending.extend(states.into_iter().rev()),
                Ok(Step::Stopped(Stop::Return | Stop::Trap)) => {}
                result => {
                    report.complete = false;
                    report.diagnostics.push(match result {
                        Err(error) => error.to_string(),
                        Ok(Step::Stopped(stop)) => stop.to_string(),
                        _ => "unexpected address stop".into(),
                    });
                }
            }
        }
        report.diagnostics.sort();
        report.diagnostics.dedup();
        for (&address, sides) in observations.borrow().sides.iter() {
            for (index, &feasible) in sides.iter().enumerate() {
                if !feasible {
                    report.branches.push(crate::symbolic::BranchProof {
                        address: vlk_base::addr::format(address),
                        taken: index == 0,
                        status: if report.complete { "unsat" } else { "unknown" }.into(),
                        reason: if report.complete && !sides[0] && !sides[1] {
                            Some("branch instruction is unreachable under the assumptions".into())
                        } else if report.complete {
                            None
                        } else {
                            Some(report.diagnostics.join("; "))
                        },
                    });
                }
            }
        }
        Ok(report)
    }
}

fn defined_binary(op: vlk_ir::ir::BinOp, a: &Term, b: &Term) -> u64 {
    match op {
        vlk_ir::ir::BinOp::And => {
            (a.defined & b.defined) | a.concrete.map_or(0, |v| !v) | b.concrete.map_or(0, |v| !v)
        }
        vlk_ir::ir::BinOp::Or => {
            (a.defined & b.defined) | a.concrete.unwrap_or(0) | b.concrete.unwrap_or(0)
        }
        vlk_ir::ir::BinOp::Xor => a.defined & b.defined,
        vlk_ir::ir::BinOp::Shl if b.defined == u64::MAX && b.concrete.is_some() => {
            let count = b.concrete.unwrap_or(0) as u32 & 63;
            (a.defined << count) | !((u64::MAX) << count)
        }
        vlk_ir::ir::BinOp::Shr if b.defined == u64::MAX && b.concrete.is_some() => {
            let count = b.concrete.unwrap_or(0) as u32 & 63;
            (a.defined >> count) | !((u64::MAX) >> count)
        }
        _ => 0,
    }
}

fn record_branches(observations: &Rc<RefCell<BranchObservations>>, blocks: &[Block]) {
    for block in blocks {
        let mut address = block.start;
        for statement in &block.stmts {
            match &statement.kind {
                StmtKind::Assign {
                    dest,
                    value: Expr::Const(value),
                    ..
                } if dest.index == vlk_analysis::lift::execution::ADDRESS => address = *value,
                StmtKind::Brif { .. } | StmtKind::BrifFlags { .. } => {
                    observations.borrow_mut().sides.entry(address).or_default();
                }
                _ => {}
            }
        }
    }
}

#[cfg(test)]
mod tests;
