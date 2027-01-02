mod domain;
mod libc;
mod memory;
mod runtime;
mod syscalls;

use crate::eval::arguments::{self, Argument};
use rustc_hash::FxHashSet;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::Arc;
use std::time::Instant;
use vlk_arch::arch::RegisterIndex;

use super::solver::Assignment;
use crate::emulation::Memory;
use crate::eval::library::{self, Hook};
use crate::eval::machine::{Machine, Seeded};
use crate::symbolic::{Inputs, Options, Report, Solver, invalid};
use vlk_base::error::{Error, Result};
use vlk_base::target::Isa;
use vlk_ir::ir::semantics;
use vlk_ir::ir::{Block, Call, CallOutput, Cond, Expr, ReturnInstruction, Select, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::{Code, FLAGS, Program};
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
    code: Arc<Code>,
    block: usize,
    statement: usize,
}

impl Cursor {
    fn new(code: Arc<Code>) -> Self {
        Self {
            code,
            block: 0,
            statement: 0,
        }
    }
}

/// The code lifted so far, by address and whether its flags are read after it, which the states of one search share.
type Lifted = Rc<RefCell<BTreeMap<(u64, bool), Arc<Code>>>>;

#[derive(Clone)]
struct ReturnFrame {
    cursor: Cursor,
    temporaries: BTreeMap<RegisterIndex, Term>,
    outputs: Vec<CallOutput>,
    pushed: u64,
    return_address: u64,
    /// The thread that waits where the function is the start of another.
    waiting: Option<u64>,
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
    registers: BTreeMap<RegisterIndex, Term>,
    memory: Rc<BTreeMap<u64, Term>>,
    #[expect(
        clippy::rc_buffer,
        reason = "a path adds to its own; only a fork shares them"
    )]
    constraints: Rc<Vec<String>>,
    /// One that meets the constraints, where the search knows it.
    assignment: Option<Rc<Assignment>>,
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
    files: crate::eval::stdio::Files<Term>,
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
    process: crate::eval::library::process::Process<Term>,
    random: runtime::Random,
    cxx: Rc<crate::eval::cxx::Library>,
    argv: Vec<Vec<Term>>,
    arguments: BTreeMap<usize, Term>,
    input_memory: BTreeMap<u64, Term>,
    input_registers: BTreeMap<RegisterIndex, Term>,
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
    Abort,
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
            Self::Abort => "abort",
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
        let code = lift(&lifted, binary.program(), address, false)?;
        let tls_base = match &options.tls_base {
            Some(word) => Some(word.value()?),
            None => None,
        };
        let layout = Memory::layout(image, tls_base).map_err(invalid)?;
        let solver = Solver::new()?;
        let solver = Rc::new(RefCell::new(solver));
        let files = crate::eval::stdio::Files::new(BTreeMap::new()).map_err(invalid)?;
        let mut state = Self {
            solver,
            source_digest: image.input_digest.get(),
            isa: image.isa,
            convention: vlk_analysis::lift::convention_of(binary.program(), address),
            registers: BTreeMap::new(),
            memory: Rc::default(),
            constraints: Rc::default(),
            assignment: None,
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
            process: crate::eval::library::process::Process::new(Term::constant(0)),
            random: runtime::Random::of(image.format),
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
        let physical = crate::eval::emulation::runner::physical_registers(image.isa);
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
        physical: &[RegisterIndex],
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
        let stack = crate::eval::entry_stack(image.isa);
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
        physical: &[RegisterIndex],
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
        self.files = crate::eval::stdio::Files::new(self.input_files.clone()).map_err(invalid)?;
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

    /// The value of `expression`, whose operands have the terms given.
    fn translate(&self, expression: &Expr, operands: &[(&Expr, &str)]) -> Result<smt::Value> {
        let (mut value, encodings) = smt::resolved_value(expression, operands);
        let mut names: Vec<(String, String)> = Vec::new();
        let named = |text: String, names: &[(String, String)]| {
            (names.iter()).fold(text, |text, (from, to)| text.replace(from, to))
        };
        for encoding in encodings {
            let number = named(encoding.number, &names);
            let name = self.solver.borrow_mut().encode(&number, encoding.format)?;
            names.push((encoding.name, name));
        }
        value.term = named(value.term, &names);
        value.defined = named(value.defined, &names);
        Ok(value)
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
    pub fn read_register(&self, index: RegisterIndex) -> Result<Term> {
        self.registers.get(&index).cloned().ok_or_else(|| {
            invalid(format!(
                "undefined register {index} at 0x{:x}",
                self.address
            ))
        })
    }

    /// Writes a full register value. Partial writes are represented by the lifted IR.
    pub fn write_register(&mut self, index: RegisterIndex, term: Term) -> Result<()> {
        self.check_term(&term)?;
        if !crate::eval::emulation::runner::physical_registers(self.isa).contains(&index) {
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
        if binary.image().input_digest.get() != self.source_digest || binary.image().isa != self.isa
        {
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
        let bytes = self.stored_bytes(binary, address, size)?;
        for byte in &bytes {
            self.require_defined(byte, 8)?;
        }
        Ok(bytes)
    }

    /// The bytes at `address`, among them those that hold what a register
    /// without a value held.
    fn stored_bytes(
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
        match memory.take_fault() {
            Some(fault) => Err(invalid(fault.message)),
            None => Ok(bytes),
        }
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
        self.assignment = None;
        Rc::make_mut(&mut self.constraints).push(smt::condition(cond, &lhs.text, &rhs.text, bits));
        Ok(())
    }

    /// Ends the work of this state and its forks with [`Error::TimedOut`] once `deadline` has
    /// passed. A query given up on leaves them no solver.
    pub fn limit(&self, deadline: Option<Instant>) {
        self.solver.borrow_mut().limit(deadline);
    }

    /// Checks the complete path constraints without changing them.
    pub fn satisfiable(&self) -> Result<bool> {
        self.possible("true")
    }

    /// Whether the path constraints admit `condition`.
    pub(super) fn possible(&self, condition: &str) -> Result<bool> {
        let constraints = self.restricting(condition);
        let asserted = constraints.iter().map(|constraint| constraint.as_str());
        let mut solver = self.solver.borrow_mut();
        let model = solver.query(asserted.chain([condition]), None)?;
        Ok(model.is_some())
    }

    /// The path constraints that restrict the values of `text`.
    fn restricting(&self, text: &str) -> Vec<&String> {
        match self.assignment {
            Some(_) => self.solver.borrow().relevant(&self.constraints, text),
            None => self.constraints.iter().collect(),
        }
    }

    /// An assignment for each side of a branch that the path constraints admit, the one
    /// where `test` holds first.
    fn sides(&self, test: &str) -> Result<[Option<Rc<Assignment>>; 2]> {
        let find = |condition: &str, held: Option<&Assignment>| {
            let mut solver = self.solver.borrow_mut();
            let found = solver.assignment(&self.constraints, condition, held)?;
            Ok::<_, Error>(found.map(Rc::new))
        };
        let held = match &self.assignment {
            Some(held) => Rc::clone(held),
            None => match find("true", None)? {
                Some(held) => held,
                None => return Ok([None, None]),
            },
        };
        let otherwise = format!("(not {test})");
        let holds = self.solver.borrow_mut().holds(test, &held)?;
        Ok(if holds {
            let other = find(&otherwise, Some(&held))?;
            [Some(held), other]
        } else {
            let other = find(test, Some(&held))?;
            [other, Some(held)]
        })
    }

    /// Enumerates up to `count` unsigned values, in increasing order.
    pub fn evaluate(&self, term: &Term, count: usize) -> Result<Vec<u64>> {
        self.check_term(term)?;
        if count > 256 {
            return Err(invalid("value count exceeds 256"));
        }
        self.enumerate(term, count, "true")
    }

    /// Values of `term` in increasing order, and whether there are more than `count`.
    fn values(&self, term: &Term, count: usize) -> Result<(Vec<u64>, bool)> {
        let mut constraints: Vec<String> =
            self.restricting(&term.text).into_iter().cloned().collect();
        let mut values = Vec::new();
        loop {
            let mut solver = self.solver.borrow_mut();
            let asserted = constraints.iter().map(String::as_str);
            let Some(value) = solver.query(asserted, Some(&term.text))? else {
                values.sort_unstable();
                return Ok((values, false));
            };
            if values.len() == count {
                values.sort_unstable();
                return Ok((values, true));
            }
            values.push(value);
            constraints.push(format!("(not (= {} {}))", term.text, smt::constant(value)));
        }
    }

    /// The lowest values of `term`, at most `count`, that `condition` admits too.
    fn enumerate(&self, term: &Term, count: usize, condition: &str) -> Result<Vec<u64>> {
        self.require_defined(term, 64)?;
        let about = format!("(and {condition} (= {name} {name}))", name = term.text);
        let mut constraints: Vec<String> = self.restricting(&about).into_iter().cloned().collect();
        constraints.push(condition.to_owned());
        let mut values = Vec::new();
        let mut from = 0;
        while values.len() < count {
            let found = self.next_value(term, &constraints, from, values.is_empty())?;
            let Some(value) = found else {
                break;
            };
            values.push(value);
            let Some(next) = value.checked_add(1) else {
                break;
            };
            from = next;
        }
        Ok(values)
    }

    /// The lowest value of `term` from `low` on. Unless it may be `far`, those near `low`
    /// are asked for first, as the values of an address lie close together.
    fn next_value(
        &self,
        term: &Term,
        constraints: &[String],
        mut low: u64,
        mut far: bool,
    ) -> Result<Option<u64>> {
        let mut solver = self.solver.borrow_mut();
        let mut lowest = None;
        let mut high = u64::MAX;
        let mut span = 1;
        loop {
            let bound = match lowest {
                Some(_) => high.min(low.saturating_add(span - 1)),
                None => high,
            };
            let within = format!(
                "(and (bvuge {name} {}) (bvule {name} {}))",
                smt::constant(low),
                smt::constant(bound),
                name = term.text,
            );
            let asserted = constraints.iter().map(String::as_str);
            let found = solver.query(asserted.chain([within.as_str()]), Some(&term.text))?;
            match found {
                Some(value) if value == low => return Ok(Some(value)),
                Some(value) => {
                    far |= lowest.is_some();
                    if far {
                        span = (value - low).div_ceil(2);
                    }
                    lowest = Some(value);
                    high = value - 1;
                }
                None if bound == high => return Ok(lowest),
                None => {
                    low = bound + 1;
                    span = if far {
                        (high - low) / 2 + 1
                    } else {
                        span.saturating_mul(2)
                    };
                }
            }
        }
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
        let constraints: Vec<&String> = match self.assignment {
            Some(_) => self.solver.borrow().relevant(constraints, &term.text),
            None => constraints.iter().collect(),
        };
        let asserted = constraints.iter().map(|constraint| constraint.as_str());
        let mut solver = self.solver.borrow_mut();
        let Some(model) = solver.query(asserted, Some(&term.text))? else {
            return Ok(None);
        };
        if let Some(value) = term.concrete {
            return Ok(Some(value));
        }
        let (low, high) = if maximum {
            (model, semantics::mask(term.bits))
        } else {
            (0, model)
        };
        drop(solver);
        Ok(Some(self.nearest(
            term,
            &constraints,
            (low, high),
            maximum,
        )?))
    }

    /// The lowest or the highest value of `term`, which lies from `low` to `high`.
    fn nearest(
        &self,
        term: &Term,
        constraints: &[&String],
        (mut low, mut high): (u64, u64),
        maximum: bool,
    ) -> Result<u64> {
        let mut solver = self.solver.borrow_mut();
        while low < high {
            let middle = low + (high - low) / 2;
            let trial = format!(
                "({} {} {})",
                if maximum { "bvugt" } else { "bvule" },
                term.text,
                smt::constant(middle)
            );
            let asserted = constraints.iter().map(|constraint| constraint.as_str());
            let sat = solver.query(asserted.chain([trial.as_str()]), None)?;
            let sat = sat.is_some();
            if sat == maximum {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        Ok(low)
    }

    /// The lowest and the highest value of `term` where they lie less than `span` apart.
    /// It has the two values given.
    fn range(&self, term: &Term, (low, high): (u64, u64), span: u64) -> Result<Option<(u64, u64)>> {
        let least = high.saturating_sub(span - 1);
        let most = low.saturating_add(span - 1);
        let beyond = format!(
            "(or (bvult {name} {}) (bvugt {name} {}))",
            smt::constant(least),
            smt::constant(most),
            name = term.text,
        );
        if high - low >= span || self.possible(&beyond)? {
            return Ok(None);
        }
        let constraints = self.restricting(&term.text);
        let lowest = self.nearest(term, &constraints, (least, low), /* maximum */ false)?;
        let highest = self.nearest(term, &constraints, (high, most), /* maximum */ true)?;
        Ok((highest - lowest < span).then_some((lowest, highest)))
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
        match self.resolve_any(term) {
            Err(Failure::Address(term, _, true)) => {
                let values = self.enumerate(&term, self.options.address_limit, "true")?;
                Err(Failure::Address(term, values, true))
            }
            resolved => resolved,
        }
    }

    /// As `resolve` for an access to memory: of too many addresses those that are mapped
    /// come first.
    fn resolve_mapped(&self, image: &Image, term: Term, write: bool) -> Evaluation<u64> {
        match self.resolve_any(term) {
            Err(Failure::Address(term, found, true)) => {
                let places = self.mapped_memory(image).places(write);
                let within = places.into_iter().map(|(start, end)| {
                    let (start, last) = (smt::constant(start), smt::constant(end - 1));
                    format!(
                        "(and (bvuge {name} {start}) (bvule {name} {last}))",
                        name = term.text
                    )
                });
                let mapped = format!("(or false {})", within.collect::<Vec<_>>().join(" "));
                let values = self.enumerate(&term, self.options.address_limit, &mapped)?;
                let values = if values.is_empty() { found } else { values };
                Err(Failure::Address(term, values, true))
            }
            resolved => resolved,
        }
    }

    /// The only value of a term, otherwise some of them, all where the last answer is false.
    fn resolve_any(&self, term: Term) -> Evaluation<u64> {
        self.require_defined(&term, 64)?;
        if let Some(value) = term.concrete {
            return Ok(value);
        }
        match self.values(&term, self.options.address_limit)? {
            (values, false) if values.len() == 1 => Ok(values[0]),
            (values, limited) => Err(Failure::Address(term, values, limited)),
        }
    }

    /// Where a jump or a call goes. Of several targets one that the search looks for is
    /// the first, also where there are too many to follow all.
    fn target(&self, term: Term, until: &[u64]) -> Evaluation<u64> {
        let (term, mut values, limited) = match self.resolve(term) {
            Err(Failure::Address(term, values, limited)) => (term, values, limited),
            resolved => return resolved,
        };
        for &wanted in until.iter().rev() {
            let found = values.iter().position(|value| *value == wanted);
            let here = format!("(= {} {})", term.text, smt::constant(wanted));
            if found.is_some() || limited && self.possible(&here)? {
                found.map(|at| values.remove(at));
                values.insert(0, wanted);
            }
        }
        Err(Failure::Address(term, values, limited))
    }

    fn store(&mut self, image: &Image, address: u64, term: &Term, width: u8) -> Result<()> {
        if width == 0 || width > 8 {
            return Err(invalid("invalid memory width"));
        }
        let memory = self.mapped_memory(image);
        if !memory.check(address, u64::from(width), /* write */ true) {
            return Err(memory_failure(&memory));
        }
        for byte in 0..width {
            let value = self.byte_of(term, byte)?;
            Rc::make_mut(&mut self.memory).insert(address + u64::from(byte), value);
        }
        Ok(())
    }

    fn byte_of(&self, term: &Term, byte: u8) -> Result<Term> {
        let mut value = match term.concrete {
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
        value.defined = term.defined >> (u32::from(byte) * 8) | !255;
        value.bits = 8;
        Ok(value)
    }

    fn load_at(
        &self,
        binary: &dyn crate::emulation::Executable,
        address: u64,
        (width, signed): (u8, bool),
    ) -> Result<Term> {
        let bytes = self.stored_bytes(binary, address, usize::from(width))?;
        let bits = u32::from(width) * 8;
        let mut text = smt::constant(0);
        let mut concrete = Some(0u64);
        let mut defined = 0;
        for (index, byte) in bytes.iter().enumerate() {
            text = format!(
                "(bvor {text} (bvshl {} {}))",
                byte.text,
                smt::constant(index as u64 * 8)
            );
            concrete = concrete
                .zip(byte.concrete)
                .map(|(sum, byte)| sum | (byte << (index * 8)));
            defined |= (byte.defined & 255) << (index * 8);
        }
        if signed {
            text = smt::signed(&text, bits);
            concrete = concrete.map(|value| semantics::sign_extend(value, bits) as u64);
            defined = semantics::sign_extend(defined, bits) as u64;
        } else {
            defined |= !semantics::mask(bits);
        }
        let mut value = match concrete {
            Some(value) => Term::constant(value),
            None => self.bind(text)?,
        };
        value.defined = defined;
        Ok(value)
    }

    fn eval(
        &self,
        binary: &dyn crate::emulation::Executable,
        expression: &Expr,
    ) -> Evaluation<Term> {
        match expression {
            Expr::Const(value, _) => return Ok(Term::constant(*value)),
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
                let address = match self.resolve_any(address_term) {
                    Ok(address) => address,
                    Err(Failure::Address(term, values, limited)) => {
                        let kind = (*width, *signed);
                        if let Some(value) =
                            self.load_any(binary, &term, (&values, limited), kind)?
                        {
                            return Ok(value);
                        }
                        self.resolve_mapped(binary.image(), term, /* write */ false)?
                    }
                    Err(error) => return Err(error),
                };
                return Ok(self.load_at(binary, address, (*width, *signed))?);
            }
            Expr::Select(select) => {
                let Select {
                    cond,
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                let a = self.eval(binary, lhs)?;
                let b = self.eval(binary, rhs)?;
                let bits = u32::from(*width);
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
            let isa = binary.image().isa;
            let machine = Machine::new(Seeded::new(0, isa), isa, /* big_endian */ false);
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
            && (op.arity() != Some(args.len()) || !smt::supports(*op))
        {
            return Err(invalid(format!("unsupported symbolic operation: {op:?}")).into());
        }
        let terms: Vec<(&Expr, &str)> = operands
            .iter()
            .map(|(expr, value)| (*expr, value.text.as_str()))
            .collect();
        let translated = self.translate(expression, &terms)?;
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
            Arc::new(Code::new(vec![Block {
                start: target,
                stmts: vec![Stmt {
                    at: None,
                    kind: StmtKind::Call(Box::new(Call {
                        target: Some(target),
                        ..Call::new(
                            CallKind::Tail,
                            vlk_analysis::lift::convention_of(binary.program(), target),
                        )
                    })),
                }],
            }]))
        } else {
            lift(&self.lifted, binary.program(), target, self.returns_flags())?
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
            self.solver.borrow().check_deadline()?;
            let code = Arc::clone(&self.cursor.code);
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
                value: Expr::Const(address, _),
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
                    self.solver.borrow().check_deadline()?;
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
                        state.assignment = None;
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
                let value = self.eval(binary, value)?;
                match self.resolve_mapped(binary.image(), address_term, /* write */ true) {
                    Ok(address) => self.store(binary.image(), address, &value, *width)?,
                    Err(Failure::Address(term, values, false))
                        if self.store_any(binary, &term, &values, (&value, *width))? => {}
                    Err(failure) => return Err(failure),
                }
            }
            StmtKind::Brif {
                cond,
                width,
                lhs,
                rhs,
                target,
                ..
            } => {
                let a = self.eval(binary, lhs)?;
                let b = self.eval(binary, rhs)?;
                let bits = u32::from(*width);
                self.require_defined(&a, bits)?;
                self.require_defined(&b, bits)?;
                let test = smt::condition(*cond, &a.text, &b.text, bits);
                let mut sides = [None, None];
                let feasible = match (a.concrete, b.concrete) {
                    (Some(a), Some(b)) => {
                        let holds = semantics::holds(*cond, a, b, bits);
                        [holds, !holds]
                    }
                    _ => {
                        sides = self.sides(&test)?;
                        [sides[0].is_some(), sides[1].is_some()]
                    }
                };
                if let Some(observations) = &self.branch_observations {
                    let mut observations = observations.borrow_mut();
                    let seen = observations.sides.entry(self.address).or_default();
                    seen[0] |= feasible[0];
                    seen[1] |= feasible[1];
                }
                match feasible {
                    [true, false] => self.enter(binary, *target),
                    [false, true] => {}
                    [false, false] => return Ok(Some(Step::Branch(Vec::new()))),
                    [true, true] => {
                        let [holds, fails] = sides;
                        let otherwise = format!("(not {test})");
                        let mut taken = self.clone();
                        taken.assignment = holds;
                        Rc::make_mut(&mut taken.constraints).push(test);
                        taken.enter(binary, *target);
                        let mut fallthrough = self.clone();
                        fallthrough.assignment = fails;
                        Rc::make_mut(&mut fallthrough.constraints).push(otherwise);
                        return Ok(Some(Step::Branch(vec![taken, fallthrough])));
                    }
                }
            }
            StmtKind::Switch {
                width,
                index,
                cases,
                default,
                ..
            } => {
                let index = self.eval(binary, &index.clone().low(*width))?;
                let mut possible = Vec::new();
                if let Some(value) = index.concrete {
                    let target = vlk_ir::ir::semantics::case_taken(value, *width, cases, *default);
                    possible.push((String::new(), target));
                } else {
                    let mut others = Vec::new();
                    for &(value, target) in cases {
                        let test = format!(
                            "(= {} {})",
                            index.text,
                            smt::constant(vlk_ir::ir::semantics::case(value, *width))
                        );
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
                    state.assignment = None;
                    Rc::make_mut(&mut state.constraints).push(test);
                    state.follow(binary, target);
                    states.push(state);
                }
                return Ok(Some(Step::Branch(states)));
            }
            StmtKind::Br { target, .. } => self.jump(binary, *target)?,
            StmtKind::BrIndirect { target, .. } => {
                let evaluated = self.eval(binary, target)?;
                let target = self.target(evaluated, until)?;
                self.jump(binary, target)?;
            }
            StmtKind::Call(call) => {
                let Call {
                    kind,
                    target,
                    through,
                    convention,
                    outputs,
                    next,
                    ..
                } = &**call;
                if *kind == CallKind::Syscall {
                    return match self.syscall(binary, *convention, outputs)? {
                        true => Ok(Some(Step::Stopped(Stop::Exit))),
                        false => Ok(None),
                    };
                }
                let target = match target {
                    Some(target) => *target,
                    None => match through {
                        Some(expression @ Expr::Load { addr, .. }) if matches!(addr.as_ref(), Expr::Const(slot, _) if binary.image().imports.contains_key(slot)) =>
                        {
                            let Expr::Const(slot, _) = addr.as_ref() else {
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
                            self.target(evaluated, until)?
                        }
                        None => return Err(invalid("unsupported call target").into()),
                    },
                };
                self.call(binary, target, *convention, (*kind, *next), outputs, until)?;
            }
            StmtKind::Ret { value, instruction } => {
                let value = self.eval(binary, value)?;
                self.registers.insert(vlk_arch::arch::RETURN, value);
                return self.return_from_call(binary, instruction.as_deref());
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
            StmtKind::Machine {
                instruction,
                inputs,
                outputs,
            } => {
                if !self.access(binary, instruction, inputs, outputs)? {
                    return Err(
                        invalid(format!("unsupported symbolic statement: {statement:?}")).into(),
                    );
                }
            }
            StmtKind::Trap(_) => return Ok(Some(Step::Stopped(Stop::Trap))),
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

    fn inputs(&self) -> Result<Inputs> {
        let mut state = self.clone();
        let mut result = Inputs::default();
        let mut scanned_values = Vec::new();
        for scanned in &self.scanned_integers {
            let constraints = state.constraints.iter().map(String::as_str);
            let Some(value) =
                (state.solver.borrow_mut()).query(constraints, Some(&scanned.value.text))?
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
            if state.assignment.is_none() {
                let mut solver = state.solver.borrow_mut();
                let found = solver.assignment(&state.constraints, "true", None)?;
                drop(solver);
                let Some(found) = found else {
                    continue;
                };
                state.assignment = Some(Rc::new(found));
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
    let fault = memory.take_fault();
    invalid(fault.map_or_else(|| "invalid memory access".to_owned(), |fault| fault.message))
}

fn lift(
    lifted: &Lifted,
    program: &Program,
    address: u64,
    returns_flags: bool,
) -> Result<Arc<Code>> {
    if let Some(code) = lifted.borrow().get(&(address, returns_flags)) {
        return Ok(Arc::clone(code));
    }
    let ends = FxHashSet::default();
    let size = crate::eval::emulation::runner::code_range(program.image(), address, &ends)
        .map_err(invalid)?;
    let code = vlk_analysis::lift::code_for_execution(program, address, size, &ends, returns_flags)
        .map_err(|error| invalid(format!("cannot lift 0x{address:x}: {error}")))?;
    lifted
        .borrow_mut()
        .insert((address, returns_flags), Arc::clone(&code));
    Ok(code)
}

impl State {
    /// Whether the caller reads the flags that the function leaves.
    fn returns_flags(&self) -> bool {
        let caller = self.returns.last();
        caller.is_some_and(|frame| frame.cursor.code.reads_returned_flags)
    }

    fn call(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        target: u64,
        convention: vlk_types::types::Convention,
        (kind, next): (CallKind, Option<u64>),
        outputs: &[CallOutput],
        until: &[u64],
    ) -> Evaluation<()> {
        if kind == CallKind::Syscall {
            return Err(invalid("unsupported symbolic system call").into());
        }
        if kind != CallKind::Tail && self.cursor.code.reads_returned_flags {
            for register in &FLAGS {
                self.registers.remove(register);
            }
        }
        let image = binary.image();
        let library = Rc::clone(&self.cxx);
        let name = image
            .imports
            .get(&target)
            .map(String::as_str)
            .or_else(|| library.method(target))
            .or_else(|| library.local_name(image, target))
            .or_else(|| library.stub(image, target));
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
                && crate::eval::library::find(image.format, &first.name).is_some())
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
            if let Some(Hook::ThreadCreate) = library::find(image.format, name) {
                return self.run_thread(binary, convention, (kind, next), outputs);
            }
            return self.modelled_call(binary, name, convention, kind, outputs);
        }
        let returns_flags = match kind {
            CallKind::Tail => self.returns_flags(),
            _ => self.cursor.code.reads_returned_flags,
        };
        let code = lift(&self.lifted, binary.program(), target, returns_flags)?;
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
        let return_address = next.ok_or_else(|| invalid("call without a return address"))?;
        if pushed != 0 {
            self.store(image, stack, &Term::constant(return_address), pushed as u8)?;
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
            return_address,
            waiting: None,
        });
        self.cursor = Cursor::new(code);
        self.registers.insert(sp, Term::constant(stack));
        Ok(())
    }

    /// Runs the start of a new thread in place of the call that creates it.
    fn run_thread(
        &mut self,
        binary: &dyn crate::emulation::Executable,
        convention: vlk_types::types::Convention,
        (kind, next): (CallKind, Option<u64>),
        outputs: &[CallOutput],
    ) -> Evaluation<()> {
        self.model_call_kind = kind;
        let (waiting, start, argument) = self.create_thread(binary, convention)?;
        let depth = self.returns.len();
        self.call(binary, start, convention, (kind, next), outputs, &[])?;
        let Some(frame) = self.returns.get_mut(depth) else {
            return Err(
                invalid("a thread that starts in a library function is unsupported").into(),
            );
        };
        frame.waiting = Some(waiting);
        let stack = self.read_register(vlk_arch::arch::stack_pointer(self.isa))?;
        let stack = self.resolve(stack)?;
        Ok(self.initialize_argument(binary, 0, argument, stack)?)
    }

    fn place_result(&mut self, place: &crate::eval::results::Place, result: &Term) -> Result<()> {
        let mut held = self.low(result, place.bits)?;
        if let Some(value) = held.concrete {
            held = Term::constant(place.held(value));
        } else if let Some(extension) = place.extension.filter(|extension| extension.signed) {
            let extended = smt::signed(&held.text, u32::from(extension.bits));
            held = self.bind(smt::low(&extended, u32::from(extension.width)))?;
        }
        let width = u32::from(vlk_arch::arch::pointer_bits(self.isa));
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
        for register in convention.clobbered() {
            if kind == CallKind::Tail && self.isa == Isa::AArch64 && register == 30 {
                continue;
            }
            let mut unknown = self.symbolic()?;
            unknown.defined = 0;
            self.registers.insert(register, unknown);
        }
        if let Some(place) = crate::eval::results::place(name, binary.image(), convention) {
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
            let step = self.return_from_call(binary, None)?;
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
        instruction: Option<&ReturnInstruction>,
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
                    addr: Box::new(Expr::number(stack)),
                    width: frame.pushed as u8,
                    signed: false,
                },
            )?;
            let return_address = self.resolve(target)?;
            if return_address != frame.return_address {
                return Err(invalid("unsupported changed return address").into());
            }
            let stack = stack
                .checked_add(frame.pushed)
                .and_then(|value| {
                    value.checked_add(instruction.map_or(0, |by| u64::from(by.released)))
                })
                .ok_or_else(|| invalid("return stack overflows"))?;
            self.registers.insert(sp, Term::constant(stack));
        }
        if binary.image().isa == Isa::AArch64 {
            let place = match instruction {
                Some(instruction) => instruction
                    .target
                    .clone()
                    .ok_or_else(|| invalid("unsupported authenticated return"))?,
                None => Expr::reg(vlk_arch::arch::aarch64::LR, 64),
            };
            let target = self.eval(binary, &place)?;
            let target = self.resolve(target)?;
            if target != frame.return_address {
                return Err(invalid("unsupported changed return address").into());
            }
        }
        if let Some(waiting) = frame.waiting {
            let returned = self.read_register(vlk_arch::arch::RETURN)?;
            self.process.end_thread(waiting, returned);
            let created = Term::constant(0);
            self.registers.insert(vlk_arch::arch::RETURN, created);
        }
        let mut outputs = Vec::new();
        for output in &frame.outputs {
            outputs.push((output.dest, self.registers.get(&output.register).cloned()));
        }
        let flags = match frame.cursor.code.reads_returned_flags {
            true => FLAGS.map(|register| Some((register, self.registers.get(&register)?.clone()))),
            false => [None, None],
        };
        self.registers.retain(|index, _| {
            *index < vlk_ir::ir::TEMP_BASE || *index == vlk_analysis::lift::execution::DIRECTION
        });
        self.registers.extend(frame.temporaries);
        self.registers.extend(flags.into_iter().flatten());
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
        match arguments::on_entry(self.isa, self.convention, index, stack).map_err(invalid)? {
            Argument::Register(register) => {
                self.registers.insert(register, term);
                Ok(())
            }
            Argument::Stack(address) => {
                let width = vlk_arch::arch::pointer_bytes(self.isa);
                self.store(binary.image(), address, &term, width)
            }
        }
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
                Err(Error::TimedOut) => return Err(Error::TimedOut),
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
    // A block without the address of an instruction goes on with the last one.
    let mut address = 0;
    for block in blocks {
        for statement in &block.stmts {
            match &statement.kind {
                StmtKind::Assign {
                    dest,
                    value: Expr::Const(value, _),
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
