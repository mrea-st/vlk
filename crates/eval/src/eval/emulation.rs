mod domain;
pub(crate) mod hooks;
mod imports;
pub(crate) mod io;
mod reads;
mod strings;
pub use strings::DecodedString;
pub use strings::recover_strings;
mod values;
mod windows;

use crate::eval::arguments::{self, Argument};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::time::{Duration, Instant};

use crate::emulation::{HEAP_SIZE, Memory, Options, Report, invalid};
use vlk_analysis::ssa::ranges::Fact;
use vlk_base::error::Result;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, CallOutput, Expr, RegRef, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::Program;
use vlk_prototypes::prototypes::syscalls;
use vlk_types::types::{CallKind, Convention};

use super::Machine;
use super::code::Code;

/// The most code lifted at once. The step limit does not count lifting, so
/// this bounds what one step can cost.
const MAX_CODE_SIZE: u64 = 1 << 16;

/// Standard input, and what the program wrote to the standard streams.
struct Console {
    input: Vec<u8>,
    position: usize,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

struct Heap {
    base: u64,
    next: u64,
    /// The sizes of the live blocks.
    allocations: BTreeMap<u64, u64>,
}

struct Network {
    /// What the other side sends, and how much of it the program received.
    peer: Vec<u8>,
    position: usize,
    sockets: FxHashMap<u64, SocketState>,
}

#[derive(Default)]
struct Lifted {
    code: FxHashMap<u64, Rc<Code>>,
    /// Code the program wrote, with the bytes it was lifted from.
    written: FxHashMap<u64, (Vec<u8>, Rc<Code>)>,
}

struct Runner<'a> {
    files: super::stdio::Files<u8>,
    streams: [u64; 3],
    console: Console,
    heap: Heap,
    network: Network,
    lifted: Lifted,
    machine: Machine<'a>,
    facts: FxHashMap<u16, Fact>,
    program: &'a Program,
    options: &'a Options,
    deadline: Option<Instant>,
    steps: usize,
    instructions: u64,
    clock_offset: u64,
    address: u64,
    ends: FxHashSet<u64>,
    trace: Vec<String>,
    process: super::library::process::Process<u64>,
    anti_analysis: Vec<String>,
    random: super::random::Random,
    cxx: Rc<super::cxx::Library>,
    return_cleanup: u64,
    errno_address: u64,
    resource_limits: FxHashMap<u32, (u64, u64)>,
    locale: Option<u64>,
    recovery: Option<strings::Recovery>,
    windows: Option<windows::Process>,
    api_calls: Vec<crate::emulation::ApiCall>,
    unpacking: Option<UnpackEnd>,
    executed_addresses: BTreeSet<u64>,
}

/// What ends a run that recovers a packed program.
#[derive(Clone, Copy, PartialEq, Eq)]
enum UnpackEnd {
    Address(u64),
    WrittenCode,
}

#[derive(Debug)]
enum Stop {
    Return,
    Exit,
    End,
    Trap,
    StackCheckFail,
    Steps,
    Time,
    UnpackAddress,
    WrittenCode,
    Error(String),
    Exception(windows::seh::Exception),
    Resume(u64),
    ThreadExit(u32),
}

#[derive(Clone, Copy)]
struct SocketState {
    listening: bool,
    connected: bool,
    bound: bool,
}

pub(crate) fn physical_registers(isa: Isa) -> Vec<u16> {
    match isa {
        Isa::X86_64 => (0..82).collect(),
        Isa::I386 => (0..8).chain(16..82).collect(),
        Isa::AArch64 => (0..97).collect(),
        Isa::Arm32 => (0..16).chain(64..96).collect(),
        Isa::RiscV32 | Isa::RiscV64 => (0..31).chain(32..64).collect(),
        Isa::Mips32 | Isa::Mips64 => (0..34).collect(),
        Isa::PowerPc | Isa::PowerPc64 => (0..100).collect(),
        Isa::Wasm32 => (0..=vlk_arch::arch::wasm::SP).collect(),
        Isa::Unsupported => Vec::new(),
    }
}

/// Runs from `start`. A `deadline` that passes is an error, so a caller's
/// time never shows up as a report; only a time limit the options ask for
/// does, as the reason "time limit".
pub(crate) fn run(
    program: &Program,
    start: u64,
    options: &Options,
    deadline: Option<Instant>,
) -> Result<Report> {
    let limit = time_limit(options.time_limit_ms, deadline)?;
    let report = run_with_recovery(program, start, options, limit, None, None);
    vlk_base::deadline::passed(deadline)?;
    report.map(|(report, _)| report)
}

pub fn run_bounded(
    program: &Program,
    start: u64,
    options: &Options,
    deadline: Option<Instant>,
) -> Result<Report> {
    run_with_recovery(program, start, options, deadline, None, None).map(|(report, _)| report)
}

pub(crate) fn run_for_unpack(
    program: &Program,
    start: u64,
    options: &Options,
    unpack: &crate::unpack::Options,
) -> Result<Report> {
    let limit = time_limit(unpack.time_limit_ms, None)?;
    run_with_recovery(program, start, options, limit, None, Some(unpack)).map(|(report, _)| report)
}

/// The earlier of `deadline` and the end of a requested time limit.
fn time_limit(milliseconds: Option<u64>, deadline: Option<Instant>) -> Result<Option<Instant>> {
    let Some(milliseconds) = milliseconds else {
        return Ok(deadline);
    };
    let Some(limit) = Instant::now().checked_add(Duration::from_millis(milliseconds)) else {
        return Err(invalid("timeLimitMs overflows the clock"));
    };
    Ok(Some(deadline.map_or(limit, |end| end.min(limit))))
}

fn run_with_recovery(
    program: &Program,
    start: u64,
    options: &Options,
    deadline: Option<Instant>,
    recovery: Option<strings::Recovery>,
    unpack: Option<&crate::unpack::Options>,
) -> Result<(Report, Option<strings::Recovery>)> {
    let image = program.image();
    if image.isa == Isa::Unsupported {
        return Err(invalid("execution requires a supported architecture"));
    }
    let big_endian = image.byte_order() == Some(object::Endianness::Big);
    if big_endian && unpack.is_some() {
        return Err(invalid("unpacking requires a little-endian program"));
    }
    let tls_base = match &options.tls_base {
        Some(word) => Some(word.value()?),
        None => None,
    };
    let strict_memory = match unpack {
        Some(unpack) => Memory::for_unpack(image, tls_base, unpack.memory_limit),
        None => Memory::with_tls(image, tls_base),
    };
    let strict = match strict_memory {
        Ok(memory) => memory,
        Err(error) => return Err(invalid(error)),
    };
    let heap_base = strict.heap_base;
    let Some(errno_address) = strict.tls_base.checked_add(crate::emulation::ERRNO) else {
        return Err(invalid("errno address overflows"));
    };
    let convention = super::Convention {
        arguments: &[],
        clobbered: &[],
    };
    let mut machine = Machine {
        strict_memory: Some(strict),
        data: None,
        faulted: false,
        source: None,
        isa: image.isa,
        big_endian,
        convention: &convention,
        seed: 0,
        registers: FxHashMap::default(),
        memory: FxHashMap::default(),
        undefined: FxHashSet::default(),
        calls: Vec::new(),
        blocks: &[],
        block_indices_by_address: FxHashMap::default(),
        result_extensions: &super::NO_EXTENSIONS,
        undefined_read: std::cell::Cell::new(None),
        touched: std::cell::RefCell::default(),
    };
    let physical = physical_registers(image.isa);
    let stack = initialize_registers(&mut machine, image, options, &physical)?;
    let width = vlk_arch::arch::pointer_bytes(image.isa);
    initialize_arguments(&mut machine, program, start, options, stack, width)?;
    let mut ends = FxHashSet::default();
    for end in &options.end {
        ends.insert(image.code_address(end.value()?));
    }
    let input = match &options.stdin {
        Some(input) => input.bytes()?,
        None => Vec::new(),
    };
    let socket_peer = match &options.socket_peer {
        Some(peer) => peer.bytes()?,
        None => Vec::new(),
    };
    let heap_next = reserved_heap_end(&machine, options, heap_base)?;
    let files = process_files(image, options);
    let mut runner = Runner {
        files: match super::stdio::Files::new(files) {
            Ok(files) => files,
            Err(error) => return Err(invalid(error)),
        },
        streams: [0; 3],
        console: Console {
            input,
            position: 0,
            stdout: Vec::new(),
            stderr: Vec::new(),
        },
        heap: Heap {
            base: heap_base,
            next: heap_next,
            allocations: BTreeMap::new(),
        },
        network: Network {
            peer: socket_peer,
            position: 0,
            sockets: FxHashMap::default(),
        },
        lifted: Lifted::default(),
        machine,
        facts: FxHashMap::default(),
        program,
        options,
        deadline,
        steps: 0,
        instructions: 0,
        clock_offset: 0,
        address: image.code_address(start),
        ends,
        trace: Vec::new(),
        process: super::library::process::Process::new(0),
        anti_analysis: Vec::new(),
        random: super::random::Random::default(),
        cxx: Rc::default(),
        return_cleanup: 0,
        errno_address,
        resource_limits: FxHashMap::default(),
        locale: None,
        recovery,
        windows: None,
        api_calls: Vec::new(),
        unpacking: unpack.map(|unpack| {
            unpack
                .stop_address
                .as_deref()
                .and_then(vlk_base::addr::parse)
                .map_or(UnpackEnd::WrittenCode, UnpackEnd::Address)
        }),
        executed_addresses: BTreeSet::new(),
    };
    if let Err(error) = runner.initialize_windows() {
        return Err(invalid(error));
    }
    initialize_memory(&mut runner.machine, options)?;
    if let Err(error) = runner.initialize_io(start, stack) {
        return Err(invalid(error));
    }
    let before = runner.machine.memory.clone();
    if unpack.is_some() {
        runner
            .machine
            .strict_memory
            .as_ref()
            .expect("execution uses mapped memory")
            .clear_writes();
    }
    if runner.recovery.is_some() {
        let sp = vlk_arch::arch::stack_pointer(image.isa);
        for &register in &physical {
            if register != sp {
                runner.facts.insert(register, Fact::TOP);
            }
        }
        if let Some(index) = vlk_arch::arch::link_register(image.isa) {
            runner.assign_fact(
                RegRef {
                    index,
                    width: width * 8,
                },
                Fact::constant(0),
            );
        } else {
            runner.machine.store(stack, 0, width);
        }
    }
    let stopped = match runner.windows_callbacks(windows::TlsReason::ProcessAttach) {
        Ok(()) => runner.execute(start, 0),
        Err(stop) => stop,
    };
    Ok(runner.report(stopped, &before, stack, &physical))
}

fn reserved_heap_end(machine: &Machine<'_>, options: &Options, heap_base: u64) -> Result<u64> {
    let mut heap_next = heap_base;
    for &address in machine.memory.keys() {
        if (heap_base..heap_base + HEAP_SIZE).contains(&address) {
            heap_next = heap_next.max(address + 1);
        }
    }
    for write in &options.memory {
        let address = write.address.value()?;
        let size = write
            .bytes
            .as_ref()
            .map_or(u64::from(write.width.unwrap_or(0)), |bytes| {
                bytes.len() as u64
            });
        let end = address.saturating_add(size);
        if size != 0 && address < heap_base + HEAP_SIZE && end > heap_base {
            heap_next = heap_next.max(end.min(heap_base + HEAP_SIZE));
        }
    }
    Ok(heap_next)
}

/// The files of the options, with process status files for a program that
/// is not a Windows one.
fn process_files(image: &Image, options: &Options) -> BTreeMap<String, Vec<u8>> {
    let mut files = options.files.clone();
    if image.format != vlk_base::target::Format::Pe {
        let tracer_process_id = if options.anti_analysis.debugger_present {
            options.anti_analysis.tracer_process_id
        } else {
            0
        };
        let status = format!(
            "Name:\tprogram\nState:\tR (running)\nPid:\t1000\nPPid:\t{}\nTracerPid:\t{}\nUid:\t1000\t1000\t1000\t1000\nGid:\t1000\t1000\t1000\t1000\n",
            options.anti_analysis.parent_process_id, tracer_process_id
        );
        files
            .entry("/proc/self/status".to_owned())
            .or_insert_with(|| status.into_bytes());
        files.entry("/proc/self/maps".to_owned()).or_insert_with(|| {
        b"00400000-00401000 r-xp 00000000 00:00 0 [program]\n7fff0000-80000000 rw-p 00000000 00:00 0 [stack]\n".to_vec()
    });
    }
    files
}

fn initialize_registers(
    machine: &mut Machine<'_>,
    image: &Image,
    options: &Options,
    physical: &[u16],
) -> Result<u64> {
    for &register in physical {
        machine.registers.insert(register, 0);
    }
    if matches!(image.isa, Isa::X86_64 | Isa::I386) {
        // The C calling conventions enter with the direction flag clear.
        machine
            .registers
            .insert(vlk_analysis::lift::execution::DIRECTION, 0);
    }
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    let width = vlk_arch::arch::pointer_bytes(image.isa);
    let stack = super::entry_stack(image.isa);
    machine.registers.insert(sp, stack);
    let memory = machine
        .strict_memory
        .as_ref()
        .expect("execution uses mapped memory");
    let initial = match crate::emulation::tls::initial(image, memory, options.canary.as_ref()) {
        Ok(initial) => initial,
        Err(error) => return Err(invalid(error)),
    };
    if let Some(register) = crate::emulation::tls::register(image) {
        machine.registers.insert(register, memory.tls_base);
    }
    machine.memory.extend(initial);
    for (name, word) in &options.registers {
        let found = physical
            .iter()
            .find(|&&index| vlk_ir::ir::reg_name(image.isa, index, 64) == *name);
        let Some(&index) = found else {
            return Err(invalid(format!("unknown full register name: {name}")));
        };
        let value = word.value()?;
        machine.assign(
            RegRef {
                index,
                width: if width == 4 && index < 16 { 32 } else { 64 },
            },
            value,
        );
    }
    Ok(machine.register(sp))
}

fn initialize_arguments(
    machine: &mut Machine<'_>,
    program: &Program,
    start: u64,
    options: &Options,
    stack: u64,
    width: u8,
) -> Result<()> {
    let image = program.image();
    let abi = vlk_analysis::lift::convention_of(program, start);
    if image.go && !options.arguments.is_empty() {
        return Err(invalid(
            "Go arguments require explicit registers and memory",
        ));
    }
    for (index, word) in options.arguments.iter().enumerate() {
        let value = word.value()?;
        match arguments::on_entry(image.isa, abi, index, stack).map_err(invalid)? {
            Argument::Register(index) => {
                let width = width * 8;
                machine.assign(RegRef { index, width }, value);
            }
            Argument::Stack(address) => machine.store(address, value, width),
        }
    }
    Ok(())
}

fn initialize_memory(machine: &mut Machine<'_>, options: &Options) -> Result<()> {
    let mut total = 0usize;
    for write in &options.memory {
        let address = write.address.value()?;
        let bytes = match (&write.bytes, &write.value, write.width) {
            (Some(bytes), None, None) => bytes.clone(),
            (None, Some(value), Some(width @ (1 | 2 | 4 | 8))) => {
                let value = value.value()?;
                machine.bytes_of(value, width)
            }
            _ => {
                return Err(invalid(
                    "memory write needs bytes, or value and width (1, 2, 4, 8)",
                ));
            }
        };
        total = total.saturating_add(bytes.len());
        if total > HEAP_SIZE as usize {
            return Err(invalid("initial memory writes exceed 16 MiB"));
        }
        if !machine
            .strict_memory
            .as_ref()
            .expect("strict memory")
            .check(address, bytes.len() as u64, /* write */ true)
        {
            break;
        }
        for (offset, byte) in bytes.into_iter().enumerate() {
            machine.memory.insert(address + offset as u64, byte);
        }
    }
    if let Some(error) = machine
        .strict_memory
        .as_ref()
        .expect("strict memory")
        .fault
        .borrow_mut()
        .take()
    {
        return Err(invalid(format!("initial state: {error}")));
    }
    Ok(())
}

impl Runner<'_> {
    fn unpack_stop(&mut self, address: u64) -> Option<Stop> {
        let address = self.program.image().code_address(address);
        self.address = address;
        match self.unpacking? {
            UnpackEnd::Address(end) if end == address => return Some(Stop::UnpackAddress),
            UnpackEnd::WrittenCode if self.written(address) && !self.passing_code(address) => {
                return Some(Stop::WrittenCode);
            }
            _ => {}
        }
        self.executed_addresses.insert(address);
        None
    }

    fn written(&self, address: u64) -> bool {
        self.machine
            .strict_memory
            .as_ref()
            .is_some_and(|memory| memory.was_written(address))
    }

    /// Whether `address` is in memory the program mapped while it ran: code
    /// it wrote there runs on the way to the code it restores, which is in
    /// the image, the heap or a program it mapped.
    fn passing_code(&self, address: u64) -> bool {
        self.unpacking.is_some()
            && !crate::unpack::mapped(self.program.image())
                .iter()
                .any(|section| section.vaddr <= address && address - section.vaddr < section.size)
            && self
                .machine
                .strict_memory
                .as_ref()
                .is_some_and(|memory| !memory.in_heap(address))
            && self.windows_mapped_program(address).is_none()
    }

    fn written_bytes(&self, address: u64, limit: u64) -> Vec<u8> {
        let mut bytes = Vec::new();
        let mut at = address;
        while (bytes.len() as u64) < limit && self.written(at) {
            bytes.push(self.machine.memory.get(&at).copied().unwrap_or(0));
            let Some(next) = at.checked_add(1) else {
                break;
            };
            at = next;
        }
        bytes
    }

    fn lift_written(&mut self, address: u64) -> std::result::Result<Rc<Code>, Stop> {
        let bytes = self.written_bytes(address, MAX_CODE_SIZE);
        if let Some((known, code)) = self.lifted.written.get(&address)
            && *known == bytes
        {
            return Ok(Rc::clone(code));
        }
        let blocks =
            match vlk_analysis::lift::lift_written_for_execution(self.program, address, &bytes) {
                Ok(blocks) => blocks,
                Err(error) => return Err(Stop::Error(error.to_string())),
            };
        let code = Rc::new(Code::new(blocks));
        self.lifted
            .written
            .insert(address, (bytes, Rc::clone(&code)));
        Ok(code)
    }

    fn report(
        mut self,
        stopped: Stop,
        before: &FxHashMap<u64, u8>,
        stack: u64,
        physical: &[u16],
    ) -> (Report, Option<strings::Recovery>) {
        let observed = self
            .machine
            .strict_memory
            .as_ref()
            .expect("strict memory")
            .observed_reads
            .borrow()
            .clone();
        self.anti_analysis.extend(observed);
        let (mut reason, mut error) = match stopped {
            Stop::Return => ("return", None),
            Stop::Exit => ("exit", None),
            Stop::End => ("end address", None),
            Stop::StackCheckFail => ("stack check failed", None),
            Stop::Trap => ("trap", None),
            Stop::Steps => ("step limit", None),
            Stop::Time => ("time limit", None),
            Stop::UnpackAddress => ("requested address", None),
            Stop::WrittenCode => ("written code reached", None),
            Stop::Error(error) => (
                "error",
                Some(format!("instruction 0x{:x}: {error}", self.address)),
            ),
            Stop::Exception(exception) => (
                "error",
                Some(format!(
                    "instruction 0x{:x}: unhandled Windows exception 0x{:08x}: {}",
                    self.address, exception.code, exception.message
                )),
            ),
            Stop::Resume(address) => (
                "error",
                Some(format!("unhandled Windows continuation at 0x{address:x}")),
            ),
            Stop::ThreadExit(code) => (
                "error",
                Some(format!("unhandled Windows thread exit {code}")),
            ),
        };
        if self.program.image().isa == Isa::Arm32 {
            let pc = if reason == "return" {
                self.register_fact(14, 32)
                    .ok()
                    .and_then(Fact::singleton)
                    .map(|value| value & !1)
            } else {
                Some(self.address)
            };
            match pc {
                Some(pc) => self.assign_fact(
                    RegRef {
                        index: 15,
                        width: 32,
                    },
                    Fact::constant(pc),
                ),
                None => self.assign_fact(
                    RegRef {
                        index: 15,
                        width: 32,
                    },
                    Fact::TOP,
                ),
            }
        }
        let mut registers = BTreeMap::new();
        for &register in physical {
            let value = self
                .register_fact(register, 64)
                .ok()
                .and_then(Fact::singleton);
            registers.insert(
                vlk_ir::ir::reg_name(self.program.image().isa, register, 64),
                value.map_or_else(|| "unknown".to_owned(), vlk_base::addr::format),
            );
        }
        let memory = self
            .machine
            .strict_memory
            .as_ref()
            .expect("strict memory")
            .changes(before, &self.machine.memory);
        let written_regions = self
            .machine
            .strict_memory
            .as_ref()
            .expect("strict memory")
            .written_regions();
        let executed_addresses = self.executed_addresses.iter().copied().collect();
        let reads = match self.read_results() {
            Ok(reads) => reads,
            Err(message) => {
                reason = "error";
                error = Some(match error {
                    Some(cause) => format!("{cause}; post-run read: {message}"),
                    None => format!("post-run read: {message}"),
                });
                Vec::new()
            }
        };
        let mut files = self.files.committed.clone();
        if self.program.image().format != vlk_base::target::Format::Pe {
            for path in ["/proc/self/status", "/proc/self/maps"] {
                if !self.options.files.contains_key(path) {
                    files.remove(path);
                }
            }
        }
        let windows_exports = self.windows_exports();
        let mapped_program = self.windows_mapped_program(self.address);
        let report = Report {
            files,
            stdout: String::from_utf8_lossy(&self.console.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&self.console.stderr).into_owned(),
            reads,
            registers,
            return_value: self
                .register_fact(vlk_arch::arch::RETURN, 64)
                .ok()
                .and_then(Fact::singleton)
                .map_or_else(|| "unknown".to_owned(), vlk_base::addr::format),
            memory,
            steps: self.steps,
            reason: reason.to_owned(),
            address: vlk_base::addr::format(self.address),
            error,
            trace: self.trace,
            heap_base: vlk_base::addr::format(self.heap.base),
            heap_size: HEAP_SIZE,
            stack_pointer: vlk_base::addr::format(stack),
            anti_analysis: self.anti_analysis,
            api_calls: self.api_calls,
            written_regions,
            executed_addresses,
            windows_exports,
            mapped_program,
        };
        (report, self.recovery)
    }

    fn check_deadline(&self) -> std::result::Result<(), Stop> {
        match self.deadline {
            Some(deadline) if Instant::now() >= deadline => Err(Stop::Time),
            _ => Ok(()),
        }
    }

    fn tick(&mut self) -> std::result::Result<(), Stop> {
        if self.steps.is_multiple_of(1024) {
            self.check_deadline()?;
        }
        if self.steps >= self.options.step_limit {
            return Err(Stop::Steps);
        }
        self.steps += 1;
        Ok(())
    }

    fn memory_error(&self) -> std::result::Result<(), Stop> {
        let memory = self.machine.strict_memory.as_ref().expect("strict memory");
        let access = memory.fault_access.borrow_mut().take();
        match memory.fault.borrow_mut().take() {
            Some(error) if self.windows.is_some() && access.is_some() => {
                Err(Stop::Exception(windows::seh::Exception {
                    code: 0xc0000005,
                    access,
                    message: error,
                }))
            }
            Some(error) => Err(Stop::Error(error)),
            None => Ok(()),
        }
    }

    fn eval(&self, expression: &Expr) -> std::result::Result<u64, Stop> {
        if self.facts.is_empty() && self.recovery.is_none() {
            return self.evaluate_concrete(expression);
        }
        self.value_fact(expression)?
            .singleton()
            .ok_or_else(|| Stop::Error("read of an undefined register".to_owned()))
    }

    /// Every PowerPC comparison copies the summary overflow bit, which a call
    /// leaves unknown, into a bit of the condition register.
    fn is_condition_bit(&self, register: u16) -> bool {
        use vlk_arch::arch::powerpc::{CR0, SLOTS};
        matches!(self.program.image().isa, Isa::PowerPc | Isa::PowerPc64)
            && (CR0..SLOTS).contains(&register)
    }

    fn evaluate_concrete(&self, expression: &Expr) -> std::result::Result<u64, Stop> {
        let result = self.machine.eval(expression);
        self.memory_error()?;
        match result {
            Ok(value) => Ok(value),
            Err("division by zero") if self.windows.is_some() => Err(self.windows_divide_fault()),
            Err(error) => Err(Stop::Error(error.to_owned())),
        }
    }

    fn lift(&mut self, address: u64) -> std::result::Result<Rc<Code>, Stop> {
        if let Some(code) = self.lifted.code.get(&address) {
            return Ok(Rc::clone(code));
        }
        if self.written(address) && self.passing_code(address) {
            return self.lift_written(address);
        }
        let size = match code_range(self.program.image(), address, &self.ends) {
            Ok(size) => size,
            Err(message) => return Err(Stop::Error(message)),
        };
        let mut targets = self.ends.clone();
        targets.retain(|target| *target >= address && *target < address.saturating_add(size));
        let mut blocks =
            match vlk_analysis::lift::lift_for_execution(self.program, address, size, &targets) {
                Ok(blocks) => blocks,
                Err(error) => return Err(Stop::Error(error.to_string())),
            };
        if self.ends.contains(&address.saturating_add(size)) {
            blocks.push(Block {
                start: address + size,
                stmts: Vec::new(),
            });
        }
        self.check_deadline()?;
        let code = Rc::new(Code::new(blocks));
        self.lifted.code.insert(address, Rc::clone(&code));
        Ok(code)
    }

    fn execute(&mut self, address: u64, depth: usize) -> Stop {
        let stack = self
            .machine
            .register(vlk_arch::arch::stack_pointer(self.program.image().isa));
        let mut target = address;
        loop {
            let stopped = self.execute_code(target, depth);
            let stopped = match stopped {
                Stop::Exception(exception) => match self.windows_exception(exception) {
                    Ok(target) => Stop::Resume(target),
                    Err(stop) => stop,
                },
                stop => stop,
            };
            match stopped {
                Stop::Resume(address)
                    if self
                        .machine
                        .register(vlk_arch::arch::stack_pointer(self.program.image().isa))
                        <= stack =>
                {
                    target = address;
                }
                stop => return stop,
            }
        }
    }

    fn execute_code(&mut self, address: u64, depth: usize) -> Stop {
        if let Some(recovery) = &mut self.recovery {
            recovery.depth = depth;
        }
        if depth > 128 {
            return Stop::Error("call depth exceeds 128".to_owned());
        }
        if let Some(stop) = self.unpack_stop(address) {
            return stop;
        }
        if self
            .ends
            .contains(&self.program.image().code_address(address))
        {
            return Stop::End;
        }
        if let Err(stop) = self.check_deadline() {
            return stop;
        }
        if self.steps >= self.options.step_limit {
            return Stop::Steps;
        }
        if let Err(stop) = self.recovery_entry(depth) {
            return stop;
        }
        let code = match self.lift(self.program.image().code_address(address)) {
            Ok(code) => code,
            Err(stop) => return stop,
        };
        let mut index = 0;
        while let Some(block) = code.blocks.get(index) {
            if let Some(stop) = self.unpack_stop(block.start) {
                return stop;
            }
            if self.ends.contains(&block.start) {
                self.address = block.start;
                return Stop::End;
            }
            let mut next = index + 1;
            for statement in &block.stmts {
                if let StmtKind::Assign {
                    dest,
                    value: Expr::Const(address, _),
                    ..
                } = &statement.kind
                    && dest.index == vlk_analysis::lift::execution::ADDRESS
                {
                    self.instructions = self.instructions.saturating_add(1);
                    self.address = *address;
                    if let Some(stop) = self.unpack_stop(*address) {
                        return stop;
                    }
                    if let Some(windows) = &mut self.windows {
                        windows.overwritten.clear();
                    }
                    if self.ends.contains(address) {
                        return Stop::End;
                    }
                    if self.steps >= self.options.step_limit {
                        return Stop::Steps;
                    }
                    if self.options.trace {
                        self.trace.push(vlk_base::addr::format(*address));
                    }
                    continue;
                }
                if let Err(stop) = self.tick() {
                    return stop;
                }
                match self.statement(statement, depth) {
                    Ok(Some(target)) => {
                        let target = self.program.image().code_address(target);
                        if self.ends.contains(&target) {
                            self.address = target;
                            return Stop::End;
                        }
                        if let Some(result) =
                            self.windows_call(target, None, None, CallKind::Tail, depth)
                        {
                            if let Err(stop) = result {
                                return stop;
                            }
                            let value = Expr::reg(
                                vlk_arch::arch::RETURN,
                                vlk_arch::arch::pointer_bytes(self.program.image().isa) * 8,
                            );
                            return match self.return_statement(&value, depth) {
                                Err(stop) => stop,
                                Ok(_) => unreachable!("a return statement stops execution"),
                            };
                        }
                        if self.program.image().isa == Isa::Arm32 {
                            let imported = match self.imported_target(target) {
                                Ok(target) => target,
                                Err(stop) => return stop,
                            };
                            if imported != target
                                || self.program.image().imports.contains_key(&target)
                            {
                                return match self.call(
                                    imported,
                                    vlk_analysis::lift::convention_of(self.program, target),
                                    CallKind::Tail,
                                    depth,
                                ) {
                                    Ok(()) => Stop::Return,
                                    Err(stop) => stop,
                                };
                            }
                        }
                        if let Some(index) = code.block_at(target) {
                            next = index;
                            break;
                        }
                        return self.execute(target, depth + 1);
                    }
                    Ok(None) => {}
                    Err(stop) => return stop,
                }
                if let Err(stop) = self.memory_error() {
                    return stop;
                }
            }
            index = next;
        }
        Stop::Error("execution ran past the lifted code".to_owned())
    }

    fn x86_instruction(&self) -> std::result::Result<iced_x86::Instruction, Stop> {
        if self.written(self.address) && self.passing_code(self.address) {
            let bytes = self.written_bytes(self.address, 15);
            let bits = vlk_arch::arch::x86::bits(self.program.image().isa);
            let instruction = iced_x86::Decoder::with_ip(
                bits,
                &bytes,
                self.address,
                iced_x86::DecoderOptions::NONE,
            )
            .decode();
            if instruction.is_invalid() {
                return Err(Stop::Error("invalid x86 instruction".to_owned()));
            }
            return Ok(instruction);
        }
        x86_instruction_at(self.program.image(), self.address).map_err(Stop::Error)
    }

    fn statement(
        &mut self,
        statement: &Stmt,
        depth: usize,
    ) -> std::result::Result<Option<u64>, Stop> {
        match &statement.kind {
            StmtKind::Assign { dest, value, .. } => {
                if let Expr::Load { addr, width, .. } = value
                    && !self.machine.undefined.is_empty()
                {
                    let address = self.eval(addr)?;
                    if self.machine.is_undefined(address, *width) {
                        self.assign_fact(*dest, Fact::TOP);
                        return Ok(None);
                    }
                }
                let origin = self.origin(value);
                if self.facts.is_empty() && self.recovery.is_none() {
                    let value = self.evaluate_concrete(value)?;
                    self.assign_register(*dest, value);
                } else {
                    let fact = self.value_fact(value)?;
                    if self.recovery.is_none()
                        && !self.is_condition_bit(dest.index)
                        && (fact.zeros | fact.ones) & super::mask(u32::from(dest.width)) == 0
                    {
                        return Err(Stop::Error("read of an undefined register".to_owned()));
                    }
                    self.assign_fact(*dest, fact);
                }
                if let Some(recovery) = &mut self.recovery {
                    recovery.registers.insert(dest.index, origin);
                }
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let address = self.eval(addr)?;
                let fact = self.value_fact(value)?;
                if self.recovery.is_some() {
                    let origin = self.origin(value);
                    self.recovery_store(address, *width, fact, origin)?;
                } else {
                    let mask = super::mask(u32::from(*width) * 8);
                    match fact.singleton() {
                        Some(value) => self.machine.store(address, value, *width),
                        None if (fact.zeros | fact.ones) & mask == 0 => {
                            self.machine.store_undefined(address, *width);
                        }
                        None => {
                            return Err(Stop::Error("read of an undefined register".to_owned()));
                        }
                    }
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
                let bits = u32::from(*width);
                if super::holds(*cond, self.eval(lhs)?, self.eval(rhs)?, bits) {
                    return Ok(Some(*target));
                }
            }
            StmtKind::Br { target, .. } => return Ok(Some(*target)),
            StmtKind::BrIndirect { target, .. } => {
                return Ok(Some(self.eval(target)?));
            }
            StmtKind::Switch {
                width,
                index,
                cases,
                default,
                ..
            } => {
                let value = self.eval(index)?;
                match vlk_ir::ir::semantics::case_taken(value, *width, cases, *default) {
                    Some(target) => return Ok(Some(target)),
                    None => return Err(Stop::Error("switch has no matching case".to_owned())),
                }
            }
            StmtKind::Ret { value, .. } => return self.return_statement(value, depth),
            StmtKind::Call(Call {
                kind,
                target,
                through,
                convention,
                outputs,
                ..
            }) => {
                self.call_statement(
                    *kind,
                    *target,
                    through.as_ref(),
                    *convention,
                    outputs,
                    depth,
                )?;
            }
            StmtKind::ExceptionReturn => {
                return Err(Stop::Error(
                    "an exception return, which a process cannot run".to_owned(),
                ));
            }
            StmtKind::Trap(_) => {
                if self.windows.is_some()
                    && self
                        .x86_instruction()
                        .is_ok_and(|instruction| instruction.mnemonic() == iced_x86::Mnemonic::Int3)
                {
                    return Err(Stop::Exception(windows::seh::Exception {
                        code: 0x80000003,
                        access: None,
                        message: "breakpoint".to_owned(),
                    }));
                }
                let handler = self.process.handler(5).copied();
                let breakpoint = self.program.image().format == vlk_base::target::Format::Elf
                    && self.program.image().isa == Isa::X86_64
                    && self.x86_instruction().is_ok_and(|instruction| {
                        instruction.mnemonic() == iced_x86::Mnemonic::Int3
                    });
                if let Some(handler) = handler.filter(|_| breakpoint) {
                    let convention = vlk_analysis::lift::convention_of(self.program, handler);
                    let Some(&argument) = convention.arguments().first() else {
                        return Err(Stop::Error(
                            "SIGTRAP handler has no argument register".to_owned(),
                        ));
                    };
                    self.assign_fact(
                        RegRef {
                            index: argument,
                            width: 64,
                        },
                        Fact::constant(5),
                    );
                    self.call(handler, convention, CallKind::Invoke, depth)?;
                } else {
                    return Err(Stop::Trap);
                }
            }
            StmtKind::Unsupported { text, .. } => {
                if text.starts_with("undecodable") {
                    for word in text.split_whitespace() {
                        if word.starts_with("0x")
                            && let Some(address) = vlk_base::addr::parse(word.trim_end_matches(':'))
                        {
                            self.address = address;
                            break;
                        }
                    }
                }
                return Err(Stop::Error(format!("unsupported instruction: {text}")));
            }
            StmtKind::BrifFlags { .. } => {
                return Err(Stop::Error(
                    "branch depends on unavailable flags".to_owned(),
                ));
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
                self.atomic(*op, *width, inputs, outputs)?;
            }
            StmtKind::Machine {
                instruction:
                    instruction @ (vlk_ir::ir::MachineInstruction::LoadLanes { lanes, bits }
                    | vlk_ir::ir::MachineInstruction::StoreLanes { lanes, bits }),
                inputs,
                outputs,
            } => {
                let mut args = Vec::with_capacity(inputs.len());
                for input in inputs {
                    args.push(self.eval(input)?);
                }
                // The convention matters to parameters only.
                let mut domain = self.domain(Convention::SysV, CallKind::Invoke);
                let shape = (*lanes, *bits);
                if matches!(
                    instruction,
                    vlk_ir::ir::MachineInstruction::StoreLanes { .. }
                ) {
                    super::lanes::store(&mut domain, shape, &args)?;
                } else {
                    let loaded = super::lanes::load(&mut domain, shape, &args)?;
                    for (&dest, value) in outputs.iter().zip(loaded) {
                        self.assign_fact(dest, Fact::constant(value));
                    }
                }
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
            } if self.program.image().isa == Isa::AArch64 => {
                let register = vlk_arch::arch::aarch64::TPIDR_EL0;
                if *write {
                    let value = self.eval(&inputs[0])?;
                    self.assign_fact(
                        RegRef {
                            index: register,
                            width: 64,
                        },
                        Fact::constant(value),
                    );
                } else {
                    let value = self.register_fact(register, 64)?;
                    self.assign_fact(outputs[0], value);
                }
            }
            StmtKind::Machine {
                instruction:
                    vlk_ir::ir::MachineInstruction::ArmSystem {
                        register: 0xdf02,
                        write: false,
                    },
                outputs,
                ..
            } if self.program.image().isa == Isa::AArch64 => {
                let value = self.clock_ticks();
                self.assign_fact(outputs[0], Fact::constant(value));
                self.anti_analysis.push("cntvct_el0".to_owned());
            }
            StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::Rdtsc,
                outputs,
                ..
            }
            | StmtKind::Machine {
                instruction: vlk_ir::ir::MachineInstruction::Rdtscp,
                outputs,
                ..
            } if self.program.image().isa == Isa::X86_64
                || self.program.image().isa == Isa::I386 =>
            {
                let value = self.clock_ticks();
                self.assign_fact(outputs[0], Fact::constant(value));
                if outputs.len() > 1 {
                    self.assign_fact(outputs[1], Fact::constant(0));
                }
                self.anti_analysis.push(if outputs.len() > 1 {
                    "rdtscp".to_owned()
                } else {
                    "rdtsc".to_owned()
                });
            }
            StmtKind::Machine { .. } => {
                return Err(Stop::Error(
                    "instruction requires external machine state".to_owned(),
                ));
            }
        }
        Ok(None)
    }

    fn atomic(
        &mut self,
        op: vlk_ir::ir::AtomicOp,
        width: u8,
        inputs: &[Expr],
        outputs: &[RegRef],
    ) -> std::result::Result<(), Stop> {
        let mut args = Vec::with_capacity(inputs.len());
        for input in inputs {
            let evaluated = self.eval(input)?;
            args.push(evaluated);
        }
        // The convention matters to parameters only.
        let mut domain = self.domain(Convention::SysV, CallKind::Invoke);
        let held = super::atomics::execute(&mut domain, op, width, &args, outputs.len().max(1))?;
        for (&dest, value) in outputs.iter().zip(held) {
            self.assign_fact(dest, Fact::constant(value));
        }
        Ok(())
    }

    fn call_statement(
        &mut self,
        kind: CallKind,
        target: Option<u64>,
        through: Option<&Expr>,
        convention: Convention,
        outputs: &[CallOutput],
        depth: usize,
    ) -> std::result::Result<(), Stop> {
        if kind == CallKind::Syscall {
            if self.program.image().format != vlk_base::target::Format::Elf
                || self.recovery.is_some()
            {
                return Err(Stop::Error(
                    "Linux syscalls require explicit ELF emulation".into(),
                ));
            }
            let evaluated = self.eval(&Expr::reg(convention.arguments()[0], 64))?;
            let called = syscalls::called(self.program.image().isa, convention, evaluated);
            let value = match called.map(|call| call.name) {
                Some("read") => {
                    self.system_io(super::library::streams::Operation::Read, convention, kind)?
                }
                Some("write") => {
                    self.system_io(super::library::streams::Operation::Write, convention, kind)?
                }
                Some("exit" | "exit_group") => return Err(Stop::Exit),
                Some("mprotect") => {
                    let address = self.argument(1, convention, kind)?;
                    let length = self.argument(2, convention, kind)?;
                    let access = self.argument(3, convention, kind)?;
                    u64::from(self.protect(address, length, access)).wrapping_neg()
                }
                name => {
                    return Err(Stop::Error(
                        super::library::process::unsupported_system_call(name, evaluated),
                    ));
                }
            };
            for &register in convention.clobbered() {
                self.assign_fact(
                    RegRef {
                        index: register,
                        width: 64,
                    },
                    Fact::TOP,
                );
            }
            self.assign_fact(
                RegRef {
                    index: 0,
                    width: 64,
                },
                Fact::constant(value),
            );
            // A call that succeeds clears cr0's summary overflow bit.
            let failed = matches!(
                convention,
                Convention::SyscallPowerPc | Convention::SyscallPowerPc64
            )
            .then(|| vlk_arch::arch::powerpc::condition(3));
            if let Some(failed) = failed {
                self.assign_fact(
                    RegRef {
                        index: failed,
                        width: 64,
                    },
                    Fact::constant(0),
                );
            }
            for output in outputs {
                if output.register == 0 {
                    self.assign_fact(output.dest, Fact::constant(value));
                } else if Some(output.register) == failed {
                    self.assign_fact(output.dest, Fact::constant(0));
                }
            }
            return Ok(());
        }
        let original = target;
        let target = match target {
            Some(target) => target,
            None => {
                let Some(through) = through else {
                    return Err(Stop::Error("call target is unknown".to_owned()));
                };
                if let Expr::Load { addr, .. } = through
                    && let Expr::Const(slot, _) = addr.as_ref()
                    && self.program.image().imports.contains_key(slot)
                {
                    *slot
                } else {
                    self.eval(through)?
                }
            }
        };
        let target = self.imported_target(target)?;
        if depth == 0 {
            self.recover_inline(target, convention, kind);
        }
        match self.windows_call(target, original, through, kind, depth) {
            Some(result) => result?,
            None => self.call(target, convention, kind, depth)?,
        }
        let mut values = Vec::new();
        for output in outputs {
            let value = self.register_fact(output.register, 64)?;
            values.push((
                output.dest,
                value,
                self.recovery
                    .as_ref()
                    .and_then(|r| r.registers.get(&output.register))
                    .copied()
                    .unwrap_or(0),
            ));
        }
        for (dest, value, origin) in values {
            self.assign_fact(dest, value);
            if let Some(recovery) = &mut self.recovery {
                recovery.registers.insert(dest.index, origin);
            }
        }
        Ok(())
    }

    fn return_statement(
        &mut self,
        value: &Expr,
        depth: usize,
    ) -> std::result::Result<Option<u64>, Stop> {
        self.check_recovery_return(depth)?;
        let value = self.value_fact(value)?;
        if matches!(self.program.image().isa, Isa::X86_64 | Isa::I386) {
            let instruction = self.x86_instruction()?;
            let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
            let sp = vlk_arch::arch::stack_pointer(self.program.image().isa);
            let address = self.eval(&Expr::reg(sp, width * 8))?;
            self.machine.load(address, width);
            self.memory_error()?;
            let cleanup = if instruction.mnemonic() == iced_x86::Mnemonic::Ret {
                if instruction.op_count() == 0 {
                    0
                } else {
                    u64::from(instruction.immediate16())
                }
            } else {
                self.return_cleanup
            };
            self.return_cleanup = cleanup;
            let Some(stack) = address
                .checked_add(u64::from(width))
                .and_then(|stack| stack.checked_add(cleanup))
            else {
                return Err(Stop::Error("return stack address overflows".to_owned()));
            };
            self.assign_register(
                RegRef {
                    index: sp,
                    width: width * 8,
                },
                stack,
            );
        }
        self.assign_fact(
            RegRef {
                index: vlk_arch::arch::RETURN,
                width: 64,
            },
            value,
        );
        Err(Stop::Return)
    }

    fn imported_target(&self, target: u64) -> std::result::Result<u64, Stop> {
        let mut slot = self
            .program
            .image()
            .imports
            .contains_key(&target)
            .then_some(target)
            .or_else(|| imports::arm32_slot(self.program.image(), target));
        if slot.is_none()
            && let Some(name) = self.cxx.stub(self.program.image(), target)
        {
            for (&address, imported) in &self.program.image().imports {
                if imported != name {
                    continue;
                }
                if slot.replace(address).is_some() {
                    return Err(Stop::Error(format!("multiple import slots match {name}")));
                }
            }
            if slot.is_none() {
                return Err(Stop::Error(format!("no import slot for {name}")));
            }
        }
        let Some(slot) = slot else {
            return Ok(target);
        };
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa);
        let value = if self.recovery.is_some() {
            let Some(value) = self.recovery_load(slot, width, false)?.singleton() else {
                return Err(Stop::Error(
                    "import target depends on unknown input".to_owned(),
                ));
            };
            value
        } else {
            self.machine.load(slot, width)
        };
        self.memory_error()?;
        if (0..u64::from(width)).any(|offset| {
            let address = self.machine.byte_address(slot, offset);
            self.machine.memory.contains_key(&address)
        }) {
            return Ok(value);
        }
        Ok(slot)
    }

    /// Leaves the value that the library function `name` returned where
    /// `convention` puts one of its declared type.
    fn library_result(&mut self, name: &str, convention: Convention, value: u64) {
        let place = super::results::place(name, self.program.image(), convention);
        self.external_result(convention, None);
        let Some(place) = place else {
            return;
        };
        let value = place.held(value);
        let width = vlk_arch::arch::pointer_bytes(self.program.image().isa) * 8;
        for (index, &register) in place.registers.iter().enumerate() {
            self.assign_fact(
                RegRef {
                    index: register,
                    width,
                },
                Fact::constant(value >> (index * usize::from(width))),
            );
        }
    }

    fn external_result(&mut self, convention: Convention, value: Option<u64>) {
        if let Some(recovery) = &mut self.recovery {
            for &register in convention.clobbered() {
                recovery.registers.remove(&register);
            }
            recovery.registers.remove(&vlk_arch::arch::RETURN);
        }
        for &register in convention.clobbered() {
            self.assign_fact(
                RegRef {
                    index: register,
                    width: 64,
                },
                Fact::TOP,
            );
        }
        if let Some(value) = value {
            self.assign_fact(
                RegRef {
                    index: vlk_arch::arch::RETURN,
                    width: 64,
                },
                Fact::constant(value),
            );
        }
    }

    pub(super) fn clock_ticks(&self) -> u64 {
        self.instructions
            .saturating_mul(self.options.anti_analysis.clock_ticks_per_instruction)
            .saturating_add(self.clock_offset)
    }

    pub(super) fn advance_clock(&mut self, ticks: u64) -> bool {
        let Some(offset) = self.clock_offset.checked_add(ticks) else {
            return false;
        };
        self.clock_offset = offset;
        true
    }

    /// Puts the arguments of a call below `stack`, past what its callers may
    /// still use there, and moves the stack pointer to them.
    pub(super) fn place_arguments(
        &mut self,
        convention: Convention,
        arguments: &[u64],
        stack: u64,
    ) -> std::result::Result<(), Stop> {
        let isa = self.program.image().isa;
        let width = vlk_arch::arch::pointer_bytes(isa);
        let size = (arguments.len() as u64)
            .checked_mul(width.into())
            .and_then(|size| size.checked_add(256));
        let Some(stack) = size.and_then(|size| stack.checked_sub(size)) else {
            return Err(Stop::Error("callback stack underflows".to_owned()));
        };
        let stack = stack & !15;
        for (index, &value) in arguments.iter().enumerate() {
            let place = arguments::at_call(isa, convention, CallKind::Invoke, index, stack)
                .map_err(|error| Stop::Error(error.to_owned()))?;
            match place {
                Argument::Register(index) => {
                    let width = width * 8;
                    self.assign_fact(RegRef { index, width }, Fact::constant(value));
                }
                Argument::Stack(address) => {
                    self.check_memory_range(address, width.into(), true)?;
                    self.machine.store(address, value, width);
                    self.memory_error()?;
                }
            }
        }
        self.assign_fact(
            RegRef {
                index: vlk_arch::arch::stack_pointer(isa),
                width: width * 8,
            },
            Fact::constant(stack),
        );
        Ok(())
    }

    pub(super) fn call_callback(
        &mut self,
        target: u64,
        arguments: &[u64],
        depth: usize,
    ) -> std::result::Result<u64, Stop> {
        if self.recovery.is_some() {
            return Err(Stop::Error(
                "callbacks are unavailable during string recovery".to_owned(),
            ));
        }
        let convention = vlk_analysis::lift::convention_of(self.program, target);
        let isa = self.program.image().isa;
        let width = vlk_arch::arch::pointer_bytes(isa) * 8;
        let stack_register = RegRef {
            index: vlk_arch::arch::stack_pointer(isa),
            width,
        };
        let old_stack = self.eval(&Expr::reg(stack_register.index, width))?;
        self.place_arguments(convention, arguments, old_stack)?;
        let result = self.call(target, convention, CallKind::Invoke, depth);
        self.assign_fact(stack_register, Fact::constant(old_stack));
        result?;
        self.eval(&Expr::reg(vlk_arch::arch::RETURN, 32))
    }

    fn call(
        &mut self,
        target: u64,
        convention: Convention,
        kind: CallKind,
        depth: usize,
    ) -> std::result::Result<(), Stop> {
        self.return_cleanup = 0;
        let name = self
            .program
            .image()
            .imports
            .get(&target)
            .map(String::as_str)
            .or_else(|| self.cxx.method(target))
            .or_else(|| self.cxx.local_name(self.program.image(), target));
        let key = vlk_base::addr::format(target);
        if let Some(value) = name
            .and_then(|name| self.options.call_returns.get(name))
            .or_else(|| self.options.call_returns.get(&key))
        {
            return match value.value() {
                Ok(value) => {
                    self.external_result(convention, Some(value));
                    Ok(())
                }
                Err(error) => Err(Stop::Error(error.to_string())),
            };
        }
        if let Some(name) = name {
            if let Some(call) = self.cxx.find(name)
                && (!matches!(call, super::cxx::Call::Unsupported) || !self.options.skip_calls)
            {
                return match self.cxx(call, convention, kind) {
                    Ok(value) => {
                        self.external_result(convention, Some(value));
                        Ok(())
                    }
                    Err(Stop::Error(message)) => Err(Stop::Error(format!("{message}: {name}"))),
                    Err(stop) => Err(stop),
                };
            }
            if let Some(hook) = super::library::find(name) {
                let value = self.hook(hook, convention, kind, depth)?;
                self.library_result(name, convention, value);
                return Ok(());
            }
            if self.options.skip_calls {
                self.external_result(convention, Some(0));
                return Ok(());
            }
            return Err(Stop::Error(format!(
                "unhandled imported call {name} at 0x{target:x}; supply callReturns or skipCalls"
            )));
        }
        if self.options.skip_calls
            && !self
                .program
                .image()
                .section_at(target)
                .is_some_and(|section| section.executable)
        {
            // Code the program wrote there is reached, not a function to
            // pass over.
            if let Some(stop) = self.unpack_stop(target) {
                return Err(stop);
            }
            if !(self.written(target) && self.passing_code(target)) {
                self.external_result(convention, Some(0));
                return Ok(());
            }
        }
        let sp = vlk_arch::arch::stack_pointer(self.program.image().isa);
        let old_sp = self.eval(&Expr::reg(
            sp,
            vlk_arch::arch::pointer_bytes(self.program.image().isa) * 8,
        ))?;
        let candidate = if depth == 0 {
            self.recovery_candidate(convention, kind, old_sp)
        } else {
            None
        };
        let pushed = if kind == CallKind::Invoke {
            convention.pushed_by_call() as u64
        } else {
            0
        };
        let Some(callee_sp) = old_sp.checked_sub(pushed) else {
            return Err(Stop::Error("call stack underflows".to_owned()));
        };
        self.assign_register(
            RegRef {
                index: sp,
                width: 64,
            },
            callee_sp,
        );
        if pushed != 0 {
            let instruction = self.x86_instruction()?;
            let next = instruction.next_ip();
            self.machine.store(callee_sp, next, pushed as u8);
            self.recovery_control_store(callee_sp, pushed as u8);
        }
        self.memory_error()?;
        let temporaries: FxHashMap<u16, u64> = self
            .machine
            .registers
            .iter()
            .filter(|(index, _)| {
                **index >= vlk_ir::ir::TEMP_BASE
                    && **index != vlk_analysis::lift::execution::DIRECTION
            })
            .map(|(&index, &value)| (index, value))
            .collect();
        self.machine.registers.retain(|index, _| {
            *index < vlk_ir::ir::TEMP_BASE || *index == vlk_analysis::lift::execution::DIRECTION
        });
        let mut temporary_facts = FxHashMap::default();
        for (&register, &fact) in &self.facts {
            if register >= vlk_ir::ir::TEMP_BASE
                && register != vlk_analysis::lift::execution::DIRECTION
            {
                temporary_facts.insert(register, fact);
            }
        }
        self.facts.retain(|register, _| {
            *register < vlk_ir::ir::TEMP_BASE
                || *register == vlk_analysis::lift::execution::DIRECTION
        });
        let caller = self.address;
        let temporary_origins: FxHashMap<_, _> =
            self.recovery
                .as_ref()
                .map_or_else(FxHashMap::default, |recovery| {
                    recovery
                        .registers
                        .iter()
                        .filter(|(index, _)| **index >= vlk_ir::ir::TEMP_BASE)
                        .map(|(&index, &origin)| (index, origin))
                        .collect()
                });
        let stopped = self.execute(target, depth + 1);
        if !matches!(stopped, Stop::Return) {
            return Err(stopped);
        }
        self.address = caller;
        if let Some(recovery) = &mut self.recovery {
            recovery.depth = depth;
        }
        self.finish_candidate(candidate, target, caller, callee_sp);
        self.machine.registers.retain(|index, _| {
            *index < vlk_ir::ir::TEMP_BASE || *index == vlk_analysis::lift::execution::DIRECTION
        });
        self.machine.registers.extend(temporaries);
        self.facts.retain(|register, _| {
            *register < vlk_ir::ir::TEMP_BASE
                || *register == vlk_analysis::lift::execution::DIRECTION
        });
        self.facts.extend(temporary_facts);
        if let Some(recovery) = &mut self.recovery {
            recovery
                .registers
                .retain(|index, _| *index < vlk_ir::ir::TEMP_BASE);
            recovery.registers.extend(temporary_origins);
        }
        self.assign_register(
            RegRef {
                index: sp,
                width: 64,
            },
            old_sp,
        );
        Ok(())
    }
}

pub(crate) fn x86_instruction_at(
    image: &Image,
    address: u64,
) -> std::result::Result<iced_x86::Instruction, String> {
    let Some(section) = image.section_at(address) else {
        return Err(format!("unmapped instruction at 0x{address:x}"));
    };
    let available = section.size.saturating_sub(address - section.vaddr).min(15);
    let Some(bytes) = image.read_vaddr(address, available) else {
        return Err(format!("missing instruction bytes at 0x{address:x}"));
    };
    let bits = vlk_arch::arch::x86::bits(image.isa);
    let instruction =
        iced_x86::Decoder::with_ip(bits, bytes, address, iced_x86::DecoderOptions::NONE).decode();
    if instruction.is_invalid() {
        return Err("invalid x86 instruction".to_owned());
    }
    Ok(instruction)
}

/// How many bytes from `address` are lifted as one piece of code: up to the
/// end of the bytes of its executable section the file holds, of the function
/// around it, and of the farthest of `ends` past it.
pub(crate) fn code_range(
    image: &Image,
    address: u64,
    ends: &FxHashSet<u64>,
) -> std::result::Result<u64, String> {
    let Some(section) = image.section_at(address) else {
        return Err(format!("unmapped code at 0x{address:x}"));
    };
    if !section.executable {
        return Err(format!("non-executable code at 0x{address:x}"));
    }
    let displacement = address - section.vaddr;
    let mut available = section.size.saturating_sub(displacement);
    if section.name == "PT_LOAD" {
        available = available.min(
            image
                .section_file_size(section)
                .saturating_sub(displacement),
        );
    }
    let mut size = image
        .functions
        .range(..=address)
        .next_back()
        .and_then(|(_, function)| {
            function
                .size
                .and_then(|size| function.addr.checked_add(size))
        })
        .filter(|end| *end > address)
        .or_else(|| {
            let following = address.checked_add(1)?;
            image
                .functions
                .range(following..)
                .next()
                .map(|(start, _)| *start)
        })
        .map_or(available, |end| available.min(end - address));
    if let Some(end) = ends.iter().filter(|end| **end > address).max() {
        size = size.min(*end - address);
    }
    if size > MAX_CODE_SIZE {
        return Err(format!("code range exceeds {} KiB", MAX_CODE_SIZE >> 10));
    }
    Ok(size)
}

#[cfg(test)]
mod tests {
    use super::{Machine, Memory, time_limit};
    use crate::emulation::Options;
    use rustc_hash::{FxHashMap, FxHashSet};
    use std::time::{Duration, Instant};

    /// Code is lifted no further than the bytes a segment has in the file:
    /// the rest of it is zeros the loader adds.
    #[test]
    fn a_code_range_ends_with_the_bytes_of_its_segment_in_the_file() {
        let mut image = vlk_loader::loader::Image::from_code(
            vlk_base::target::Isa::X86_64,
            0x1000,
            vec![0; 16],
        );
        image.sections[0].name = "PT_LOAD".to_owned();
        image.sections[0].size = 0x100;
        image.sections[0].file_size = 16;
        let none = rustc_hash::FxHashSet::default();
        assert_eq!(super::code_range(&image, 0x1000, &none), Ok(16));
        assert_eq!(super::code_range(&image, 0x1004, &none), Ok(12));
        assert_eq!(
            super::code_range(&image, 0x1004, &[0x1008].into_iter().collect()),
            Ok(4)
        );
        assert!(super::code_range(&image, 0x2000, &none).is_err());
        for start in [0x1000, 0x1008] {
            let source = vlk_loader::loader::NameSource::Symtab;
            vlk_loader::loader::upsert(&mut image.functions, start, None, None, source);
        }
        assert_eq!(super::code_range(&image, 0x1000, &none), Ok(8));
        assert_eq!(super::code_range(&image, 0x1008, &none), Ok(8));
    }

    #[test]
    fn only_the_step_budget_bounds_a_run_by_default() {
        let options = Options::default();
        assert_eq!(options.step_limit, 100_000);
        assert_eq!(options.time_limit_ms, None);
        assert_eq!(time_limit(options.time_limit_ms, None).unwrap(), None);
        assert_eq!(crate::unpack::Options::default().time_limit_ms, None);
    }

    #[test]
    fn a_requested_time_limit_ends_no_later_than_the_deadline() {
        let deadline = Instant::now() + Duration::from_secs(60);
        assert_eq!(time_limit(None, Some(deadline)).unwrap(), Some(deadline));
        assert_eq!(
            time_limit(Some(3_600_000), Some(deadline)).unwrap(),
            Some(deadline)
        );
        let limit = time_limit(Some(10), Some(deadline)).unwrap().unwrap();
        assert!(limit < deadline);
        assert!(limit <= Instant::now() + Duration::from_millis(10));
    }

    fn machine(image: &vlk_loader::loader::Image) -> Machine<'_> {
        const NOTHING: super::super::Convention<'static> = super::super::Convention {
            arguments: &[],
            clobbered: &[],
        };
        Machine {
            strict_memory: Some(Memory::new(image).expect("free ranges for the stack and heap")),
            data: None,
            faulted: false,
            source: None,
            isa: image.isa,
            big_endian: false,
            convention: &NOTHING,
            seed: 0,
            registers: FxHashMap::default(),
            memory: FxHashMap::default(),
            undefined: FxHashSet::default(),
            calls: Vec::new(),
            blocks: &[],
            block_indices_by_address: FxHashMap::default(),
            result_extensions: &super::super::NO_EXTENSIONS,
            undefined_read: std::cell::Cell::new(None),
            touched: std::cell::RefCell::default(),
        }
    }

    /// Code may save a register that a call left without a value, and
    /// restore it: only what depends on the value is an error.
    #[test]
    fn a_saved_register_without_a_value_fails_where_it_is_read() {
        let image =
            vlk_loader::loader::Image::from_code(vlk_base::target::Isa::X86_64, 0x1000, vec![0xc3]);
        let mut machine = machine(&image);
        let heap = crate::emulation::HEAP_SIZE;
        let at = machine
            .strict_memory
            .as_ref()
            .expect("strict memory")
            .heap_base
            + heap
            - 16;
        machine.store(at, 7, 8);
        machine.store_undefined(at, 8);
        machine.store(at + 4, 9, 4);
        assert_eq!(machine.load(at + 4, 4), 9);
        let fault = |machine: &Machine<'_>| {
            let memory = machine.strict_memory.as_ref().expect("strict memory");
            memory.fault.borrow().clone()
        };
        assert_eq!(fault(&machine), None);
        machine.load(at, 8);
        assert_eq!(
            fault(&machine),
            Some(format!("read of undefined memory at 0x{at:x}"))
        );
    }

    /// A strict run checks a word that wraps around the end of a 32-bit
    /// address space where its bytes are, at the end and at the start.
    #[test]
    fn a_word_at_the_end_of_a_32_bit_address_space_is_checked_where_its_bytes_are() {
        let mut image = vlk_loader::loader::Image::from_code(
            vlk_base::target::Isa::I386,
            0xffff_f000,
            vec![0; 0x1000],
        );
        image.sections[0].executable = false;
        let mut start = image.sections[0].clone();
        start.vaddr = 0;
        image.sections.push(start);
        let mut machine = machine(&image);
        machine.store(0xffff_fffe, 0x1122_3344, 4);
        assert_eq!(machine.load(0, 2), 0x1122);
        assert_eq!(machine.load(0xffff_fffe, 4), 0x1122_3344);
        let memory = machine.strict_memory.as_ref().expect("strict memory");
        assert!(
            memory.fault.borrow().is_none(),
            "{:?}",
            memory.fault.borrow()
        );
    }
}
